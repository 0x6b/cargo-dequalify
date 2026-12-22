use std::{
    collections::{BTreeMap, BTreeSet},
    fs::read_to_string,
    path::{Path, PathBuf},
};

use syn::{
    Arm, Attribute, BareFnArg, BareVariadic, Block, Expr, ExprClosure, ExprForLoop, ExprIf,
    ExprLet, ExprPath, ExprStruct, ExprWhile, Field, FieldPat, FieldValue, File, FnArg,
    ForeignItem, GenericParam, ImplItem, ImplItemFn, Item, ItemFn, ItemImpl, ItemMod, ItemUse,
    Local, Macro, Pat, PatStruct, PatTupleStruct, Path as SynPath, QSelf, Signature, Token,
    TraitBound, TraitItem, TraitItemFn, TypePath, Variadic, Variant,
    ext::IdentExt,
    parse::Parser,
    parse_file,
    punctuated::Punctuated,
    spanned::Spanned,
    visit::{self, Visit},
};

use super::{
    attrs::extract_cfg,
    consts::{DEFAULT_INDENT_WIDTH, FMT_MACROS, PRIMITIVES},
    defs::{collect_defs, collect_unqualified_names},
    source::Lines,
    use_tree::{
        collect_idents, collect_mappings, has_glob_import, has_super_glob, is_internal, path_str,
        resolve_path,
    },
};

#[derive(Clone)]
pub(super) struct Occurrence {
    pub(super) path: String,
    pub(super) span: (usize, usize),
    pub(super) scope: usize,
    pub(super) cfg: Vec<String>,
    pub(super) suffix: String,
    pub(super) binding: Option<usize>,
    /// Locals visible at the call site (union over the enclosing
    /// function/closure frames). A short-name import for this occurrence must
    /// not collide with any of these names.
    pub(super) locals: BTreeSet<String>,
    pub(super) block_imports: BTreeSet<String>,
}

pub(super) struct ScopeInfo {
    pub(super) pos: usize,
    pub(super) imports: BTreeSet<String>,
    pub(super) indent: String,
    pub(super) has_glob: bool,
    pub(super) mappings: BTreeMap<String, String>,
    pub(super) defs: BTreeSet<String>,
    /// Names in opaque macros or external glob consumers that new imports must not capture.
    pub(super) protected_names: BTreeSet<String>,
}

#[derive(Clone)]
struct Binding {
    id: usize,
    target: String,
}

pub(super) struct Collector<'a> {
    pub(super) occs: Vec<Occurrence>,
    ignore: &'a BTreeSet<String>,
    scope: Vec<usize>,
    pub(super) scopes: Vec<ScopeInfo>,
    lines: &'a Lines<'a>,
    module_dir: PathBuf,
    bindings: BTreeMap<String, Binding>,
    conditional_names: BTreeSet<String>,
    next_binding_id: usize,
    pub(super) protected_bindings: BTreeSet<usize>,
    internal: BTreeSet<String>,
    cfg: BTreeSet<String>,
    /// Stack of local bindings visible in the enclosing lexical scopes.
    fn_locals: Vec<BTreeSet<String>>,
    block_imports: BTreeSet<String>,
}

fn path_byte_span(path: &SynPath, lines: &Lines<'_>) -> Option<(usize, usize)> {
    let first = path.segments.first()?;
    let last = path.segments.last()?;
    let st = first.ident.span().start();
    let en = last.ident.span().end();
    Some((lines.to_byte(st.line, st.column)?, lines.to_byte(en.line, en.column)?))
}

impl<'a> Collector<'a> {
    fn new(ignore: &'a BTreeSet<String>, lines: &'a Lines<'a>, path: &Path) -> Self {
        let module_dir = match path.file_name().and_then(|name| name.to_str()) {
            Some("lib.rs" | "main.rs" | "mod.rs") => path.parent().unwrap().to_owned(),
            _ => path.with_extension(""),
        };
        Self {
            occs: Vec::new(),
            ignore,
            scope: vec![0],
            scopes: Vec::new(),
            lines,
            module_dir,
            bindings: BTreeMap::new(),
            conditional_names: BTreeSet::new(),
            next_binding_id: 0,
            protected_bindings: BTreeSet::new(),
            internal: BTreeSet::new(),
            cfg: BTreeSet::new(),
            fn_locals: Vec::new(),
            block_imports: BTreeSet::new(),
        }
    }

    fn protect_names(&mut self, names: BTreeSet<String>) {
        let scope = self.cur_scope();
        for name in names {
            if let Some(binding) = self.bindings.get(&name) {
                self.protected_bindings.insert(binding.id);
            }
            self.scopes[scope].protected_names.insert(name);
        }
    }

    fn alloc_binding(&mut self) -> usize {
        let id = self.next_binding_id;
        self.next_binding_id += 1;
        id
    }

    fn install_scope_mappings(
        &mut self,
        raw: BTreeMap<String, String>,
        inherited: BTreeMap<String, Binding>,
    ) {
        let mut combined: BTreeMap<String, String> = inherited
            .iter()
            .map(|(name, binding)| (name.clone(), binding.target.clone()))
            .collect();
        combined.extend(raw.clone());
        let snapshot = combined.clone();
        let mut cache = BTreeMap::new();
        let resolved: BTreeMap<_, _> = raw
            .into_iter()
            .map(|(name, target)| {
                let target = resolve_path(&target, &snapshot, &mut cache, 0);
                (name, target)
            })
            .collect();

        self.bindings = inherited;
        for (name, target) in resolved {
            let id = self.alloc_binding();
            self.bindings.insert(name, Binding { id, target });
        }
    }

    fn target_mappings(&self) -> BTreeMap<String, String> {
        self.bindings
            .iter()
            .map(|(name, binding)| (name.clone(), binding.target.clone()))
            .collect()
    }

    fn cur_cfg(&self) -> Vec<String> {
        self.cfg.iter().cloned().collect()
    }

    fn cur_scope(&self) -> usize {
        *self.scope.last().expect("root scope is always present")
    }

    fn bind_pat(&mut self, pat: &Pat) {
        if let Some(top) = self.fn_locals.last_mut() {
            collect_pat(pat, top);
        }
    }

    fn with_locals(&mut self, f: impl FnOnce(&mut Self)) {
        self.fn_locals.push(BTreeSet::new());
        f(self);
        self.fn_locals.pop();
    }

    fn cur_locals(&self) -> BTreeSet<String> {
        self.fn_locals.iter().flatten().cloned().collect()
    }

    fn expand(&self, first: &str, rest: &[String]) -> Option<String> {
        self.bindings.get(first).and_then(|binding| {
            let base = &binding.target;
            (base.split("::").next()? != first || rest.is_empty()).then(|| {
                if rest.is_empty() { base.clone() } else { format!("{base}::{}", rest.join("::")) }
            })
        })
    }

    fn with_cfg<F: FnOnce(&mut Self)>(&mut self, attrs: &[Attribute], f: F) {
        let added: Vec<_> = extract_cfg(attrs)
            .into_iter()
            .filter(|c| self.cfg.insert(c.clone()))
            .collect();
        f(self);
        added.iter().for_each(|c| {
            self.cfg.remove(c);
        });
    }

    /// Run `f` inside a fresh function/closure frame: `mappings` and
    /// `internal` are saved and restored, and `locals` becomes the new
    /// top entry on the locals stack. Frame depth is implied by
    /// `fn_locals.len()`.
    fn with_frame<F: FnOnce(&mut Self)>(&mut self, locals: BTreeSet<String>, f: F) {
        let saved_bindings = self.bindings.clone();
        let saved_conditional_names = self.conditional_names.clone();
        let saved_internal = self.internal.clone();
        self.fn_locals.push(locals);
        f(self);
        self.fn_locals.pop();
        self.bindings = saved_bindings;
        self.conditional_names = saved_conditional_names;
        self.internal = saved_internal;
    }

    fn with_fn<F: FnOnce(&mut Self)>(&mut self, sig: &Signature, f: F) {
        let mut locals = BTreeSet::new();
        sig.inputs
            .iter()
            .filter_map(|i| match i {
                FnArg::Typed(t) => Some(&t.pat),
                _ => None,
            })
            .for_each(|p| collect_pat(p, &mut locals));
        self.with_frame(locals, f);
    }

    fn record_path(&mut self, path: &SynPath, is_type: bool) {
        if path.leading_colon.is_some() || path.segments.len() < 2 {
            return;
        }
        // Skip paths with turbofish generics on non-last segments.
        // The byte span covers the full text between first and last idents,
        // so generics like `::<YAML>` between segments would be lost in the replacement.
        let has_inner_generics = path
            .segments
            .iter()
            .rev()
            .skip(1)
            .any(|s| !matches!(s.arguments, syn::PathArguments::None));
        if has_inner_generics {
            return;
        }
        if let Some(span) = path_byte_span(path, self.lines) {
            self.record(path, span, is_type);
        }
    }

    /// Record `path` only when it is not behind a `<T as Trait>::…` qualified
    /// self — the qself form rebinds the leading segments and the simple
    /// name-based dequalification doesn't apply.
    fn record_if_unqual(&mut self, qself: Option<&QSelf>, path: &SynPath, is_type: bool) {
        if qself.is_none() {
            self.record_path(path, is_type);
        }
    }

    fn record(&mut self, path: &SynPath, span: (usize, usize), is_type: bool) {
        let segs = &path.segments;
        if segs.len() < 2 {
            return;
        }
        let first = segs[0].ident.to_string();
        if self.internal.contains(&first) || self.conditional_names.contains(&first) {
            return;
        }
        let binding = self.bindings.get(&first).map(|binding| binding.id);

        let rest: Vec<String> = segs.iter().skip(1).map(|s| s.ident.to_string()).collect();
        let (full, eff) = match self.expand(&first, &rest) {
            Some(e) => {
                let eff = e.split("::").next().unwrap_or(&first).to_string();
                (e, eff)
            }
            None => (path_str(path), first.clone()),
        };

        let starts_upper = eff.chars().next().is_some_and(char::is_uppercase);
        if eff == "Self" || starts_upper || self.ignore.contains(&eff) {
            return;
        }

        let parts: Vec<&str> = full.split("::").collect();
        if !is_type {
            let parent = parts.get(parts.len().saturating_sub(2)).unwrap_or(&"");
            let is_type_method = parent.chars().next().is_some_and(char::is_uppercase);
            if PRIMITIVES.contains(parent) {
                return;
            }
            if is_type_method {
                let type_path = parts[..parts.len() - 1].join("::");
                let suffix = parts[parts.len() - 1..].join("::");
                self.occs.push(Occurrence {
                    path: type_path,
                    span,
                    scope: self.cur_scope(),
                    cfg: self.cur_cfg(),
                    suffix,
                    binding,
                    locals: self.cur_locals(),
                    block_imports: self.block_imports.clone(),
                });
                return;
            }
        } else if PRIMITIVES.contains(&rest.last().unwrap().as_str()) {
            return;
        }

        self.occs.push(Occurrence {
            path: full,
            span,
            scope: self.cur_scope(),
            cfg: self.cur_cfg(),
            suffix: String::new(),
            binding,
            locals: self.cur_locals(),
            block_imports: self.block_imports.clone(),
        });
    }

    fn visit_fmt_args(&mut self, m: &Macro) -> bool {
        if let Ok(args) = Punctuated::<Expr, Token![,]>::parse_terminated.parse2(m.tokens.clone()) {
            args.into_iter().skip(1).for_each(|a| self.visit_expr(&a));
            true
        } else {
            false
        }
    }
}

impl Visit<'_> for Collector<'_> {
    fn visit_item(&mut self, n: &Item) {
        self.with_cfg(item_attrs(n), |s| visit::visit_item(s, n));
    }

    fn visit_impl_item(&mut self, n: &ImplItem) {
        self.with_cfg(impl_item_attrs(n), |s| visit::visit_impl_item(s, n));
    }

    fn visit_trait_item(&mut self, n: &TraitItem) {
        self.with_cfg(trait_item_attrs(n), |s| visit::visit_trait_item(s, n));
    }

    fn visit_foreign_item(&mut self, n: &ForeignItem) {
        self.with_cfg(foreign_item_attrs(n), |s| visit::visit_foreign_item(s, n));
    }

    fn visit_fn_arg(&mut self, n: &FnArg) {
        self.with_cfg(fn_arg_attrs(n), |s| visit::visit_fn_arg(s, n));
    }

    fn visit_variadic(&mut self, n: &Variadic) {
        self.with_cfg(&n.attrs, |s| visit::visit_variadic(s, n));
    }

    fn visit_bare_fn_arg(&mut self, n: &BareFnArg) {
        self.with_cfg(&n.attrs, |s| visit::visit_bare_fn_arg(s, n));
    }

    fn visit_bare_variadic(&mut self, n: &BareVariadic) {
        self.with_cfg(&n.attrs, |s| visit::visit_bare_variadic(s, n));
    }

    fn visit_generic_param(&mut self, n: &GenericParam) {
        self.with_cfg(generic_param_attrs(n), |s| visit::visit_generic_param(s, n));
    }

    fn visit_expr(&mut self, n: &Expr) {
        self.with_cfg(expr_attrs(n), |s| visit::visit_expr(s, n));
    }

    fn visit_arm(&mut self, n: &Arm) {
        self.with_cfg(&n.attrs, |s| {
            s.visit_pat(&n.pat);
            s.with_locals(|s| {
                s.bind_pat(&n.pat);
                if let Some((_, guard)) = &n.guard {
                    s.visit_expr(guard);
                }
                s.visit_expr(&n.body);
            });
        });
    }

    fn visit_expr_for_loop(&mut self, n: &ExprForLoop) {
        self.visit_pat(&n.pat);
        self.visit_expr(&n.expr);
        self.with_locals(|s| {
            s.bind_pat(&n.pat);
            s.visit_block(&n.body);
        });
    }

    fn visit_expr_let(&mut self, n: &ExprLet) {
        // Later operands in a let chain see the binding, but its initializer does not.
        visit::visit_expr_let(self, n);
        self.bind_pat(&n.pat);
    }

    fn visit_expr_if(&mut self, n: &ExprIf) {
        self.with_locals(|s| {
            s.visit_expr(&n.cond);
            s.visit_block(&n.then_branch);
        });
        if let Some((_, branch)) = &n.else_branch {
            self.visit_expr(branch);
        }
    }

    fn visit_expr_while(&mut self, n: &ExprWhile) {
        self.with_locals(|s| visit::visit_expr_while(s, n));
    }

    fn visit_field(&mut self, n: &Field) {
        self.with_cfg(&n.attrs, |s| visit::visit_field(s, n));
    }

    fn visit_variant(&mut self, n: &Variant) {
        self.with_cfg(&n.attrs, |s| visit::visit_variant(s, n));
    }

    fn visit_field_value(&mut self, n: &FieldValue) {
        self.with_cfg(&n.attrs, |s| visit::visit_field_value(s, n));
    }

    fn visit_pat(&mut self, n: &Pat) {
        self.with_cfg(pat_attrs(n), |s| visit::visit_pat(s, n));
    }

    fn visit_field_pat(&mut self, n: &FieldPat) {
        self.with_cfg(&n.attrs, |s| visit::visit_field_pat(s, n));
    }

    fn visit_block(&mut self, n: &Block) {
        let saved_bindings = self.bindings.clone();
        let saved_conditional_names = self.conditional_names.clone();
        let saved_internal = self.internal.clone();
        let saved_locals = self.fn_locals.last().cloned();
        // A `use` is visible throughout its block, even before the declaration.
        let saved_imports = self.block_imports.clone();
        for stmt in &n.stmts {
            if let syn::Stmt::Item(Item::Use(item)) = stmt {
                collect_idents(&item.tree, &mut self.block_imports);
            }
        }
        visit::visit_block(self, n);
        self.block_imports = saved_imports;
        self.bindings = saved_bindings;
        self.conditional_names = saved_conditional_names;
        self.internal = saved_internal;
        if let (Some(saved), Some(current)) = (saved_locals, self.fn_locals.last_mut()) {
            *current = saved;
        }
    }

    fn visit_item_use(&mut self, n: &ItemUse) {
        if !self.fn_locals.is_empty() {
            if !extract_cfg(&n.attrs).is_empty() {
                collect_idents(&n.tree, &mut self.conditional_names);
                visit::visit_item_use(self, n);
                return;
            }
            let mut raw = BTreeMap::new();
            collect_mappings(&n.tree, &mut raw);
            let mut combined = self.target_mappings();
            combined.extend(raw.clone());
            let mut cache = BTreeMap::new();
            for (name, target) in raw {
                let target = resolve_path(&target, &combined, &mut cache, 0);
                let id = self.alloc_binding();
                self.bindings.insert(name, Binding { id, target });
            }
            if is_internal(&n.tree) {
                collect_idents(&n.tree, &mut self.internal);
            }
        }
        visit::visit_item_use(self, n);
    }

    fn visit_item_fn(&mut self, n: &ItemFn) {
        self.with_cfg(&n.attrs, |s| s.with_fn(&n.sig, |s| visit::visit_item_fn(s, n)));
    }

    fn visit_impl_item_fn(&mut self, n: &ImplItemFn) {
        self.with_cfg(&n.attrs, |s| s.with_fn(&n.sig, |s| visit::visit_impl_item_fn(s, n)));
    }

    fn visit_trait_item_fn(&mut self, n: &TraitItemFn) {
        self.with_cfg(&n.attrs, |s| s.with_fn(&n.sig, |s| visit::visit_trait_item_fn(s, n)));
    }

    fn visit_expr_closure(&mut self, n: &ExprClosure) {
        let mut locals = BTreeSet::new();
        for i in &n.inputs {
            collect_pat(i, &mut locals);
        }
        self.with_frame(locals, |s| visit::visit_expr_closure(s, n));
    }

    fn visit_local(&mut self, n: &Local) {
        self.with_cfg(&n.attrs, |s| {
            if let Some(init) = &n.init {
                s.visit_expr(&init.expr);
                if let Some((_, e)) = &init.diverge {
                    s.visit_expr(e);
                }
            }
            s.visit_pat(&n.pat);
            s.bind_pat(&n.pat);
        });
    }

    fn visit_item_impl(&mut self, n: &ItemImpl) {
        self.with_cfg(&n.attrs, |s| {
            if let Some((_, path, _)) = &n.trait_ {
                s.record_path(path, true);
            }
            visit::visit_item_impl(s, n);
        });
    }

    fn visit_expr_path(&mut self, n: &ExprPath) {
        self.record_if_unqual(n.qself.as_ref(), &n.path, false);
        visit::visit_expr_path(self, n);
    }

    fn visit_expr_struct(&mut self, n: &ExprStruct) {
        self.record_if_unqual(n.qself.as_ref(), &n.path, true);
        visit::visit_expr_struct(self, n);
    }

    fn visit_item_mod(&mut self, n: &ItemMod) {
        let name = n.ident.unraw().to_string();
        let Some((brace, items)) = &n.content else {
            // A separately planned child can inherit a new import, or lose an existing
            // one when clippy --fix --lib removes it without seeing #[cfg(test)].
            let file = self.module_dir.join(format!("{name}.rs"));
            let nested = self.module_dir.join(&name).join("mod.rs");
            if let Ok(src) = read_to_string(file).or_else(|_| read_to_string(nested))
                && src.contains("super")
                && let Ok(child) = parse_file(&src)
                && child
                    .items
                    .iter()
                    .any(|i| matches!(i, Item::Use(u) if has_super_glob(&u.tree)))
            {
                self.protect_names(collect_unqualified_names(&child));
            }
            visit::visit_item_mod(self, n);
            return;
        };
        let saved_bindings = self.bindings.clone();
        let saved_conditional_names = self.conditional_names.clone();
        let saved_cfg = std::mem::take(&mut self.cfg);
        let scope = self.scopes.len();
        self.scope.push(scope);
        let acc = accumulate_uses(items);
        let inherited = if acc.super_glob { saved_bindings.clone() } else { BTreeMap::new() };
        self.install_scope_mappings(acc.mappings.clone(), inherited);
        self.conditional_names = acc.conditional_names.clone();
        if acc.super_glob {
            self.conditional_names.extend(saved_conditional_names.iter().cloned());
        }
        let defs = collect_defs(items);
        let indent = items.first().map_or_else(
            || " ".repeat(DEFAULT_INDENT_WIDTH * (self.scope.len() - 1)),
            |i| " ".repeat(i.span().start().column),
        );
        let pos = acc
            .last_use_line
            .map_or_else(|| self.lines.end(brace.span.open().end().line), |l| self.lines.end(l));
        self.scopes.push(ScopeInfo {
            pos,
            imports: acc.imports,
            indent,
            has_glob: acc.has_glob,
            mappings: self.target_mappings(),
            defs,
            protected_names: BTreeSet::new(),
        });
        self.module_dir.push(name);
        visit::visit_item_mod(self, n);
        self.module_dir.pop();
        self.scope.pop();
        self.bindings = saved_bindings;
        self.conditional_names = saved_conditional_names;
        self.cfg = saved_cfg;
    }

    fn visit_macro(&mut self, n: &Macro) {
        self.record_path(&n.path, false);
        let is_fmt = n.path.segments.len() == 1
            && n.path
                .segments
                .first()
                .is_some_and(|s| FMT_MACROS.contains(&s.ident.to_string().as_str()));
        let parsed = is_fmt && self.visit_fmt_args(n);
        if !parsed {
            self.protect_names(collect_token_names(n.tokens.clone()));
        }
        visit::visit_macro(self, n);
    }

    fn visit_type_path(&mut self, n: &TypePath) {
        self.record_if_unqual(n.qself.as_ref(), &n.path, true);
        visit::visit_type_path(self, n);
    }

    fn visit_trait_bound(&mut self, n: &TraitBound) {
        // TraitBound carries a bare `Path` (not a `TypePath`), so generic
        // constraints like `T: std::fmt::Display` and `where T: ...` would
        // otherwise be skipped.
        self.record_path(&n.path, true);
        visit::visit_trait_bound(self, n);
    }

    fn visit_pat_struct(&mut self, n: &PatStruct) {
        // is_type=false so an enum struct-variant `Foo::Bar { x }` imports
        // `Foo` and keeps the call site `Foo::Bar { x }`, consistent with the
        // tuple-struct and unit-variant forms.
        self.record_if_unqual(n.qself.as_ref(), &n.path, false);
        visit::visit_pat_struct(self, n);
    }

    fn visit_pat_tuple_struct(&mut self, n: &PatTupleStruct) {
        // is_type=false so the type-method split treats `Foo::Bar(x)` as
        // importing `Foo` and rewriting to `Foo::Bar(x)`, matching how the
        // call form `Foo::Bar(x)` is handled in expression position.
        self.record_if_unqual(n.qself.as_ref(), &n.path, false);
        visit::visit_pat_tuple_struct(self, n);
    }
}

fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(item) => &item.attrs,
        Item::Enum(item) => &item.attrs,
        Item::ExternCrate(item) => &item.attrs,
        Item::Fn(item) => &item.attrs,
        Item::ForeignMod(item) => &item.attrs,
        Item::Impl(item) => &item.attrs,
        Item::Macro(item) => &item.attrs,
        Item::Mod(item) => &item.attrs,
        Item::Static(item) => &item.attrs,
        Item::Struct(item) => &item.attrs,
        Item::Trait(item) => &item.attrs,
        Item::TraitAlias(item) => &item.attrs,
        Item::Type(item) => &item.attrs,
        Item::Union(item) => &item.attrs,
        Item::Use(item) => &item.attrs,
        _ => &[],
    }
}

fn impl_item_attrs(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(item) => &item.attrs,
        ImplItem::Fn(item) => &item.attrs,
        ImplItem::Type(item) => &item.attrs,
        ImplItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

fn trait_item_attrs(item: &TraitItem) -> &[Attribute] {
    match item {
        TraitItem::Const(item) => &item.attrs,
        TraitItem::Fn(item) => &item.attrs,
        TraitItem::Type(item) => &item.attrs,
        TraitItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

fn foreign_item_attrs(item: &ForeignItem) -> &[Attribute] {
    match item {
        ForeignItem::Fn(item) => &item.attrs,
        ForeignItem::Static(item) => &item.attrs,
        ForeignItem::Type(item) => &item.attrs,
        ForeignItem::Macro(item) => &item.attrs,
        _ => &[],
    }
}

fn fn_arg_attrs(arg: &FnArg) -> &[Attribute] {
    match arg {
        FnArg::Receiver(arg) => &arg.attrs,
        FnArg::Typed(arg) => &arg.attrs,
    }
}

fn generic_param_attrs(param: &GenericParam) -> &[Attribute] {
    match param {
        GenericParam::Lifetime(param) => &param.attrs,
        GenericParam::Type(param) => &param.attrs,
        GenericParam::Const(param) => &param.attrs,
    }
}

fn expr_attrs(expr: &Expr) -> &[Attribute] {
    match expr {
        Expr::Array(expr) => &expr.attrs,
        Expr::Assign(expr) => &expr.attrs,
        Expr::Async(expr) => &expr.attrs,
        Expr::Await(expr) => &expr.attrs,
        Expr::Binary(expr) => &expr.attrs,
        Expr::Block(expr) => &expr.attrs,
        Expr::Break(expr) => &expr.attrs,
        Expr::Call(expr) => &expr.attrs,
        Expr::Cast(expr) => &expr.attrs,
        Expr::Closure(expr) => &expr.attrs,
        Expr::Const(expr) => &expr.attrs,
        Expr::Continue(expr) => &expr.attrs,
        Expr::Field(expr) => &expr.attrs,
        Expr::ForLoop(expr) => &expr.attrs,
        Expr::Group(expr) => &expr.attrs,
        Expr::If(expr) => &expr.attrs,
        Expr::Index(expr) => &expr.attrs,
        Expr::Infer(expr) => &expr.attrs,
        Expr::Let(expr) => &expr.attrs,
        Expr::Lit(expr) => &expr.attrs,
        Expr::Loop(expr) => &expr.attrs,
        Expr::Macro(expr) => &expr.attrs,
        Expr::Match(expr) => &expr.attrs,
        Expr::MethodCall(expr) => &expr.attrs,
        Expr::Paren(expr) => &expr.attrs,
        Expr::Path(expr) => &expr.attrs,
        Expr::Range(expr) => &expr.attrs,
        Expr::RawAddr(expr) => &expr.attrs,
        Expr::Reference(expr) => &expr.attrs,
        Expr::Repeat(expr) => &expr.attrs,
        Expr::Return(expr) => &expr.attrs,
        Expr::Struct(expr) => &expr.attrs,
        Expr::Try(expr) => &expr.attrs,
        Expr::TryBlock(expr) => &expr.attrs,
        Expr::Tuple(expr) => &expr.attrs,
        Expr::Unary(expr) => &expr.attrs,
        Expr::Unsafe(expr) => &expr.attrs,
        Expr::While(expr) => &expr.attrs,
        Expr::Yield(expr) => &expr.attrs,
        _ => &[],
    }
}

fn pat_attrs(pat: &Pat) -> &[Attribute] {
    match pat {
        Pat::Const(pat) => &pat.attrs,
        Pat::Ident(pat) => &pat.attrs,
        Pat::Lit(pat) => &pat.attrs,
        Pat::Macro(pat) => &pat.attrs,
        Pat::Or(pat) => &pat.attrs,
        Pat::Paren(pat) => &pat.attrs,
        Pat::Path(pat) => &pat.attrs,
        Pat::Range(pat) => &pat.attrs,
        Pat::Reference(pat) => &pat.attrs,
        Pat::Rest(pat) => &pat.attrs,
        Pat::Slice(pat) => &pat.attrs,
        Pat::Struct(pat) => &pat.attrs,
        Pat::Tuple(pat) => &pat.attrs,
        Pat::TupleStruct(pat) => &pat.attrs,
        Pat::Type(pat) => &pat.attrs,
        Pat::Wild(pat) => &pat.attrs,
        _ => &[],
    }
}

fn collect_pat(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Ident(p) => {
            out.insert(p.ident.to_string());
            if let Some((_, subpat)) = &p.subpat {
                collect_pat(subpat, out);
            }
        }
        Pat::Tuple(t) => t.elems.iter().for_each(|p| collect_pat(p, out)),
        Pat::Struct(s) => s.fields.iter().for_each(|f| collect_pat(&f.pat, out)),
        Pat::TupleStruct(t) => t.elems.iter().for_each(|p| collect_pat(p, out)),
        Pat::Slice(s) => s.elems.iter().for_each(|p| collect_pat(p, out)),
        Pat::Reference(r) => collect_pat(&r.pat, out),
        Pat::Type(t) => collect_pat(&t.pat, out),
        Pat::Paren(p) => collect_pat(&p.pat, out),
        Pat::Or(o) => o.cases.iter().for_each(|p| collect_pat(p, out)),
        _ => {}
    }
}

pub(super) fn collect_occurrences<'a>(
    ast: &File,
    lines: &'a Lines<'a>,
    ignore: &'a BTreeSet<String>,
    path: &Path,
) -> Collector<'a> {
    let mut c = Collector::new(ignore, lines, path);
    let (mut root, conditional_names) = file_scope(ast, lines);
    c.install_scope_mappings(root.mappings.clone(), BTreeMap::new());
    c.conditional_names = conditional_names;
    root.mappings = c.target_mappings();
    c.scopes.push(root);
    Visit::visit_file(&mut c, ast);
    c
}

fn collect_token_names(tokens: proc_macro2::TokenStream) -> BTreeSet<String> {
    use proc_macro2::TokenTree;

    tokens.into_iter().fold(BTreeSet::new(), |mut names, token| {
        match token {
            TokenTree::Ident(ident) => {
                names.insert(ident.to_string());
            }
            TokenTree::Group(group) => {
                names.extend(collect_token_names(group.stream()));
            }
            _ => {}
        }
        names
    })
}

fn file_scope(ast: &File, lines: &Lines<'_>) -> (ScopeInfo, BTreeSet<String>) {
    let acc = accumulate_uses(&ast.items);
    // Default below any inner attributes (`#![…]`) and module doc comments
    // (`//! …`, lowered to `#![doc = "…"]`) so a fresh import is never
    // inserted above them — which would be invalid Rust.
    let attr_end = ast
        .attrs
        .iter()
        .map(|a| lines.end(a.span().end().line))
        .max()
        .unwrap_or(0);
    let pos = acc.last_use_line.map_or(attr_end, |l| lines.end(l));
    (
        ScopeInfo {
            pos,
            imports: acc.imports,
            indent: String::new(),
            has_glob: acc.has_glob,
            mappings: acc.mappings,
            defs: collect_defs(&ast.items),
            protected_names: BTreeSet::new(),
        },
        acc.conditional_names,
    )
}

struct UseAccumulator {
    imports: BTreeSet<String>,
    has_glob: bool,
    super_glob: bool,
    mappings: BTreeMap<String, String>,
    conditional_names: BTreeSet<String>,
    last_use_line: Option<usize>,
}

fn accumulate_uses(items: &[Item]) -> UseAccumulator {
    let mut acc = UseAccumulator {
        imports: BTreeSet::new(),
        has_glob: false,
        super_glob: false,
        mappings: BTreeMap::new(),
        conditional_names: BTreeSet::new(),
        last_use_line: None,
    };
    items
        .iter()
        .filter_map(|i| match i {
            Item::Use(u) => Some(u),
            _ => None,
        })
        .for_each(|u| {
            acc.last_use_line = Some(u.span().end().line);
            collect_idents(&u.tree, &mut acc.imports);
            acc.has_glob |= has_glob_import(&u.tree);
            acc.super_glob |= has_super_glob(&u.tree);
            if extract_cfg(&u.attrs).is_empty() {
                collect_mappings(&u.tree, &mut acc.mappings);
            } else {
                collect_idents(&u.tree, &mut acc.conditional_names);
            }
        });
    acc
}
