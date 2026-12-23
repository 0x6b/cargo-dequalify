use std::{fs::read_to_string, io::Write};

use cargo_dequalify::{Change, Options, process_file, process_path};
use tempfile::{NamedTempFile, tempdir};

fn process_source(src: &str, ignore_roots: &[String]) -> String {
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(src.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let opts = Options {
        ignore_roots: ignore_roots.to_vec(),
        dry_run: false,
    };
    process_file(&path, &opts).unwrap();
    read_to_string(&path).unwrap()
}

fn rewrite_with_test_module(parent: &str, child: &str) -> (String, String) {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    std::fs::create_dir(&src).unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"example\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    let lib = src.join("lib.rs");
    let tests = src.join("tests.rs");
    std::fs::write(&lib, format!("{parent}\n#[cfg(test)] mod tests;\n")).unwrap();
    std::fs::write(&tests, format!("use super::*;\n{child}\n")).unwrap();
    let outcome = process_path(dir.path(), &Options::default()).unwrap();
    for (_, result) in outcome.results {
        result.unwrap();
    }
    // The child may now reference the parent's binding only in a generated `use`.
    let again = process_path(dir.path(), &Options { dry_run: true, ..Options::default() }).unwrap();
    for (_, result) in again.results {
        assert!(matches!(result, Ok(Change::None)), "{result:?}");
    }
    (read_to_string(lib).unwrap(), read_to_string(tests).unwrap())
}

#[test]
fn external_super_glob_preserves_child_prelude_result() {
    let (parent, child) = rewrite_with_test_module(
        "use std::io;\npub fn read() -> io::Result<()> { Ok(()) }",
        "#[test] fn test() -> Result<(), Box<dyn std::error::Error>> { Ok(read()?) }",
    );
    assert!(!parent.contains("use std::io::Result;"), "{parent}");
    assert!(parent.contains("-> io::Result<()>"), "{parent}");
    assert!(child.contains("use std::error::Error;"), "{child}");
}

#[test]
fn external_super_glob_keeps_parent_import_used_in_lib_build() {
    let (parent, child) = rewrite_with_test_module(
        "use std::fs;\npub fn read() { let _ = fs::read_dir(\".\"); }",
        "#[test] fn test() { let _ = fs::create_dir_all(\".\"); }",
    );
    // Clippy --fix --lib cannot see the test module when removing unused imports.
    assert!(parent.contains("fs::read_dir(\".\")"), "{parent}");
    assert!(child.contains("let _ = create_dir_all(\".\")"), "{child}");
}

#[test]
fn test_batch_write_is_aborted_when_any_file_fails_planning() {
    let dir = tempdir().unwrap();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        "[package]\nname = \"batch\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    let valid = dir.path().join("src/lib.rs");
    let original = "fn call() { dependency::run(); }\n";
    std::fs::write(&valid, original).unwrap();
    std::fs::write(dir.path().join("src/broken.rs"), "fn broken(").unwrap();

    let outcome = process_path(dir.path(), &Options::default()).unwrap();

    assert!(outcome.results.iter().any(|(_, result)| result.is_err()));
    assert_eq!(read_to_string(valid).unwrap(), original);
}

#[test]
fn test_workspace_processes_members_outside_default_members() {
    let dir = tempdir().unwrap();
    std::fs::write(
        dir.path().join("Cargo.toml"),
        "[workspace]\nmembers = [\"default\", \"other\"]\ndefault-members = [\"default\"]\nresolver = \"3\"\n",
    )
    .unwrap();
    for member in ["default", "other"] {
        let member_dir = dir.path().join(member);
        std::fs::create_dir(&member_dir).unwrap();
        std::fs::write(
            member_dir.join("Cargo.toml"),
            format!("[package]\nname = \"{member}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
        )
        .unwrap();
        std::fs::create_dir(member_dir.join("src")).unwrap();
        std::fs::write(member_dir.join("src/lib.rs"), "fn call() { dependency::run(); }\n")
            .unwrap();
    }

    let outcome = process_path(dir.path(), &Options::default()).unwrap();

    assert!(outcome.results.iter().all(|(_, result)| result.is_ok()));
    for member in ["default", "other"] {
        let output = read_to_string(dir.path().join(member).join("src/lib.rs")).unwrap();
        assert!(output.contains("use dependency::run;"), "got:\n{output}");
    }
}

#[test]
fn test_simple_rewrite() {
    let input = r#"
fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(output.contains("spawn(async"));
    assert!(!output.contains("tokio::task::spawn(async"));
}

#[test]
fn test_multiple_paths() {
    let input = r#"
fn main() {
    tokio::task::spawn(async {});
    std::fs::read_to_string("foo");
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::fs::read_to_string;"));
    assert!(output.contains("use tokio::task::spawn;"));
}

#[test]
fn test_ignore_roots() {
    let input = r#"
fn main() {
    tokio::task::spawn(async {});
    std::fs::read_to_string("foo");
}
"#;
    let output = process_source(input, &["std".to_string()]);
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(!output.contains("use std::fs::read_to_string;"));
    assert!(output.contains("std::fs::read_to_string"));
}

#[test]
fn test_rewrite_crate_self_super() {
    // Both paths have same short name (helper) and same parent (inner)
    // They conflict at all levels, so neither can be rewritten
    let input = r#"
mod inner {
    pub fn helper() {}
}
fn main() {
    crate::inner::helper();
    self::inner::helper();
}
"#;
    let output = process_source(input, &[]);
    // Both conflict at all levels (helper, inner), can't be resolved
    // They remain unchanged
    assert!(output.contains("crate::inner::helper()"));
    assert!(output.contains("self::inner::helper()"));
}

#[test]
fn test_skip_self_type() {
    let input = r#"
struct Foo;
impl Foo {
    fn new() -> Self {
        Self::default()
    }
    fn default() -> Self {
        Foo
    }
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_conflict_with_local_function() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
fn spawn() {}

fn main() {
    tokio::task::spawn(async {});
    spawn();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_conflict_with_existing_import() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
use other::spawn;

fn main() {
    tokio::task::spawn(async {});
    spawn();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_alias_on_conflict() {
    // With --alias-on-conflict, use parent module import instead of alias
    let input = r#"
fn spawn() {}

fn main() {
    tokio::task::spawn(async {});
    spawn();
}
"#;
    let output = process_source(input, &[]);
    // Import parent module instead of aliasing
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_alias_conflict_with_import() {
    // With --alias-on-conflict, use parent module import instead of alias
    let input = r#"
use other::spawn;

fn main() {
    tokio::task::spawn(async {});
    spawn();
}
"#;
    let output = process_source(input, &[]);
    // Import parent module instead of aliasing
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_no_changes_returns_false() {
    let input = r#"
fn main() {
    let x = 1 + 2;
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_preserves_existing_imports() {
    let input = r#"
use std::io::Write;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::io::Write;"));
    assert!(output.contains("use tokio::task::spawn;"));
}

#[test]
fn test_deep_nested_path() {
    let input = r#"
fn main() {
    a::b::c::d::e::func();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use a::b::c::d::e::func;"));
    assert!(output.contains("func()"));
}

#[test]
fn test_multiple_calls_same_path() {
    let input = r#"
fn main() {
    tokio::task::spawn(async {});
    tokio::task::spawn(async {});
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    let import_count = output.matches("use tokio::task::spawn;").count();
    assert_eq!(import_count, 1);
    let spawn_calls = output.matches("spawn(async").count();
    assert_eq!(spawn_calls, 3);
}

#[test]
fn test_conflict_with_let_binding() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
fn main() {
    let spawn = 42;
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_conflict_with_struct() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
struct spawn;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_parent_module_on_multiple_conflicts() {
    // When function name conflicts, import parent module
    // When parent module also conflicts, go up another level
    // But if that results in same-as-original, it can't be resolved
    let input = r#"
fn spawn() {}
fn task() {}

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // spawn conflicts, task conflicts, tokio would be same-as-original
    // Can't be resolved, stays unchanged
    assert!(output.contains("tokio::task::spawn(async"));
    assert!(!output.contains("use tokio;"));
}

#[test]
fn test_dry_run_does_not_modify() {
    let input = r#"
fn main() {
    tokio::task::spawn(async {});
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options { dry_run: true, ..Default::default() }).unwrap();
    assert!(matches!(changed, Change::Pending(_)));
    let content = read_to_string(&path).unwrap();
    assert_eq!(content, input);
}

#[test]
fn test_nested_function_calls() {
    let input = r#"
fn main() {
    tokio::task::spawn(std::fs::read_to_string("foo"));
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::fs::read_to_string;"));
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(output.contains("spawn(read_to_string"));
}

#[test]
fn test_method_call_not_affected() {
    let input = r#"
fn main() {
    let s = String::new();
    s.push_str("hello");
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("s.push_str"));
    assert!(output.contains("use tokio::task::spawn;"));
}

#[test]
fn test_conflict_with_enum() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
enum spawn { A, B }

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_conflict_with_type_alias() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
type spawn = i32;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_conflict_with_const() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
const spawn: i32 = 42;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_conflict_with_static() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
static spawn: i32 = 42;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_use_rename_conflict() {
    // With parent module import as default, spawn conflict causes use of task::spawn
    let input = r#"
use other::foo as spawn;

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"));
    assert!(output.contains("task::spawn(async"));
}

#[test]
fn test_single_segment_path_ignored() {
    let input = r#"
fn foo() {}

fn main() {
    foo();
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_skip_type_associated_functions() {
    let input = r#"
fn main() {
    let v = Vec::new();
    let s = String::from("hello");
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_dequalify_nested_type_associated_functions() {
    // mycrate::MyType::new() -> import MyType, use MyType::new()
    // foo::bar::Baz::create() -> import Baz, use Baz::create()
    let input = r#"
fn main() {
    mycrate::MyType::new();
    foo::bar::Baz::create();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use mycrate::MyType;"), "Should import MyType, got:\n{output}");
    assert!(output.contains("use foo::bar::Baz;"), "Should import Baz, got:\n{output}");
    assert!(output.contains("MyType::new()"), "Should rewrite to MyType::new(), got:\n{output}");
    assert!(output.contains("Baz::create()"), "Should rewrite to Baz::create(), got:\n{output}");
    assert!(
        !output.contains("mycrate::MyType::new()"),
        "Should not contain original qualified path, got:\n{output}"
    );
    assert!(
        !output.contains("foo::bar::Baz::create()"),
        "Should not contain original qualified path, got:\n{output}"
    );
}

#[test]
fn test_preserves_doc_comments() {
    let input = r#"
/// This is a doc comment
fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // Verify doc comments are preserved as /// not #[doc = "..."]
    assert!(output.contains("/// This is a doc comment"));
    assert!(!output.contains("#[doc = "));
}

#[test]
fn test_unicode_before_path() {
    // Test that Unicode characters before the path don't break byte offset calculation
    let input = r#"
fn main() {
    let 日本語 = "hello";
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(output.contains("spawn(async"));
    assert!(output.contains("let 日本語 = \"hello\";")); // Unicode preserved
}

#[test]
fn test_unicode_same_line_as_path() {
    // proc_macro2 reports columns as UTF-8 *character* counts; the byte
    // converter must account for multi-byte characters on the same line.
    let input = "fn main() { let _x = \"日本語\"; tokio::task::spawn(async {}); }\n";
    let output = process_source(input, &[]);
    assert!(output.contains("\"日本語\""), "Unicode preserved: {output}");
    assert!(output.contains("spawn(async"), "spawn rewritten: {output}");
    assert!(!output.contains("tokio::task::spawn(async"));
    assert!(output.contains("use tokio::task::spawn;"));
}

#[test]
fn test_unicode_in_string_before_path() {
    let input = r#"
fn main() {
    let s = "日本語テスト";
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(output.contains("spawn(async"));
    assert!(output.contains("\"日本語テスト\"")); // Unicode string preserved
}

#[test]
fn test_conflict_between_new_imports() {
    // Multiple 2-segment paths with same short name can't be resolved
    // (at level 1, it would be same-as-original)
    let input = r#"
fn main() {
    module_a::handle();
    module_b::handle();
    module_c::handle();
}
"#;
    let output = process_source(input, &[]);
    // All three conflict on 'handle', can't go up further without being same-as-original
    // All remain unchanged
    assert!(output.contains("module_a::handle()"));
    assert!(output.contains("module_b::handle()"));
    assert!(output.contains("module_c::handle()"));
}

#[test]
fn test_conflict_between_new_imports_with_parent_module() {
    // Paths with same short name AND same parent name can't be resolved
    let input = r#"
fn main() {
    module_a::sub::handle();
    module_b::sub::handle();
    module_c::sub::handle();
}
"#;
    let output = process_source(input, &[]);
    // All three conflict on 'handle', all three conflict on 'sub'
    // Going to level 1 would be same-as-original, so can't be resolved
    assert!(output.contains("module_a::sub::handle()"));
    assert!(output.contains("module_b::sub::handle()"));
    assert!(output.contains("module_c::sub::handle()"));
}

#[test]
fn test_conflict_resolved_with_different_parents() {
    // Paths with same short name but DIFFERENT parent names can be resolved
    let input = r#"
fn main() {
    module_a::foo::handle();
    module_b::bar::handle();
    module_c::baz::handle();
}
"#;
    let output = process_source(input, &[]);
    // All three conflict on 'handle', so all go up to parent level
    // foo, bar, baz are all different, so no conflict
    assert!(output.contains("use module_a::foo;"));
    assert!(output.contains("use module_b::bar;"));
    assert!(output.contains("use module_c::baz;"));
    assert!(output.contains("foo::handle()"));
    assert!(output.contains("bar::handle()"));
    assert!(output.contains("baz::handle()"));
}

#[test]
fn test_preserves_trailing_comment_on_use() {
    // New imports should be inserted after the trailing comment, not in the middle of it
    let input = r#"
use crate::CompileParams; // For documentation purposes.

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // The trailing comment should remain intact
    assert!(output.contains("use crate::CompileParams; // For documentation purposes."));
    assert!(output.contains("use tokio::task::spawn;"));
    // The new import should NOT be inserted in the middle of the comment
    // (the broken pattern would be "// For documentat\nuse tokio::task::spawn;")
    assert!(!output.contains("// For documentat\n"));
}

#[test]
fn test_preserves_trailing_comment_with_unicode() {
    // Ensure multi-byte UTF-8 characters in trailing comments don't break byte offset calculation
    let input = r#"
use crate::Foo; // 日本語コメント

fn main() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // The trailing comment with Unicode should remain intact
    assert!(output.contains("use crate::Foo; // 日本語コメント"));
    assert!(output.contains("use tokio::task::spawn;"));
    // New imports should be on their own line, not breaking the comment
    assert!(!output.contains("日本語コメン\n"));
}

#[test]
fn test_qualified_macro_rewrite() {
    let input = r#"
fn main() {
    anyhow::bail!("error");
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use anyhow::bail;"));
    assert!(output.contains("bail!(\"error\")"));
    assert!(!output.contains("anyhow::bail!"));
}

#[test]
fn test_multiple_qualified_macros() {
    let input = r#"
fn main() {
    anyhow::bail!("error");
    tokio::select! {
        _ = async {} => {}
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use anyhow::bail;"));
    assert!(output.contains("use tokio::select;"));
}

#[test]
fn test_macro_with_ignore_roots() {
    let input = r#"
fn main() {
    anyhow::bail!("error");
    std::println!("hello");
}
"#;
    let output = process_source(input, &["std".to_string()]);
    assert!(output.contains("use anyhow::bail;"));
    assert!(!output.contains("use std::println;"));
    assert!(output.contains("std::println!"));
}

#[test]
fn test_skip_primitive_type_methods() {
    // Primitive types like u32, i64, etc. cannot be imported via `use`
    // e.g., `use u32::try_from;` is invalid Rust
    let input = r#"
fn main() {
    let x = u32::try_from(42u64).unwrap();
    let y = u64::from(42u32);
    let z = i32::try_from(100i64).unwrap();
    let w = usize::try_from(10u32).unwrap();
    let f = f64::from(1.0f32);
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    // No changes should be made - primitive type methods should be skipped
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_use_inside_mod() {
    // Use statements should be placed inside the module where the code is
    let input = r#"
mod tests {
    fn test_foo() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    // Use statement should be inside mod tests, not at file level
    assert!(output.contains("mod tests {\n    use tokio::task::spawn;"));
    assert!(output.contains("spawn(async"));
    // Use statement should NOT be at file level (before mod tests)
    assert!(!output.starts_with("\nuse tokio::task::spawn;"));
}

#[test]
fn test_use_inside_mod_with_existing_use() {
    // New use statements should be placed after existing uses in the module
    let input = r#"
mod tests {
    use std::time::Instant;

    fn test_foo() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    // Use statement should be inside mod tests after the existing use
    assert!(output.contains("use std::time::Instant;\n    use tokio::task::spawn;"));
    assert!(output.contains("spawn(async"));
}

#[test]
fn test_use_in_nested_mod() {
    // Use statements should be placed in the innermost containing module
    let input = r#"
mod outer {
    mod inner {
        fn test_foo() {
            tokio::task::spawn(async {});
        }
    }
}
"#;
    let output = process_source(input, &[]);
    // Use statement should be inside mod inner
    assert!(output.contains("mod inner {\n        use tokio::task::spawn;"));
}

#[test]
fn test_multiple_mods_separate_uses() {
    // Each module should get its own use statements
    let input = r#"
mod mod_a {
    fn foo() {
        tokio::task::spawn(async {});
    }
}

mod mod_b {
    fn bar() {
        std::fs::read_to_string("x");
    }
}
"#;
    let output = process_source(input, &[]);
    // mod_a should have spawn import
    assert!(output.contains("mod mod_a {\n    use tokio::task::spawn;"));
    // mod_b should have read_to_string import
    assert!(output.contains("mod mod_b {\n    use std::fs::read_to_string;"));
}

#[test]
fn test_file_level_and_mod_level() {
    // Uses at file level should stay at file level, mod level should be in mod
    let input = r#"
fn main() {
    std::fs::read_to_string("x");
}

mod tests {
    fn test_foo() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    // File level should have read_to_string
    assert!(output.contains("\nuse std::fs::read_to_string;\n"));
    // mod tests should have spawn (not at file level)
    assert!(output.contains("mod tests {\n    use tokio::task::spawn;"));
}

#[test]
fn test_nested_mods_with_calls_at_each_level() {
    // Test multiple nested modules with calls at each level
    let input = r#"
mod outer {
    fn outer_fn() {
        tokio::task::spawn(async {});
    }

    mod inner {
        fn inner_fn() {
            std::fs::read_to_string("x");
        }

        mod deepest {
            fn deepest_fn() {
                anyhow::bail!("error");
            }
        }
    }
}
"#;
    let output = process_source(input, &[]);
    // outer should have spawn
    assert!(output.contains("mod outer {\n    use tokio::task::spawn;"));
    // inner should have read_to_string
    assert!(output.contains("mod inner {\n        use std::fs::read_to_string;"));
    // deepest should have bail
    assert!(output.contains("mod deepest {\n            use anyhow::bail;"));
}

#[test]
fn test_same_import_in_different_modules() {
    // Same path used in different modules should get imports in each module
    let input = r#"
mod mod_a {
    fn foo() {
        tokio::task::spawn(async {});
    }
}

mod mod_b {
    fn bar() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    // Both modules should have their own spawn import
    assert!(output.contains("mod mod_a {\n    use tokio::task::spawn;"));
    assert!(output.contains("mod mod_b {\n    use tokio::task::spawn;"));
}

#[test]
fn test_mod_in_middle_of_file() {
    // Mod can appear anywhere in a file - code before and after should work
    let input = r#"
fn before_mod() {
    tokio::task::spawn(async {});
}

mod middle {
    fn inside_mod() {
        anyhow::bail!("error");
    }
}

fn after_mod() {
    std::fs::read_to_string("x");
}
"#;
    let output = process_source(input, &[]);
    // File-level uses should be at the top
    assert!(output.contains("use std::fs::read_to_string;"));
    assert!(output.contains("use tokio::task::spawn;"));
    // Module use should be inside the module
    assert!(output.contains("mod middle {\n    use anyhow::bail;"));
    // All calls should be dequalified
    assert!(output.contains("spawn(async"));
    assert!(output.contains("bail!(\"error\")"));
    assert!(output.contains("read_to_string(\"x\")"));
}

#[test]
fn test_use_inside_function_expanded() {
    // `use` inside a function creates a local alias - paths using that alias
    // are now expanded and dequalified.
    // e.g., `use tokio::task;` and `task::spawn()` -> expands to `tokio::task::spawn`
    let input = r#"
fn some_function() {
    use tokio::task;
    task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // Should add use for the expanded path
    assert!(output.contains("use tokio::task::spawn;"));
    // task::spawn should be replaced with spawn
    assert!(output.contains("spawn(async"));
    // The original local import remains (we don't remove it)
    assert!(output.contains("use tokio::task;"));
}

#[test]
fn test_mixed_local_import_and_crate_path() {
    // If there's a local import and a separate crate path, both should be dequalified
    let input = r#"
fn some_function() {
    use tokio::task;
    task::spawn(async {});  // expands to tokio::task::spawn, then dequalified
    std::fs::read_to_string("x");  // crate path, dequalify
}
"#;
    let output = process_source(input, &[]);
    // Should have use for both
    assert!(output.contains("use std::fs::read_to_string;"));
    assert!(output.contains("use tokio::task::spawn;"));
    // Both should be dequalified
    assert!(output.contains("spawn(async"));
    assert!(output.contains("read_to_string(\"x\")"));
}

#[test]
fn test_local_var_in_one_fn_does_not_block_import_in_other_fn() {
    // A local variable inside one function must not prevent a sibling
    // function from getting a clean short-name import.
    let input = r#"
fn a() {
    let spawn = 1;
    let _ = spawn + 1;
}

fn b() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("use tokio::task::spawn;"),
        "expected short-name import, got:\n{output}"
    );
    assert!(output.contains("spawn(async"));
    // The local in `a` is left alone.
    assert!(output.contains("let spawn = 1;"));
}

#[test]
fn test_local_var_in_same_fn_blocks_short_name_import() {
    // When the qualified call site has a local of the same short name in
    // scope, the dequalifier must escalate to the parent module.
    let input = r#"
fn a() {
    let spawn = 1;
    tokio::task::spawn(async {});
    let _ = spawn + 1;
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use tokio::task;"), "expected parent-module import, got:\n{output}");
    assert!(output.contains("task::spawn(async"));
    assert!(!output.contains("use tokio::task::spawn;"));
}

#[test]
fn test_existing_import_shadowed_only_after_local_binding() {
    let input = r#"
mod rune { pub fn text(_: String) {} }
use rune::text;
fn main() {
    text(String::new());
    {
        let text = String::from("test");
        rune::text(text);
    }
    rune::text(String::new());
    let (text): String = String::new();
    rune::text(text);
}
"#;
    let output = process_source(input, &[]);
    assert_eq!(output, input.replace("rune::text(String::new())", "text(String::new())"));
}

#[test]
fn test_for_binding_shadows_function_only_in_loop_body() {
    let input = r#"
use std::env;
fn main() {
    for (key, var) in [("user.name", "JJ_USER"), ("user.email", "JJ_EMAIL")] {
        if let Ok(value) = env::var(var) { println!("{key}: {value}"); }
    }
}
"#;
    assert_eq!(process_source(input, &[]), input);

    let mixed = r#"
use std::env;
fn main() {
    for var in [env::var("KEY").unwrap_or_default()] {
        let _ = env::var(var);
    }
    let _ = env::var("OTHER");
}
"#;
    let output = process_source(mixed, &[]);
    assert!(output.contains("use std::env::var;"), "{output}");
    assert!(output.contains("for var in [var(\"KEY\").unwrap_or_default()]"), "{output}");
    assert!(output.contains("env::var(var)"), "{output}");
    assert!(output.contains("let _ = var(\"OTHER\");"), "{output}");
    assert_eq!(process_source(&output, &[]), output);
}

#[test]
fn test_condition_and_arm_bindings_shadow_only_after_matching() {
    let input = r#"
use std::env::var;
fn check() {
    if let Ok(var) = std::env::var("A") && std::env::var(&var).is_ok() {
        let _ = std::env::var(var);
    } else { let _ = std::env::var("B"); }
    while let Ok(var) = std::env::var("C") { let _ = std::env::var(var); }
    match var("D") {
        Ok(var) if std::env::var(&var).is_ok() => { let _ = std::env::var(var); }
        _ => { let _ = std::env::var("E"); }
    }
}
"#;
    assert_eq!(process_source(input, &[]), input.replace("std::env::var(\"", "var(\""));
}

#[test]
fn test_local_use_shadows_struct_variant_only_in_its_block() {
    let input = r#"
mod model {
    pub enum Operation { Create { path: String } }
    pub enum Kind { Create }
}
use model::Operation;
pub fn build(kind: model::Kind, path: String) -> Operation {
    use model::Kind::Create;
    match kind {
        Create => Operation::Create { path },
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("Create => Operation::Create { path }"), "{output}");
    assert!(!output.contains("use model::Operation::Create;"), "{output}");
    assert!(output.contains("fn build(kind: Kind,"), "{output}");

    let sibling = "pub fn other(path: String) -> Operation { Operation::Create { path } }";
    let output = process_source(&format!("{input}{sibling}\n"), &[]);
    assert!(output.contains("Create => Operation::Create { path }"), "{output}");
    assert!(output.contains("use model::Operation::Create;"), "{output}");
    assert!(output.contains("-> Operation { Create { path } }"), "{output}");
}

#[test]
fn test_local_use_does_not_leak_to_sibling_fn() {
    // A `use` inside one function must not influence path expansion in a
    // sibling function that does not import the same alias.
    let input = r#"
fn a() {
    use std::fs;
    let _ = fs::read_to_string("a");
}

fn b() {
    let _ = fs::read_to_string("b");
}
"#;
    let output = process_source(input, &[]);
    // `a` is rewritten via its own local mapping.
    assert!(output.contains("read_to_string(\"a\")"));
    // `b`'s `fs::read_to_string` must remain literal: there is no `use std::fs;`
    // in scope, so the dequalifier must not invent a top-level expansion.
    assert!(
        output.contains("fs::read_to_string(\"b\")"),
        "expected b's path untouched, got:\n{output}"
    );
}

#[test]
fn test_local_internal_import_not_expanded() {
    // `use crate::foo;` inside a function creates a local alias for an internal module.
    // Paths using that alias should NOT be expanded since adding a file-level import
    // would be redundant.
    let input = r#"
mod commands {
    pub fn execute() {}
}

impl Foo {
    fn bar(self) {
        use crate::commands;
        commands::execute();
    }
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    // No changes should be made - crate::commands is an internal import
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_local_self_import_not_expanded() {
    // `use self::foo;` inside a function creates a local alias for an internal module.
    let input = r#"
mod commands {
    pub fn execute() {}
}

fn bar() {
    use self::commands;
    commands::execute();
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    // No changes should be made - self::commands is an internal import
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_local_super_import_not_expanded() {
    // `use super::foo;` inside a nested function creates a local alias for an internal module.
    let input = r#"
mod commands {
    pub fn execute() {}
}

mod nested {
    fn bar() {
        use super::commands;
        commands::execute();
    }
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    // No changes should be made - super::commands is an internal import
    assert!(matches!(changed, Change::None));
}

#[test]
fn test_local_leaf_import_used_short_adds_no_module_import() {
    // A local `use` that brings a type's leaf name into scope, used in its
    // short form, must not produce a redundant module-level import. The call
    // site is already the desired short form, so the local `use` covers it and
    // a module-level import would be dead. `SshTunnel` also has a module-level
    // import; `TunnelConfig` is imported only locally.
    let input = r#"
use ssh_tunnel::SshTunnel;

fn establish() {
    use ssh_tunnel::{SshTunnel, TunnelConfig};
    let _ = TunnelConfig::new();
    let _ = SshTunnel::new();
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(
        matches!(changed, Change::None),
        "expected no changes; the local use already covers the short names"
    );
}

#[test]
fn test_type_path_simple() {
    // Simple type path should be dequalified
    let input = r#"
fn foo() -> anyhow::Result<()> {
    Ok(())
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use anyhow::Result;"), "Should have use statement");
    assert!(output.contains("Result<()>"), "Should preserve generic parameter");
    // Check that the qualified path in the function signature is gone
    assert!(!output.contains("-> anyhow::Result"), "Should not have qualified path in return type");
}

#[test]
fn test_type_path_nested() {
    // Nested type path like std::collections::HashMap
    let input = r#"
fn foo() -> std::collections::HashMap<String, i32> {
    todo!()
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::collections::HashMap;"));
    assert!(output.contains("HashMap<String, i32>"), "Should preserve generic parameters");
}

#[test]
fn test_type_path_in_struct() {
    // Type path in struct field
    let input = r#"
struct Foo {
    bar: std::sync::Arc<String>,
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::sync::Arc;"));
    assert!(output.contains("Arc<String>"));
}

#[test]
fn test_type_path_multiple() {
    // Multiple type paths in same function
    let input = r#"
fn foo(x: std::sync::Arc<String>) -> anyhow::Result<std::collections::HashMap<String, i32>> {
    todo!()
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use anyhow::Result;"));
    assert!(output.contains("use std::collections::HashMap;"));
    assert!(output.contains("use std::sync::Arc;"));
    assert!(output.contains("Arc<String>"));
    assert!(output.contains("Result<HashMap<String, i32>>"));
}

#[test]
fn test_type_path_with_function_call() {
    // Mix of type paths and function calls
    let input = r#"
fn foo() -> anyhow::Result<()> {
    tokio::task::spawn(async {});
    Ok(())
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use anyhow::Result;"));
    assert!(output.contains("use tokio::task::spawn;"));
    assert!(output.contains("Result<()>"));
    assert!(output.contains("spawn(async"));
}

#[test]
fn test_type_path_with_same_name_import() {
    // When `use anyhow::anyhow;` is present, `anyhow::Error` should still
    // dequalify to `use anyhow::Error;`, NOT `use anyhow::anyhow::Error;`
    let input = r#"
use anyhow::anyhow;

impl FromStr for Config {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> anyhow::Result<Self> {
        if s.is_empty() {
            return Err(anyhow!("empty string"));
        }
        Ok(Config)
    }
}
"#;
    let output = process_source(input, &[]);
    // Should add correct imports
    assert!(
        output.contains("use anyhow::Error;"),
        "Should have `use anyhow::Error;`, got:\n{output}"
    );
    assert!(
        output.contains("use anyhow::Result;"),
        "Should have `use anyhow::Result;`, got:\n{output}"
    );
    // Should NOT have incorrect expanded path
    assert!(
        !output.contains("anyhow::anyhow::Error"),
        "Should NOT have `anyhow::anyhow::Error`, got:\n{output}"
    );
}

#[test]
fn test_prelude_trait_shadowing_prevention() {
    // `From` is in the 2021 prelude. If the file references it as a type,
    // the dequalifier must not insert a `use other::From;` that shadows it.
    let input = r#"
fn check<T: From<u8>>(_: T) {}

fn main() {
    other::From::demo();
}
"#;
    let output = process_source(input, &[]);
    // Should escalate to parent module rather than `use other::From;`.
    assert!(!output.contains("use other::From;"), "must not shadow prelude `From`, got:\n{output}");
}

#[test]
fn test_prelude_type_shadowing_prevention() {
    // When a file uses `Result<T, E>` (prelude's Result), we should NOT import
    // `std::fmt::Result` as that would shadow the prelude type and break the code.
    // std::fmt::Result is `Result<(), Error>` with no type parameters.
    let input = r#"
use std::fmt;

impl fmt::Display for Config {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Config")
    }
}

impl FromStr for Config {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Config)
    }
}
"#;
    let output = process_source(input, &[]);
    // Should dequalify Formatter but NOT Result (since Result<Self, Self::Err> uses prelude's
    // Result)
    assert!(
        output.contains("use std::fmt::Formatter;"),
        "Should have `use std::fmt::Formatter;`, got:\n{output}"
    );
    // Should NOT have `use std::fmt::Result;` as that would shadow the prelude's Result
    assert!(
        !output.contains("use std::fmt::Result;"),
        "Should NOT have `use std::fmt::Result;` (would shadow prelude), got:\n{output}"
    );
    // The return type should stay as fmt::Result (not dequalified)
    assert!(
        output.contains("-> fmt::Result"),
        "Should keep `fmt::Result` qualified, got:\n{output}"
    );
}

#[test]
fn test_cfg_attr_with_inner_cfg_gates_import() {
    // `#[cfg_attr(unix, cfg(feature = "x"))]` makes the item exist when
    // `not(unix) || feature = "x"`. The inserted import must be guarded with
    // the same predicate, not unconditional.
    let input = r#"
#[cfg_attr(unix, cfg(feature = "x"))]
fn a() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // Should emit a cfg-gated import that combines the predicate and inner cfg.
    assert!(output.contains("#[cfg(any(not(unix)"), "Expected combined cfg gate, got:\n{output}");
    assert!(output.contains("use tokio::task::spawn;"), "Expected import line, got:\n{output}");
    // Verify the cfg attribute immediately precedes the use statement.
    let lines: Vec<_> = output.lines().collect();
    let use_idx = lines
        .iter()
        .position(|l| l.trim() == "use tokio::task::spawn;")
        .expect("use line present");
    assert!(use_idx > 0);
    assert!(
        lines[use_idx - 1].trim_start().starts_with("#[cfg("),
        "use must be preceded by cfg attribute, got line: {:?}",
        lines[use_idx - 1]
    );
}

#[test]
fn test_cfg_function_import() {
    // Functions with #[cfg] should generate imports with matching #[cfg]
    let input = r#"
#[cfg(unix)]
fn unix_only() {
    tokio::task::spawn(async {});
}

fn always() {
    std::fs::read_to_string("x");
}
"#;
    let output = process_source(input, &[]);
    // Should have cfg-gated import for spawn
    assert!(
        output.contains("#[cfg(unix)]\nuse tokio::task::spawn;"),
        "Should have cfg-gated import, got:\n{output}"
    );
    // Should have non-gated import for read_to_string
    assert!(
        output.contains("use std::fs::read_to_string;"),
        "Should have non-gated import, got:\n{output}"
    );
    // The cfg-gated import should NOT be on read_to_string
    assert!(
        !output.contains("#[cfg(unix)]\nuse std::fs::read_to_string;"),
        "read_to_string should not be cfg-gated, got:\n{output}"
    );
}

#[test]
fn test_imports_from_test_functions_respect_the_test_configuration() {
    let input = r#"
pub fn production() -> std::path::PathBuf {
    std::path::PathBuf::new()
}

#[test]
fn unit_test() {
    std::thread::yield_now();
    let empty = std::path::PathBuf::new();
    assert_eq!(production(), empty);
}

#[core::prelude::v1::test]
fn qualified_test() {
    let _ = std::cell::Cell::new(0);
}

#[test]
#[cfg(unix)]
fn unix_test() {
    std::thread::sleep(std::time::Duration::ZERO);
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("#[cfg(test)]\nuse std::cell::Cell;"), "got:\n{output}");
    assert!(output.contains("#[cfg(test)]\nuse std::thread::yield_now;"), "got:\n{output}");
    assert!(output.contains("#[cfg(all(test, unix))]\nuse std::thread::sleep;"), "got:\n{output}");
    assert!(output.contains("\nuse std::path::PathBuf;"), "got:\n{output}");
    assert!(!output.contains("#[cfg(test)]\nuse std::path::PathBuf;"), "got:\n{output}");
    assert!(output.contains("    yield_now();"), "got:\n{output}");
    assert!(output.contains("    sleep(Duration::ZERO);"), "got:\n{output}");
}

#[test]
fn test_cfg_mod_import() {
    // Imports inside a cfg-gated module inherit the module's predicate, so
    // repeating it on each import is redundant.
    let input = r#"
#[cfg(test)]
mod tests {
    fn test_foo() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("    use tokio::task::spawn;"),
        "Should have import inside mod, got:\n{output}"
    );
    assert!(
        !output.contains("    #[cfg(test)]\n    use tokio::task::spawn;"),
        "Should not repeat the module's cfg on its import, got:\n{output}"
    );
}

#[test]
fn test_cfg_impl_block_import() {
    // Impl blocks with #[cfg] should generate imports with matching #[cfg]
    let input = r#"
struct Foo;

#[cfg(feature = "async")]
impl Foo {
    fn bar() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    // Should have cfg-gated import
    assert!(
        output.contains("#[cfg(feature = \"async\")]\nuse tokio::task::spawn;"),
        "Should have cfg-gated import for impl block, got:\n{output}"
    );
}

#[test]
fn test_multiple_cfg_attrs() {
    // The module cfg is inherited, while the nested function's additional cfg
    // must still be copied to the import.
    let input = r#"
#[cfg(unix)]
mod platform {
    #[cfg(feature = "async")]
    fn async_unix() {
        tokio::task::spawn(async {});
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("#[cfg(feature = \"async\")]\n    use tokio::task::spawn;"),
        "Should retain only the function's additional cfg on the import, got:\n{output}"
    );
}

#[test]
fn conditional_rename_keeps_fs_used_on_other_targets() {
    let input = r#"
use std::fs::{self, File};
pub fn open() -> std::io::Result<File> {
    fs::create_dir_all(".")?;
    File::open("test")
}
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn rename(from: &str, to: &str) -> std::io::Result<()> {
    fs::rename(from, to)
}
"#;
    let output = process_source(input, &[]);
    // Linux Clippy would otherwise remove `self` and break the Windows build.
    assert!(output.contains("fs::create_dir_all(\".\")?"), "{output}");
    assert!(output.contains("fs::rename(from, to)"), "{output}");
    assert!(output.contains("use std::io::Result;"), "{output}");
    assert_eq!(process_source(&output, &[]), output);
}

#[test]
fn conditional_fallback_does_not_introduce_a_dependency_on_fs() {
    let input = r#"
use std::fs;
fn common() { let _ = fs::read_dir("."); }
#[cfg(windows)]
fn rename() { let _ = std::fs::rename("a", "b"); }
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("let _ = std::fs::rename("), "{output}");
    assert!(output.contains("use std::fs::read_dir;"), "{output}");
}

#[test]
fn fully_rewritable_conditional_uses_can_drop_the_module_import() {
    let input = r#"
use std::fs;
fn common() { let _ = fs::read_dir("."); }
#[cfg(windows)]
fn backup() { let _ = fs::rename("a", "b"); }
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::fs::read_dir;"), "{output}");
    assert!(output.contains("#[cfg(windows)]\nuse std::fs::rename;"), "{output}");
}

#[test]
fn test_same_import_different_cfg() {
    // One import requirement is the union of all conditions that need it.
    let input = r#"
#[cfg(unix)]
fn unix_spawn() {
    tokio::task::spawn(async {});
}

#[cfg(windows)]
fn windows_spawn() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("#[cfg(any(unix, windows))]\nuse tokio::task::spawn;"),
        "Should have one import under the union of both conditions, got:\n{output}"
    );
    assert_eq!(output.matches("use tokio::task::spawn;").count(), 1, "got:\n{output}");
}

#[test]
fn test_weaker_cfg_requirement_subsumes_stronger_one() {
    let input = r#"
#[cfg(feature = "a")]
fn under_a() {
    tokio::task::spawn(async {});
}

#[cfg(feature = "a")]
fn also_under_a() {
    #[cfg(feature = "b")]
    let _task = tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("#[cfg(feature = \"a\")]\nuse tokio::task::spawn;"), "got:\n{output}");
    assert!(!output.contains("all(feature = \"a\", feature = \"b\")"), "got:\n{output}");
    assert_eq!(output.matches("use tokio::task::spawn;").count(), 1, "got:\n{output}");
}

#[test]
fn test_conditional_import_is_not_reused_unconditionally() {
    let input = r#"
#[cfg(test)]
use dependency::run;

fn always() {
    dependency::run();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("dependency::run()"), "got:\n{output}");
    assert!(!output.contains("fn always() {\n    run();"), "got:\n{output}");
}

#[test]
fn test_paths_through_conditional_alias_are_left_unchanged() {
    let input = r#"
#[cfg(test)]
use dependency::service;

#[cfg(test)]
fn test_only() {
    service::run();
}
"#;
    let output = process_source(input, &[]);
    assert_eq!(output, input);
}

#[test]
fn test_cfg_and_non_cfg_same_import() {
    // An unconditional import covers the cfg-gated occurrence too. Emitting a
    // second import would cause E0252 when the predicate is enabled.
    let input = r#"
fn always() {
    tokio::task::spawn(async {});
}

#[cfg(test)]
fn test_only() {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // Should have non-gated import (from always())
    let lines: Vec<&str> = output.lines().collect();
    let has_non_gated = lines.iter().any(|line| {
        line.trim() == "use tokio::task::spawn;"
            && !lines
                .iter()
                .position(|l| *l == *line)
                .map(|i| i > 0 && lines[i - 1].contains("#[cfg"))
                .unwrap_or(false)
    });
    assert!(
        !output.contains("#[cfg(test)]\nuse tokio::task::spawn;"),
        "Should not duplicate an unconditional import, got:\n{output}"
    );
    assert!(has_non_gated, "Should have non-gated import, got:\n{output}");
}

#[test]
fn test_cfg_turbofish_call_gets_matching_import() {
    let input = r#"
async fn shutdown_signal() {
    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();
    #[cfg(not(unix))]
    terminate.await;
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("#[cfg(not (unix))]\nuse std::future::pending;"), "got:\n{output}");
    assert!(output.contains("pending::<()>()"), "got:\n{output}");
}

#[test]
fn test_cfg_on_items_expressions_arms_and_fields() {
    let input = r#"
#[cfg(windows)]
const PLATFORM: fn() = dependency::run;

struct Config {
    #[cfg(windows)]
    value: dependency::Value,
}

fn call(value: bool) {
    #[cfg(windows)]
    dependency::run();

    match value {
        #[cfg(windows)]
        _ => dependency::run(),
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("#[cfg(windows)]\nuse dependency::Value;"), "got:\n{output}");
    assert!(output.contains("#[cfg(windows)]\nuse dependency::run;"), "got:\n{output}");
    assert_eq!(output.matches("use dependency::run;").count(), 1, "got:\n{output}");
}

#[test]
fn test_cfg_on_associated_foreign_items_and_function_arguments() {
    let input = r#"
trait Service {
    #[cfg(windows)]
    const VALUE: dependency::Value;
}

impl Service for () {
    #[cfg(windows)]
    const VALUE: dependency::Value = dependency::Value::new();
}

unsafe extern "C" {
    #[cfg(windows)]
    static VALUE: dependency::Value;
}

fn call(#[cfg(windows)] value: dependency::Value) {}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("#[cfg(windows)]\nuse dependency::Value;"), "got:\n{output}");
    assert_eq!(output.matches("use dependency::Value;").count(), 1, "got:\n{output}");
}

#[test]
fn test_cfg_on_generic_params_struct_values_and_patterns() {
    let input = r#"
struct Wrapper<#[cfg(windows)] T: dependency::Trait> {
    marker: std::marker::PhantomData<T>,
}

fn call(value: Config) {
    let config = Config {
        #[cfg(windows)]
        value: dependency::make(),
    };
    let Config {
        #[cfg(windows)]
        value: dependency::Variant::Value,
    } = config;
}
"#;
    let output = process_source(input, &["std".to_owned()]);
    assert!(output.contains("#[cfg(windows)]\nuse dependency::Trait;"), "got:\n{output}");
    assert!(output.contains("#[cfg(windows)]\nuse dependency::Variant;"), "got:\n{output}");
    assert!(output.contains("#[cfg(windows)]\nuse dependency::make;"), "got:\n{output}");
}

#[test]
fn test_leading_colon_path_is_left_unchanged() {
    let input = r#"
fn call() {
    ::dependency::run();
}
"#;
    let output = process_source(input, &[]);
    assert_eq!(output, input);
}

#[test]
fn test_block_local_import_does_not_replace_outer_binding() {
    let input = r#"
use outer::service;

fn call() {
    {
        use inner::service;
        service::inside();
    }
    service::outside();
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use inner::service::inside;"), "got:\n{output}");
    assert!(output.contains("use outer::service::outside;"), "got:\n{output}");
    assert!(!output.contains("use inner::service::outside;"), "got:\n{output}");
}

#[test]
fn test_alias_used_in_opaque_macro_is_not_partially_dequalified() {
    // `assert!` is intentionally opaque to the rewriter. Rewriting only the
    // visible use of `header` could let a later lint delete the module import,
    // leaving the macro's `header::AUTHORIZATION` unresolved.
    let input = r#"
use axum::http::header;

fn production() {
    let _ = header::COOKIE;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(headers: Headers) {
        assert!(headers.get(header::AUTHORIZATION).is_none());
    }
}
"#;
    let output = process_source(input, &[]);
    assert_eq!(output, input);
}

#[test]
fn test_opaque_macro_protects_binding_not_name_globally() {
    let input = r#"
mod opaque {
    use one::header;

    fn check() {
        assert!(header::ENABLED);
    }
}

mod editable {
    use two::header;

    fn value() {
        let _ = header::VALUE;
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("assert!(header::ENABLED)"), "got:\n{output}");
    assert!(output.contains("use two::header::VALUE;"), "got:\n{output}");
    assert!(output.contains("let _ = VALUE;"), "got:\n{output}");
}

#[test]
fn test_opaque_macro_protects_alias_identity_not_target() {
    let input = r#"
use dependency::service as opaque;
use dependency::service as editable;

fn check() {
    assert!(opaque::ENABLED);
    let _ = editable::VALUE;
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("assert!(opaque::ENABLED)"), "got:\n{output}");
    assert!(output.contains("use dependency::service::VALUE;"), "got:\n{output}");
    assert!(output.contains("let _ = VALUE;"), "got:\n{output}");
}

#[test]
fn test_module_aliases_do_not_leak_into_siblings() {
    let input = r#"
mod first {
    use one::service;

    fn call() {
        service::start();
    }
}

mod second {
    use two::service;

    fn call() {
        service::stop();
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use one::service::start;"), "got:\n{output}");
    assert!(output.contains("use two::service::stop;"), "got:\n{output}");
    assert!(!output.contains("use one::service::stop;"), "got:\n{output}");
    assert!(!output.contains("use two::service::start;"), "got:\n{output}");
}

#[test]
fn test_cfg_exclusive_modules_with_same_name_have_distinct_scopes() {
    let input = r#"
#[cfg(unix)]
mod platform {
    fn run() {
        unix_dependency::start();
    }
}

#[cfg(windows)]
mod platform {
    fn run() {
        windows_dependency::stop();
    }
}
"#;
    let output = process_source(input, &[]);
    let unix_module = output.split("#[cfg(windows)]").next().unwrap();
    let windows_module = output.split("#[cfg(windows)]").nth(1).unwrap();
    assert!(unix_module.contains("use unix_dependency::start;"), "got:\n{output}");
    assert!(!unix_module.contains("windows_dependency::stop"), "got:\n{output}");
    assert!(windows_module.contains("use windows_dependency::stop;"), "got:\n{output}");
    assert!(!windows_module.contains("unix_dependency::start"), "got:\n{output}");
}

#[test]
fn test_self_import_expansion() {
    // When `io` is imported via `{self}`, paths like `io::stdin()` should be expanded
    // to `std::io::stdin` and dequalified to `stdin()`.
    let input = r#"
use std::io::{self, ErrorKind};

fn main() {
    io::stdin();
}
"#;
    let output = process_source(input, &[]);
    // Should add import for stdin
    assert!(
        output.contains("use std::io::stdin;"),
        "Should have `use std::io::stdin;`, got:\n{output}"
    );
    // Should dequalify io::stdin() to stdin()
    assert!(
        output.contains("stdin()") && !output.contains("io::stdin()"),
        "Should dequalify io::stdin() to stdin(), got:\n{output}"
    );
}

#[test]
fn test_chained_import_expansion() {
    // When `io` is imported via `{self}`, and then `use io::stdout;` is used,
    // paths like `io::stdin()` should still be expanded correctly.
    let input = r#"
use std::io::{self, ErrorKind};
use io::stdout;

fn main() {
    io::stdin();
    stdout();
}
"#;
    let output = process_source(input, &[]);
    // Should add import for stdin
    assert!(
        output.contains("use std::io::stdin;"),
        "Should have `use std::io::stdin;`, got:\n{output}"
    );
    // Should dequalify io::stdin() to stdin()
    assert!(
        output.contains("stdin()") && !output.contains("io::stdin()"),
        "Should dequalify io::stdin() to stdin(), got:\n{output}"
    );
    // stdout() should remain (already imported via chained import)
    assert!(output.contains("stdout()"), "Should keep stdout(), got:\n{output}");
}

#[test]
fn test_self_import_with_qualified_call_to_existing_import() {
    // When `stdout` is already imported via chained import, and we call `io::stdout()`,
    // the tool should recognize it conflicts and use parent module import OR leave it alone
    // since `stdout` is already available.
    let input = r#"
use std::io::{self, ErrorKind};
use io::stdout;

fn main() {
    io::stdin();
    io::stdout();
}
"#;
    let output = process_source(input, &[]);
    println!("Output:\n{output}");
    // Should add import for stdin
    assert!(
        output.contains("use std::io::stdin;"),
        "Should have `use std::io::stdin;`, got:\n{output}"
    );
    // io::stdout() should be rewritten to just stdout() since it's already imported
    // OR it could be kept as io::stdout() if there's a conflict resolution issue
    // The key is we shouldn't add a duplicate import for stdout
    let stdout_import_count =
        output.matches("use std::io::stdout;").count() + output.matches("use io::stdout;").count();
    assert!(stdout_import_count <= 1, "Should not have duplicate stdout imports, got:\n{output}");
}

#[test]
fn test_naturalize_example_scenario() {
    // This replicates the exact structure of examples/naturalize.rs
    let input = r#"
use std::{
    io::{self, ErrorKind, IsTerminal, Write},
    process::{Command, Stdio},
    sync::LazyLock,
    time::Duration,
};

use io::stdout;

fn spinner() {
    if !io::stdin().is_terminal() {
        return;
    }
}

fn print(s: &str) {
    if let Err(e) = writeln!(io::stdout(), "{s}") {}
}
"#;
    let output = process_source(input, &[]);
    println!("Input:\n{input}");
    println!("Output:\n{output}");
    // io::stdin() should be dequalified
    assert!(
        output.contains("use std::io::stdin;"),
        "Should have `use std::io::stdin;`, got:\n{output}"
    );
}

#[test]
fn test_qualified_path_with_existing_matching_import() {
    // When `stdout` is already imported via chained import `use io::stdout;`,
    // and we call `io::stdout()`, it should be rewritten to `stdout()`
    // WITHOUT adding a new import (since the existing import already covers it).
    let input = r#"
use std::io::{self, stdin};
use io::stdout;

fn main() {
    stdin();
    io::stdout();
}
"#;
    let output = process_source(input, &[]);
    println!("Output:\n{output}");
    // io::stdout() should be rewritten to stdout()
    assert!(
        output.contains("stdout()") && !output.contains("io::stdout()"),
        "Should rewrite io::stdout() to stdout(), got:\n{output}"
    );
    // Should NOT add another import for stdout (already imported)
    assert!(
        !output.contains("use std::io::stdout;"),
        "Should NOT add duplicate import for stdout, got:\n{output}"
    );
    // Original import should remain
    assert!(
        output.contains("use io::stdout;"),
        "Should keep original chained import, got:\n{output}"
    );
}

#[test]
fn test_simple_example_scenario() {
    // Simpler version without macros (macros don't get parsed by syn)
    let input = r#"
use io::IsTerminal;
use io::stdout;
use std::io::{self, stdin};

fn main() {
    let _ = stdin().is_terminal();
    let _ = io::stdout().is_terminal();
}
"#;
    let output = process_source(input, &[]);
    println!("Output:\n{output}");
    // io::stdout() should be rewritten to stdout()
    assert!(
        output.contains("stdout().is_terminal()") && !output.contains("io::stdout()"),
        "Should rewrite io::stdout() to stdout(), got:\n{output}"
    );
}

#[test]
fn test_format_macro_args() {
    // Qualified paths inside format macros should be detected and rewritten
    let input = r#"
use std::io::{self, stdin};
use io::stdout;

fn main() {
    println!("{:?}", io::stdout().is_terminal());
    eprintln!("{}", std::env::var("HOME").unwrap());
}
"#;
    let output = process_source(input, &[]);
    println!("Output:\n{output}");
    // io::stdout() inside println! should be rewritten to stdout()
    assert!(
        output.contains("println!(\"{:?}\", stdout().is_terminal())"),
        "Should rewrite io::stdout() to stdout() inside println!, got:\n{output}"
    );
    // std::env::var should be rewritten
    assert!(output.contains("use std::env::var;"), "Should add use std::env::var, got:\n{output}");
    assert!(
        output.contains("var(\"HOME\")"),
        "Should rewrite std::env::var to var, got:\n{output}"
    );
}

#[test]
fn test_trait_impl_path() {
    // Qualified trait paths in impl blocks should be dequalified
    let input = r#"
struct Config;

impl std::str::FromStr for Config {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Config)
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("use std::str::FromStr;"),
        "Should add `use std::str::FromStr;`, got:\n{output}"
    );
    assert!(
        output.contains("impl FromStr for Config"),
        "Should rewrite `impl std::str::FromStr` to `impl FromStr`, got:\n{output}"
    );
    assert!(
        !output.contains("impl std::str::FromStr"),
        "Should not contain qualified trait path, got:\n{output}"
    );
}

#[test]
fn test_struct_literal_dequalify() {
    // Struct literals with qualified paths should be dequalified
    let input = r#"
fn main() {
    let opt = mycrate::Options {
        field: 1,
    };
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use mycrate::Options;"), "Should import Options, got:\n{output}");
    assert!(
        output.contains("let opt = Options {"),
        "Should rewrite to Options {{ }}, got:\n{output}"
    );
    assert!(
        !output.contains("mycrate::Options {"),
        "Should not contain qualified struct literal, got:\n{output}"
    );
}

#[test]
fn test_struct_literal_deep_path() {
    // Deeply nested struct literal paths
    let input = r#"
fn main() {
    let opt = a::b::Config {
        field: 1,
    };
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use a::b::Config;"), "Should import Config, got:\n{output}");
    assert!(
        output.contains("let opt = Config {"),
        "Should rewrite to Config {{ }}, got:\n{output}"
    );
}

#[test]
fn test_type_method_with_already_imported_type() {
    // When the type is already imported, should not add a duplicate import
    let input = r#"
use mycrate::MyType;

fn main() {
    mycrate::MyType::new();
}
"#;
    let output = process_source(input, &[]);
    // Should rewrite to MyType::new()
    assert!(
        output.contains("MyType::new()") && !output.contains("mycrate::MyType::new()"),
        "Should rewrite to MyType::new(), got:\n{output}"
    );
    // Should NOT add a duplicate import
    let import_count = output.matches("use mycrate::MyType;").count();
    assert_eq!(import_count, 1, "Should have exactly one import, got:\n{output}");
}

#[test]
fn test_type_method_conflict_with_existing_name() {
    // When the type name conflicts, should use parent module import
    let input = r#"
struct MyType;

fn main() {
    mycrate::sub::MyType::new();
}
"#;
    let output = process_source(input, &[]);
    // MyType conflicts with local struct, should import parent module
    assert!(output.contains("use mycrate::sub;"), "Should import parent module, got:\n{output}");
    assert!(
        output.contains("sub::MyType::new()"),
        "Should rewrite to sub::MyType::new(), got:\n{output}"
    );
}

#[test]
fn test_glob_import_conflict() {
    // When a glob import brings a name into scope and it's used unqualified,
    // importing the same name from another module would shadow it.
    // The tool should escalate to a parent module import.
    let input = r#"
use lsp_types::*;

fn foo(loc: Location) {
    other::types::Location::new();
}
"#;
    let output = process_source(input, &[]);
    // Location is used unqualified (from glob), so importing other::types::Location
    // would shadow it. Should escalate to parent module.
    assert!(
        output.contains("use other::types;"),
        "Should import parent module to avoid shadowing glob name, got:\n{output}"
    );
    assert!(
        output.contains("types::Location::new()"),
        "Should rewrite to types::Location::new(), got:\n{output}"
    );
    assert!(
        !output.contains("use other::types::Location;"),
        "Should NOT import Location directly, got:\n{output}"
    );
}

#[test]
fn test_glob_import_used_as_expression_path_root() {
    // The parent imports std::cell::Cell, used only through Cell::new.
    let input = r#"
use super::*;
pub fn paint(_: crate::layout::Cell) { let _ = Cell::new(0); }
"#;
    let output = process_source(input, &[]);
    assert!(!output.contains("use crate::layout::Cell;"), "got:\n{output}");
    assert!(output.contains("paint(_: layout::Cell)"), "got:\n{output}");
    assert!(output.contains("Cell::new(0)"), "got:\n{output}");
}

#[test]
fn test_glob_import_no_conflict() {
    // When a glob import exists but the name being imported doesn't conflict
    // with any unqualified name in the file, it should import normally.
    let input = r#"
use lsp_types::*;

fn foo(loc: Location) {
    tokio::task::spawn(async {});
}
"#;
    let output = process_source(input, &[]);
    // "spawn" is not used unqualified anywhere, so no conflict with the glob.
    assert!(
        output.contains("use tokio::task::spawn;"),
        "Should import spawn directly (no conflict with glob), got:\n{output}"
    );
    assert!(output.contains("spawn(async"), "Should rewrite to spawn(), got:\n{output}");
}

#[test]
fn test_glob_import_in_module() {
    // Glob imports inside inline modules should be detected too.
    let input = r#"
mod inner {
    use lsp_types::*;

    fn foo(loc: Location) {
        other::types::Location::new();
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("use other::types;"),
        "Should import parent module in module scope with glob, got:\n{output}"
    );
    assert!(
        output.contains("types::Location::new()"),
        "Should rewrite to types::Location::new(), got:\n{output}"
    );
}

#[test]
fn test_skip_turbofish_generics() {
    // When the type arg inside the turbofish is already imported (single segment),
    // the outer path with turbofish must not be rewritten — the span replacement
    // would drop the ::<...> generics.
    let input = r#"
use gray_matter::{Matter, engine::YAML};

fn parse(content: &str) {
    let m = Matter::<YAML>::new();
}
"#;
    let output = process_source(input, &[]);
    // The turbofish ::<YAML> must be preserved intact
    assert!(
        output.contains("Matter::<YAML>::new()"),
        "Should preserve turbofish generics, got:\n{output}"
    );
}

#[test]
fn test_turbofish_inner_path_dequalified() {
    // When a qualified path appears inside turbofish generics, the inner path
    // should be dequalified (as a separate type path), while the outer turbofish
    // structure is preserved.
    let input = r#"
use gray_matter::Matter;

fn parse(content: &str) {
    let m = Matter::<gray_matter::engine::YAML>::new();
}
"#;
    let output = process_source(input, &[]);
    assert!(
        output.contains("use gray_matter::engine::YAML;"),
        "Should import inner type path, got:\n{output}"
    );
    assert!(
        output.contains("Matter::<YAML>::new()"),
        "Should dequalify inner path but preserve turbofish, got:\n{output}"
    );
}

#[test]
fn test_trait_default_fn_param_blocks_import() {
    // A parameter inside a trait's default-impl body must shadow potential
    // short-name imports the same way it would in inherent or impl methods.
    let input = r#"
trait T {
    fn run(&self, read_to_string: u32) {
        std::fs::read_to_string("x").unwrap();
        let _ = read_to_string;
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        !output.contains("use std::fs::read_to_string;"),
        "must not import a short name colliding with a default-fn param, got:\n{output}"
    );
}

#[test]
fn test_pat_path_match_arm() {
    let input = r#"
mod inner {
    pub enum Color { Red, Green, Blue }
}

fn name(c: inner::Color) -> &'static str {
    match c {
        inner::Color::Red => "r",
        inner::Color::Green => "g",
        inner::Color::Blue => "b",
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use inner::Color;"), "expected import, got:\n{output}");
    assert!(output.contains("Color::Red"), "expected pat path rewrite, got:\n{output}");
}

#[test]
fn test_pat_tuple_struct_in_match() {
    let input = r#"
mod inner {
    pub enum Msg { Hello(u32) }
    pub fn make(n: u32) -> Msg { Msg::Hello(n) }
}

fn show(n: u32) {
    if let inner::Msg::Hello(v) = inner::make(n) {
        let _ = v;
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use inner::Msg;"), "expected import, got:\n{output}");
    assert!(
        output.contains("Msg::Hello(n)"),
        "expected dequalified tuple-struct pat, got:\n{output}"
    );
}

#[test]
fn test_pat_struct_in_match() {
    let input = r#"
mod inner {
    pub struct Point { pub x: i32, pub y: i32 }
}

fn x_of(p: inner::Point) -> i32 {
    let inner::Point { x, .. } = p;
    x
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use inner::Point;"), "expected import, got:\n{output}");
    assert!(
        output.contains("let Point { x, .. }"),
        "expected dequalified struct pat, got:\n{output}"
    );
}

#[test]
fn test_enum_variants_consistent_in_match() {
    // All four match arms should be left in `Type::Variant` form, since the
    // enclosing type `Commands` is already imported. The struct-variant arms
    // must NOT be deepened to bare `PrepareForNewRelease` — that would diverge
    // from how unit variants and tuple-struct variants are handled.
    let input = r#"
mod args {
    pub enum Commands {
        PrepareForNewRelease { redash_queries_path: String },
        DownloadRedashQueries { output_path: String },
        UpdateM43PatchVersion,
        UpdateSubmodules,
    }
}

use crate::args::Commands;

fn execute(command: Commands) {
    match command {
        Commands::PrepareForNewRelease { redash_queries_path: _ } => {}
        Commands::DownloadRedashQueries { output_path: _ } => {}
        Commands::UpdateM43PatchVersion => {}
        Commands::UpdateSubmodules => {}
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        !output.contains("use crate::args::Commands::PrepareForNewRelease;"),
        "must not deepen import past the type, got:\n{output}"
    );
    assert!(
        !output.contains("use crate::args::Commands::DownloadRedashQueries;"),
        "must not deepen import past the type, got:\n{output}"
    );
    ["PrepareForNewRelease", "DownloadRedashQueries", "UpdateM43PatchVersion", "UpdateSubmodules"]
        .iter()
        .for_each(|v| {
            assert!(
                output.contains(&format!("Commands::{v}")),
                "expected Commands::{v} to remain qualified, got:\n{output}"
            );
        });
}

#[test]
fn test_trait_bound_dequalify() {
    // Qualified paths in generic constraints should be dequalified.
    let input = r#"
fn print<T: std::fmt::Display>(x: T) {
    let _ = x;
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::fmt::Display;"), "expected import, got:\n{output}");
    assert!(output.contains("T: Display"), "expected dequalified bound, got:\n{output}");
}

#[test]
fn test_where_clause_dequalify() {
    let input = r#"
fn make<T>() -> T
where
    T: std::default::Default,
{
    T::default()
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::default::Default;"), "expected import, got:\n{output}");
    assert!(output.contains("T: Default"), "expected dequalified where bound, got:\n{output}");
}

#[test]
fn test_bare_path_expression() {
    // Qualified paths used as values (not called) should be dequalified.
    let input = r#"
fn main() {
    let f = std::fs::read_to_string;
    let _ = f;
}
"#;
    let output = process_source(input, &[]);
    assert!(output.contains("use std::fs::read_to_string;"), "expected import, got:\n{output}");
    assert!(
        output.contains("let f = read_to_string;"),
        "expected bare path to be rewritten, got:\n{output}"
    );
}

#[test]
fn test_insert_below_inner_attrs_when_no_use() {
    // When a file has no `use` statements, new imports must be inserted after
    // any inner attributes / module doc comments. Otherwise the resulting
    // file places a `use` above `#![…]` / `//! …`, which is invalid Rust.
    let input = r#"#![allow(dead_code)]
//! Module doc.

fn main() {
    std::fs::read_to_string("foo");
}
"#;
    let output = process_source(input, &[]);
    let attr_pos = output.find("#![allow(dead_code)]").unwrap();
    let doc_pos = output.find("//! Module doc.").unwrap();
    let use_pos = output.find("use std::fs::read_to_string;").unwrap();
    assert!(
        use_pos > attr_pos && use_pos > doc_pos,
        "use must come after inner attrs and module docs, got:\n{output}"
    );
}

#[test]
fn test_existing_alias_already_optimal() {
    // When sibling paths already use an existing alias (`factoring_models` from
    // `use m43::commands::factoring_models;`), the resolver previously climbed
    // past that alias to import the grandparent `commands`, rewriting one call
    // to `commands::factoring_models::handle` and leaving the others. The
    // alias level is already the optimal short form — no change should occur.
    let input = r#"
use m43::commands::factoring_models;
use m43::commands::factoring_routes;
use m43::commands::snowflake;

fn main() {
    let cmd = ();
    factoring_models::handle(cmd);
    factoring_routes::handle(cmd);
    snowflake::handle(cmd);
}
"#;
    let mut file = NamedTempFile::new().unwrap();
    file.write_all(input.as_bytes()).unwrap();
    let path = file.path().to_path_buf();
    let changed = process_file(&path, &Options::default()).unwrap();
    assert!(matches!(changed, Change::None), "expected no change");
}

#[test]
fn test_parent_import_covers_sibling_calls() {
    // Three fully-qualified sibling paths whose short names collide with
    // local `mod` declarations must all rewrite via the same parent import,
    // not just the alphabetically-first one.
    let input = r#"
mod factoring_models;
mod factoring_routes;
mod snowflake;

fn main() {
    let cmd = ();
    m43::commands::factoring_models::handle(cmd);
    m43::commands::factoring_routes::handle(cmd);
    m43::commands::snowflake::handle(cmd);
}
"#;
    let output = process_source(input, &[]);
    assert_eq!(output.matches("use m43::commands;").count(), 1);
    assert!(output.contains("commands::factoring_models::handle(cmd)"));
    assert!(output.contains("commands::factoring_routes::handle(cmd)"));
    assert!(output.contains("commands::snowflake::handle(cmd)"));
    assert!(!output.contains("m43::commands::factoring_models::handle"));
    assert!(!output.contains("m43::commands::factoring_routes::handle"));
    assert!(!output.contains("m43::commands::snowflake::handle"));
}

#[test]
fn test_glob_reexported_type_in_nested_scope_is_noop() {
    // `Png` is imported at file scope and re-exported into `mod tests` via
    // `use super::*`. The call `Png::new()` is already in its short, in-scope
    // form, so the tool must leave it alone. It must NOT escalate to a
    // parent-module import — `use super::inner;` is relative to the file module
    // and would be unresolved inside `mod tests` (`super` there is the file).
    let input = r#"
use super::inner::Png;

fn use_type(_p: &Png) {}

#[cfg(test)]
mod tests {
    use super::*;

    fn t() {
        let _png = Png::new();
    }
}
"#;
    let output = process_source(input, &[]);
    assert!(
        !output.contains("use super::inner;"),
        "must not emit a parent-module import relative to the wrong scope, got:\n{output}"
    );
    assert!(
        !output.contains("inner::Png::new"),
        "must not requalify an already-short, in-scope call, got:\n{output}"
    );
    assert!(output.contains("Png::new()"), "should leave the call unchanged, got:\n{output}");
}
