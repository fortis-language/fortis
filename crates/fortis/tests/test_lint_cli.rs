//! Lint subcommand: warnings are reported without cancelling execution.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-lint-cli-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.ft"), source).unwrap();
        Self(root)
    }

    fn write(&self, name: &str, body: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, body).unwrap();
        path
    }

    fn run(&self, command: &str, flags: &[&str]) -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
        cmd.arg(command).arg(self.0.join("main.ft"));
        cmd.args(flags);
        cmd.output().unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn stderr(result: &Output) -> String {
    String::from_utf8_lossy(&result.stderr).into_owned()
}

fn stdout(result: &Output) -> String {
    String::from_utf8_lossy(&result.stdout).into_owned()
}

#[test]
fn a_warning_is_shown_but_check_and_run_succeed() {
    let case = Case::new(
        "main() {
             unused as int = 1;
             std::io::print(\"done\");
         }",
    );

    let checked = case.run("check", &[]);
    assert_eq!(checked.status.code(), Some(0));
    assert_eq!(stdout(&checked).trim(), "ok");
    assert!(
        stderr(&checked).contains("warning[W1001]"),
        "{:?}",
        checked
    );
    assert!(
        stderr(&checked).contains("compiled with 1 warning"),
        "{:?}",
        checked
    );

    let ran = case.run("run", &[]);
    assert_eq!(ran.status.code(), Some(0));
    assert!(stdout(&ran).contains("done"));
    assert!(stderr(&ran).contains("warning[W1001]"), "{:?}", ran);
}

#[test]
fn deny_warnings_fails_before_the_program_runs() {
    let case = Case::new(
        "main() {
             unused as int = 1;
             std::io::print(\"done\");
         }",
    );
    let result = case.run("run", &["--deny-warnings"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(!stdout(&result).contains("done"), "{:?}", result);
    let said = stderr(&result);
    assert!(said.contains("error[W1001]"), "{said}");
    assert!(said.contains("could not compile"), "{said}");
}

#[test]
fn allow_removes_the_warning_without_touching_errors() {
    let case = Case::new("main() { unused as int = 1; }");
    let result = case.run("check", &["--allow", "unused_variable"]);
    assert_eq!(result.status.code(), Some(0));
    assert!(stderr(&result).is_empty(), "{:?}", result);

    let broken = Case::new("main() { answer as bool = 1; }");
    let result = broken.run("check", &["--allow", "unused_variable"]);
    assert_eq!(result.status.code(), Some(1));
    assert!(stderr(&result).contains("error[E"), "{:?}", result);
}

#[test]
fn forbid_in_config_denies_and_a_flag_cannot_lower_it() {
    let case = Case::new("main() { unused as int = 1; }");
    case.write("fortis.lint", "unused_variable = forbid\n");

    let denied = case.run("check", &[]);
    assert_eq!(denied.status.code(), Some(1));
    let said = stderr(&denied);
    assert!(said.contains("error[W1001]"), "{said}");
    assert!(!said.contains("warning[W1001]"), "{said}");

    let lowered = case.run("check", &["--warn", "unused_variable"]);
    assert_eq!(lowered.status.code(), Some(2));
    let said = stderr(&lowered);
    assert!(said.contains("error[E0005]"), "{said}");
    assert!(
        said.contains("forbidden and cannot be lowered"),
        "{said}"
    );
}

#[test]
fn forbid_survives_a_deny_and_a_later_allow() {
    let case = Case::new("main() { unused as int = 1; }");
    case.write("fortis.lint", "unused_variable = forbid\n");
    let denied = case.run("check", &["--deny", "unused_variable"]);
    assert_eq!(denied.status.code(), Some(1), "{denied:?}");
    let said = stderr(&denied);
    assert!(said.contains("error[W1001]"), "{said}");

    let lowered = case.run(
        "check",
        &["--deny", "unused_variable", "--allow", "unused_variable"],
    );
    assert_eq!(lowered.status.code(), Some(2), "{lowered:?}");
    assert!(
        stderr(&lowered).contains("forbidden and cannot be lowered"),
        "{lowered:?}"
    );

    let file = Case::new("main() { unused as int = 1; }");
    file.write(
        "fortis.lint",
        "unused_variable = forbid\nunused_variable = deny\n\
         unused_variable = allow\n",
    );
    let result = file.run("check", &[]);
    assert_eq!(result.status.code(), Some(2), "{result:?}");
    assert!(
        stderr(&result).contains("forbidden and cannot be lowered"),
        "{result:?}"
    );
}

#[test]
fn a_parent_config_is_found_from_a_relative_input_path() {
    let case = Case::new("main() { unused as int = 1; }");
    case.write("fortis.lint", "unused_variable = deny\n");
    let sub = case.0.join("sub");
    fs::create_dir_all(&sub).unwrap();
    fs::write(sub.join("main.ft"), "main() { unused as int = 1; }")
        .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .current_dir(&sub)
        .args(["check", "main.ft"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{:?}", out);
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(said.contains("error[W1001]"), "{said}");
}

#[test]
fn an_imported_check_keeps_the_import_used() {
    let case = Case::new("use lib;\nmain() {}\n");
    case.write(
        "lib.ft",
        "private actual() as int (pure) { return 1; }\n\
         test checks_actual { assert actual() == 2; }\n",
    );
    let checked = case.run("check", &[]);
    assert_eq!(checked.status.code(), Some(0), "{checked:?}");
    assert!(
        !stderr(&checked).contains("W1002"),
        "{}",
        stderr(&checked)
    );
    let tested = case.run("test", &[]);
    assert_eq!(tested.status.code(), Some(1), "{tested:?}");
    assert!(stdout(&tested).contains("checks_actual: mismatch"), "{tested:?}");
}

#[test]
fn an_explicit_config_replaces_the_nearest_one() {
    let case = Case::new("main() { unused as int = 1; }");
    case.write("fortis.lint", "unused_variable = forbid\n");
    let elsewhere =
        case.write("quiet.lint", "unused_variable = allow\n");

    let result =
        case.run("check", &["--config", &elsewhere.to_string_lossy()]);
    assert_eq!(result.status.code(), Some(0), "{:?}", result);
    assert!(!stderr(&result).contains("W1001"), "{:?}", result);
}

#[test]
fn lex_and_parse_do_not_run_lint_rules() {
    for command in ["lex", "parse"] {
        let case = Case::new("main() { }");
        let result = case.run(command, &["--deny-warnings"]);
        assert_eq!(
            result.status.code(),
            Some(2),
            "{command}: {:?}",
            result
        );
        assert!(
            stderr(&result).contains("error[E0004]"),
            "{:?}",
            result
        );
    }
}

#[test]
fn an_unknown_rule_is_a_driver_error() {
    let case = Case::new("main() { }");
    let result = case.run("check", &["--allow", "no_such_rule"]);
    assert_eq!(result.status.code(), Some(2));
    let said = stderr(&result);
    assert!(said.contains("error[E0005]"), "{said}");
    assert!(said.contains("unknown lint rule"), "{said}");
}

#[test]
fn a_program_with_errors_shows_no_lint() {
    let case = Case::new(
        "main() {
             unused as int = 1;
             answer as bool = 1;
         }",
    );
    let result = case.run("check", &[]);
    assert_eq!(result.status.code(), Some(1));
    let said = stderr(&result);
    assert!(!said.contains("warning["), "{said}");
    assert!(!said.contains("W1001"), "{said}");
}

#[test]
fn a_warning_free_program_is_silent() {
    let case = Case::new("main() { std::io::print(\"clean\"); }");
    let result = case.run("check", &[]);
    assert_eq!(result.status.code(), Some(0));
    assert!(stderr(&result).is_empty(), "{:?}", result);
    assert_eq!(stdout(&result).trim(), "ok");
}

#[test]
fn a_module_nobody_names_is_reported_at_its_use() {
    let case = Case::new(
        "use prices;
         use cart;
         main() { std::io::print(\"{cart::total(2)}\"); }",
    );
    case.write(
        "prices.ft",
        "public unused_rate() as int (pure) { return 1; }",
    );
    case.write(
        "cart.ft",
        "public total(n as int) as int (panic) { return n * 2; }",
    );
    let checked = case.run("check", &[]);
    assert_eq!(checked.status.code(), Some(0));
    let said = stderr(&checked);
    assert!(said.contains("warning[W1002]"), "{said}");
    assert!(
        said.contains("module `prices` is used for nothing"),
        "{said}"
    );
    assert!(!said.contains("module `cart`"), "{said}");
}
