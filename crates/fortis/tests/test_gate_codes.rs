//! Code gate: every refusal carries a code, every rule has error severity,
//! and rendered output matches the snapshot verbatim.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use fortis_diagnostics::{Code, rule, rules};

struct Case(PathBuf);

/// Command outcome (exit code and captured streams).
#[derive(Debug)]
struct Ran {
    code: Option<i32>,
    out: String,
    err: String,
}

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-gate-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.ft"), source).unwrap();
        Self(root)
    }

    fn write(&self, name: &str, bytes: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), bytes).unwrap();
    }

    /// Pass a relative filename with an isolated cwd so printed paths do not
    /// depend on the temp directory.
    fn run(&self, args: &[&str]) -> Ran {
        let output = Command::new(env!("CARGO_BIN_EXE_fortis"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap();
        Ran {
            code: output.status.code(),
            out: String::from_utf8_lossy(&output.stdout).into_owned(),
            err: String::from_utf8_lossy(&output.stderr).into_owned(),
        }
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

/// Every usage, read, and compile error carries a code and every trap names
/// its reason (`I1003` and `I1004` are tested separately).
#[test]
fn usage_errors_honor_json_format() {
    let case = Case::new("main() {}\n");
    for args in [
        &["--format", "json", "check", "main.ft", "--unknown"][..],
        &["--format", "json", "unknown", "main.ft"][..],
        &["--format", "json", "--explain", "E9999"][..],
    ] {
        let got = case.run(args);
        assert_eq!(got.code, Some(2), "{args:?}: {got:?}");
        let line = got.err.lines().next().unwrap_or("");
        assert!(line.starts_with('{'), "{args:?}: {}", got.err);
        assert!(line.contains("\"code\":\"E0004\""), "{args:?}: {}", got.err);
        assert!(
            line.contains("\"severity\":\"error\""),
            "{args:?}: {}",
            got.err
        );
    }
}

#[test]
fn every_cli_failure_has_code() {
    let rows: &[(&str, &str, &[&str], i32, &str)] = &[
        (
            "usage",
            "main() {}\n",
            &[],
            2,
            "error[E0004]",
        ),
        (
            "explain takes a code and nothing else",
            "main() {}\n",
            &["check", "main.ft", "--explain", "E4001"],
            2,
            "error[E0004]",
        ),
        (
            "unknown explained code",
            "main() {}\n",
            &["--explain", "NOPE"],
            2,
            "error[E0004]",
        ),
        (
            "lex does not take lint flags",
            "main() {}\n",
            &["lex", "main.ft", "--allow", "error"],
            2,
            "error[E0004]",
        ),
        (
            "unknown lint rule",
            "main() {}\n",
            &["check", "main.ft", "--allow", "E4001"],
            2,
            "error[E0005]",
        ),
        (
            "missing config file",
            "main() {}\n",
            &["check", "main.ft", "--config", "gone.lint"],
            2,
            "error[E0005]",
        ),
        (
            "missing input file",
            "main() {}\n",
            &["check", "gone.ft"],
            2,
            "error[E0001]",
        ),
        (
            "parse error",
            "main() { x as int = ; }\n",
            &["check", "main.ft"],
            1,
            "error[E2001]",
        ),
        (
            "type error",
            "main() { x as int = 1; y as string = x; }\n",
            &["check", "main.ft"],
            1,
            "error[E4001]",
        ),
        (
            "missing module",
            "use gone;\nmain() {}\n",
            &["check", "main.ft"],
            1,
            "error[E8001]",
        ),
        (
            "unknown module",
            "main() { shop::buy(); }\n",
            &["check", "main.ft"],
            1,
            "error[E8010]",
        ),
        (
            "no main to run",
            "f() { std::io::print(\"a\"); }\n",
            &["run", "main.ft"],
            1,
            "error[E3007]",
        ),
        (
            "no machine code",
            "main() { lo as i128 = 1; hi as i128 = 3; for n in lo..hi { std::io::print(\"{n}\"); } }",
            &["object", "main.ft"],
            1,
            "error[E9005]",
        ),
        (
            "runtime trap",
            "main() {
                 xs as List<int> = [];
                 n as int = xs[0];
                 std::io::print(\"{n}\");
             }\n",
            &["run", "main.ft"],
            101,
            "runtime trap[R1004]",
        ),
    ];
    for (name, source, args, expected, said) in rows {
        let result = Case::new(source).run(args);
        assert_eq!(
            result.code,
            Some(*expected),
            "{name}: {result:?}"
        );
        let text = &result.err;
        assert!(text.contains(said), "{name}: {text}");
    }

    let case = Case::new("main() {}\n");
    case.write("bad.ft", [0xff, 0xfe]);
    let result = case.run(&["lex", "bad.ft"]);
    assert_eq!(result.code, Some(2), "{result:?}");
    assert!(
        result.err.contains("error[E0002]"),
        "{}",
        result.err
    );

    let case = Case::new(
        "use a;\nuse b;\nmain() { x as int = parse(\"z\"); }\n",
    );
    case.write(
        "a.ft",
        "parse(_s as string) as int { return 1; }\n",
    );
    case.write(
        "b.ft",
        "parse(_s as string) as int { return 2; }\n",
    );
    let result = case.run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8017]"), "{}", result.err);

    let case = Case::new(
        "use a;\nmain() { x as int = a::missing(); }\n",
    );
    case.write(
        "a.ft",
        "parse(_s as string) as int { return 1; }\n",
    );
    let result = case.run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8011]"), "{}", result.err);

    let case = Case::new(
        "use shop::cart;\nuse warehouse::cart;\n\
         main() { cart::load(); }\n",
    );
    fs::create_dir_all(case.0.join("shop")).unwrap();
    fs::create_dir_all(case.0.join("warehouse")).unwrap();
    case.write(
        "shop/cart.ft",
        "checkout() as int { return 1; }\n",
    );
    case.write(
        "warehouse/cart.ft",
        "load() as int { return 2; }\n",
    );
    let result = case.run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8012]"), "{}", result.err);

    let mut sources = Vec::new();
    rs_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut sources,
    );
    for text in &sources {
        assert!(!text.contains("eprintln!(\"error:"), "голый отказ");
        assert!(!text.contains("println!(\"no "), "голый отказ");
    }
}

fn rs_files(dir: &Path, out: &mut Vec<String>) {
    for entry in fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(fs::read_to_string(&path).unwrap());
        }
    }
}

/// Safety rules cannot be downgraded to warnings: each produces an `E` code
/// and cannot be disabled with `--allow`.
#[test]
fn mandatory_rules_are_errors_and_cannot_be_allowed() {
    let rules: &[(&str, &str)] = &[
        ("E2006", "main() { x as ~~int = 1; }\n"),
        (
            "E2001",
            concat!(
                "f() as ~int { return 1; }\n",
                "main() { f()? ~{ } }\n",
            ),
        ),
        ("E4001", "main() { x as int = 1; y as string = x; }\n"),
        ("E4005", "main() { m as Map<float, bool> = Map(); }\n"),
        ("E4006", "main() { x as ~int = 12345; y as int = x; }\n"),
        (
            "E4007",
            concat!(
                "main() { name as string = \"ada\"; ",
                "n as int = name.len().or(0); std::io::print(\"{n}\"); }\n",
            ),
        ),
        (
            "E4008",
            concat!(
                "main() { a as ~int = 1; b as ~int = 2; ",
                "c as ~int = a.then { |x, y| x + y }; }\n",
            ),
        ),
        (
            "E5001",
            "main() {
                 first as mut List<int> = [1];
                 second as mut List<int> = first;
                 std::io::print(\"{first.len()}\");
             }\n",
        ),
        (
            "E5003",
            concat!(
                "main() { s as Span<int> = ",
                "arena(Resource::bytes(64), \"t\") { |a| a.alloc(1) }; }\n",
            ),
        ),
        (
            "E6001",
            concat!(
                "tell(n as int) (io) { s as string = \"{n}\"; }\n",
                "main() { tell(7); }\n",
            ),
        ),
        (
            "E6002",
            "f() (pure) { std::io::print(\"a\"); }\nmain() { f(); }\n",
        ),
        (
            "E6003",
            "cell C {
                 n as mut int = 0;
                 make() as State { State { } }
                 state.count() as ~int { return state::n; }
                 atomic mut state.go(me as Addr<C>) {
                     me.ask().count().or(0)~;
                     state::n = 1;
                 }
             }
             main() { c as Cell<C> = create C(); c.post().go(&c); }\n",
        ),
        (
            "E7001",
            concat!(
                "enum E { a, b }\n",
                "main() { e as E = E::a; ",
                "n as int = match e { E::a => 1, }; ",
                "std::io::print(\"{n}\"); }\n",
            ),
        ),
        (
            "E7002",
            concat!(
                "main() { n as int = match 1 { _ => 1, ",
                "1 => 2, }; std::io::print(\"{n}\"); }\n",
            ),
        ),
        (
            "E9001",
            concat!(
                "const LIMIT as u8 = 250;\n",
                "const NEXT as u8 = LIMIT + 10;\n",
                "main() { }\n",
            ),
        ),
    ];
    for (code, source) in rules {
        let case = Case::new(source);
        let checked = case.run(&["check", "main.ft"]);
        assert_eq!(
            checked.code,
            Some(1),
            "{code}: {checked:?}"
        );
        let text = &checked.err;
        assert!(
            text.contains(&format!("error[{code}]")),
            "{code}: {text}"
        );
        assert!(
            !text.contains(&format!("warning[{code}]")),
            "{code} понижено до предупреждения: {text}"
        );

        let allowed =
            case.run(&["check", "main.ft", "--allow", code]);
        assert_eq!(
            allowed.code,
            Some(2),
            "{code}: {allowed:?}"
        );
        let text = &allowed.err;
        assert!(
            text.contains("error[E0005]"),
            "{code} выключилось: {text}"
        );
        assert!(text.contains("unknown lint rule"), "{code}: {text}");
    }
}

#[test]
fn e4001_snapshot() {
    let result = Case::new(
        "main() { x as int = 1; y as string = x; }\n",
    )
    .run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1));
    assert_eq!(
        &result.err,
        concat!(
            "error[E4001]: declared type `string`, ",
            "but the value has type `i64`\n",
            " --> main.ft:1:38\n",
            "  |\n",
            "1 | main() { x as int = 1; y as string = x; }\n",
            "  |                             ",
            "------   ^ this is `i64`\n",
            "  |                             |\n",
            "  |                             ",
            "expected due to this\n",
            "  |\n",
            "  = note: the language has no implicit conversions\n",
            "  = note: for more information, ",
            "try `fortis --explain E4001`\n",
            "error: could not compile `main.ft` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn e4006_snapshot() {
    let result = Case::new(
        "main() { x as ~int = 12345; y as int = x; }\n",
    )
    .run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1));
    assert_eq!(
        &result.err,
        concat!(
            "error[E4006]: `~i64` may be absent ",
            "where `i64` is required\n",
            " --> main.ft:1:40\n",
            "  |\n",
            "1 | main() { x as ~int = 12345; y as int = x; }\n",
            "  |                                  ",
            "---   ^ this is `~i64`\n",
            "  |                                  |\n",
            "  |                                  ",
            "expected due to this: `int` is `i64`\n",
            "  |\n",
            "  = help: reach the value first: `.or(...)` or ",
            "`.or_return()`\n",
            "  = note: for more information, ",
            "try `fortis --explain E4006`\n",
            "error: could not compile `main.ft` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn e7010_snapshot() {
    let result = Case::new(concat!(
        "half(n as int) as ~int {\n",
        "    if n % 2 == 0 { return n / 2; }\n",
        "    nothing as List<int> = []; return nothing.first();\n",
        "}\n",
        "main() { half(4); }\n",
    ))
    .run(&["check", "main.ft"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert_eq!(result.out.as_str(), "");
    assert_eq!(
        &result.err,
        concat!(
            "error[E7010]: the absence is thrown away\n",
            " --> main.ft:5:10\n",
            "  |\n",
            "5 | main() { half(4); }\n",
            "  |          ^^^^^^^ this value is never used\n",
            "  |\n",
            "  = help: store the result, handle the absence, ",
            "or end it on purpose: `expression~;`\n",
            "  = note: its type is `~i64`: ",
            "the value or the reason why there is none is lost\n",
            "  = note: for more information, ",
            "try `fortis --explain E7010`\n",
            "error: could not compile `main.ft` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn r1004_snapshot() {
    let result = Case::new(
        "main() {
             xs as List<int> = [];
             n as int = xs[0];
             std::io::print(\"{n}\");
         }\n",
    )
    .run(&["run", "main.ft"]);
    assert_eq!(result.code, Some(101), "{result:?}");
    assert_eq!(result.out.as_str(), "");
    assert_eq!(
        &result.err,
        "runtime trap[R1004]: IndexOutOfBounds: index 0, length 0 \
         — main.ft:3\n"
    );
}

#[test]
fn e0001_snapshot() {
    let result = Case::new("main() {}\n").run(&["check", "gone.ft"]);
    assert_eq!(result.code, Some(2));
    let text = &result.err;
    let first = text.lines().next().unwrap();
    assert!(
        first.starts_with("error[E0001]: cannot read gone.ft: "),
        "{text}"
    );
    assert!(first.ends_with("(os error 2)"), "{text}");
    assert!(!text.contains(" --> "), "{text}");
    assert!(
        text.contains(concat!(
            "  = note: for more information, ",
            "try `fortis --explain E0001`"
        )),
        "{text}"
    );
    assert!(
        text.ends_with(concat!(
            "error: could not compile `gone.ft` ",
            "due to 1 previous error\n"
        )),
        "{text}"
    );
}

/// Codes whose example is a command or advice: no short program gives them.
const NO_PROGRAM: &[&str] = &[
    "E0001", "E0002", "E0003", "E0004", "E0005", "E0006", "E2013", "E5021",
    "E8002", "E9005", "E9010", "E9014", "I1001", "I1002", "I1003", "I1004",
];

struct Slot {
    root: PathBuf,
}

impl Slot {
    fn new() -> Slot {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-explain-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir_all(&root).unwrap();
        Slot { root }
    }

    fn writes(&self, files: &[(&str, &str)]) {
        for (name, text) in files {
            let path = self.root.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }
    }

    fn check(&self, args: &[&str]) -> (Option<i32>, String, String) {
        let out = Command::new(env!("CARGO_BIN_EXE_fortis"))
            .current_dir(&self.root)
            .args(args)
            .output()
            .unwrap();
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn has_code(text: &str, code: Code) -> bool {
    let marker = format!("[{code}]");
    text.contains(&marker)
}

/// Files of an example: a `// path.ft` line starts the next one.
fn files(lines: &[&str]) -> Vec<(String, String)> {
    let mut out = vec![("main.ft".to_string(), String::new())];
    for line in lines {
        match line.strip_prefix("// ").filter(|n| n.ends_with(".ft")) {
            Some(name) => out.push((name.to_string(), String::new())),
            None => {
                let text = &mut out.last_mut().unwrap().1;
                text.push_str(line);
                text.push('\n');
            }
        }
    }
    out.retain(|(_, text)| !text.is_empty());
    out
}

/// Every `--explain` example is a whole program that gives its own code.
#[test]
fn every_example_matches_its_rule() {
    let mut bad = Vec::new();
    for rule in rules() {
        if NO_PROGRAM.contains(&rule.code.text()) {
            continue;
        }
        let slot = Slot::new();
        let files = files(&rule.example);
        let files: Vec<(&str, &str)> =
            files.iter().map(|(n, t)| (n.as_str(), t.as_str())).collect();
        slot.writes(&files);
        let (_, _, err) = slot.check(&["check", "main.ft"]);
        if !has_code(&err, rule.code) {
            bad.push(format!("{}: {err}", rule.code));
        }
    }
    assert!(bad.is_empty(), "stale examples:\n{}", bad.join("\n"));
}

#[test]
fn the_command_line_example_gives_its_code() {
    let e0004 = rule(fortis_diagnostics::codes::E0004).unwrap();
    let args: Vec<&str> = e0004.example[0]
        .strip_prefix("fortis ")
        .unwrap()
        .split_whitespace()
        .collect();
    let slot = Slot::new();
    let (code, _, err) = slot.check(&args);
    assert_eq!(code, Some(2), "{err}");
    assert!(has_code(&err, fortis_diagnostics::codes::E0004), "{err}");
}
