//! `FORTIS_TRACE=1` call traces agree between the VM and native code.

#[path = "support/native.rs"]
mod native;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-trace-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir_all(&root).unwrap();
        Self(root)
    }

    fn write(&self, rel: &str, text: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Frame {
    name: String,
    place: String,
}

fn frames(stderr: &[u8]) -> Vec<Frame> {
    let text = String::from_utf8_lossy(stderr);
    text.lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("  called from: ")?;
            let (name, place) = rest.rsplit_once(" — ")?;
            Some(Frame {
                name: name.to_string(),
                place: place.to_string(),
            })
        })
        .collect()
}

fn run_vm(source: &Path, trace: bool) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_fortis"));
    command.arg("run").arg(source).env_remove("FORTIS_TRACE");
    if trace {
        command.env("FORTIS_TRACE", "1");
    }
    command.output().unwrap()
}

fn build(source: &Path, level: &str) -> PathBuf {
    native::runtime();
    let built = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg("build")
        .arg(source)
        .env("FORTIS_OPT", level)
        .env_remove("FORTIS_TRACE")
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    source.with_extension("exe")
}

fn run_exe(exe: &Path, trace: bool) -> Output {
    let mut command = Command::new(exe);
    command.env_remove("FORTIS_TRACE");
    if trace {
        command.env("FORTIS_TRACE", "1");
    }
    command.output().unwrap()
}

fn check(source: &Path, expected: &[&str], trap: &str) {
    let vm_plain = run_vm(source, false);
    assert_eq!(vm_plain.status.code(), Some(101), "{vm_plain:?}");
    assert!(!String::from_utf8_lossy(&vm_plain.stderr).contains("called from:"));
    assert!(String::from_utf8_lossy(&vm_plain.stderr).contains(trap));

    let mut traces = Vec::new();
    for level in ["0", "2", "3"] {
        let exe = build(source, level);
        let plain = run_exe(&exe, false);
        assert_eq!(plain.status.code(), Some(101), "-O{level}: {plain:?}");
        assert_eq!(vm_plain.stderr, plain.stderr, "-O{level} plain stderr");
        let traced = run_exe(&exe, true);
        assert_eq!(traced.status.code(), Some(101), "-O{level}: {traced:?}");
        traces.push((level, frames(&traced.stderr)));
    }

    let vm = run_vm(source, true);
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    let vm_frames = frames(&vm.stderr);
    for (level, native_frames) in &traces {
        assert_eq!(&vm_frames, native_frames, "-O{level} trace");
    }
    let names: Vec<&str> = vm_frames.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, expected, "{vm_frames:?}");
}

#[test]
fn a_division_by_zero_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "low(x as int) as int {\n    return 10 / x;\n}\nmid(x as int) as int {\n    return low(x);\n}\nmain() {\n    std::io::print(\"{mid(0)}\");\n}\n",
    );
    check(&source, &["mid", "main"], "R1002");
}

#[test]
fn an_index_out_of_bounds_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "low(x as int) as int {\n    xs as List<int> = [1, 2];\n    return xs[x];\n}\nmid(x as int) as int {\n    return low(x);\n}\nmain() {\n    std::io::print(\"{mid(5)}\");\n}\n",
    );
    check(&source, &["mid", "main"], "R1004");
}

#[test]
fn a_missing_map_key_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "low(x as int) as int {\n    m as Map<int, int> = Map();\n    return m[x];\n}\nmid(x as int) as int {\n    return low(x);\n}\nmain() {\n    std::io::print(\"{mid(0)}\");\n}\n",
    );
    check(&source, &["mid", "main"], "R1005");
}

#[test]
fn a_multimodule_trace_names_the_module_function() {
    let case = Case::new();
    case.write(
        "depot/stock.ft",
        "public go(x as int) as int (panic) {\n    return deep(x);\n}\nprivate deep(x as int) as int {\n    return 10 / x;\n}\n",
    );
    let source = case.write(
        "main.ft",
        "use depot::stock;\nmain() {\n    std::io::print(\"{stock::go(0)}\");\n}\n",
    );
    check(&source, &["depot::stock::go", "main"], "R1002");
}

#[test]
fn an_ask_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "cell Counter {\n    state.current(x as int) as int {\n        return 10 / x;\n    }\n}\nmain() {\n    c as Cell<Counter> = create Counter();\n    result as ~int = c.ask().current(0);\n    std::io::print(\"{result.or(0)}\");\n}\n",
    );
    check(&source, &["main"], "R1002");
}

#[test]
fn an_atomic_ask_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "cell Counter {\n    atomic state.current(x as int) as int {\n        return 10 / x;\n    }\n}\nmain() {\n    c as Cell<Counter> = create Counter();\n    result as ~int = c.ask().current(0);\n    std::io::print(\"{result.or(0)}\");\n}\n",
    );
    check(&source, &["main"], "R1002");
}

#[test]
fn a_nested_ask_handler_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "boom(x as int) as int {\n    return 10 / x;\n}\ncell Counter {\n    state.current(x as int) as int {\n        return boom(x);\n    }\n}\nmain() {\n    c as Cell<Counter> = create Counter();\n    r as ~int = c.ask().current(0);\n    std::io::print(\"{r.or(0)}\");\n}\n",
    );
    check(&source, &["Counter.current", "main"], "R1002");
}

#[test]
fn a_single_line_ask_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "cell C { state.f(x as int) as int { return 10 / x; } } main() { c as Cell<C> = create C(); r as ~int = c.ask().f(0); std::io::print(\"{r.or(0)}\"); }\n",
    );
    check(&source, &["main"], "R1002");
}

#[test]
fn a_single_line_atomic_ask_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "cell C { atomic state.f(x as int) as int { return 10 / x; } } main() { c as Cell<C> = create C(); r as ~int = c.ask().f(0); std::io::print(\"{r.or(0)}\"); }\n",
    );
    check(&source, &["main"], "R1002");
}

#[test]
fn a_lang_extension_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.lang",
        "low(x as int) as int {\n    return 10 / x;\n}\nmid(x as int) as int {\n    return low(x);\n}\nmain() {\n    std::io::print(\"{mid(0)}\");\n}\n",
    );
    check(&source, &["mid", "main"], "R1002");
}

#[test]
fn a_recursive_trace_keeps_every_level() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "down(n as int, x as int) as int {\n    if n == 0 {\n        return 10 / x;\n    }\n    r as int = down(n - 1, x);\n    return r;\n}\nmain() {\n    std::io::print(\"{down(3, 0)}\");\n}\n",
    );
    check(&source, &["down", "down", "down", "main"], "R1002");
}

#[test]
fn a_requires_trap_trace_matches_the_vm_at_both_levels() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "half(n as int) as int requires n % 2 == 0 {\n    return n / 2;\n}\nmid(n as int) as int {\n    return half(n);\n}\nmain() {\n    std::io::print(\"{mid(7)}\");\n}\n",
    );
    check(&source, &["main"], "R1020");
}

#[test]
fn a_default_field_value_keeps_the_trace() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "struct Box {\n    n as int = 7;\n}\npick(xs as List<int>, i as int) as int {\n    return xs[i];\n}\nmain() {\n    b as Box = Box { };\n    std::io::print(\"{pick([1, 2], b::n)}\");\n}\n",
    );
    check(&source, &["main"], "R1004");
}

#[test]
fn a_trace_names_only_the_call_that_executed() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "low(x as int) as int {\n    return 10 / x;\n}\nmain() {\n    xs as List<int> = [1, 2, 0];\n    std::io::print(\"{low(xs[2])}\");\n    std::io::print(\"{low(xs[0])}\");\n}\n",
    );
    check(&source, &["main"], "R1002");
}

#[test]
fn a_depth_trap_trace_matches_the_vm() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "down(n as int) as int {\n    if n < 0 {\n        return 0;\n    }\n    return down(n + 1);\n}\nmain() {\n    std::io::print(\"{down(0)}\");\n}\n",
    );
    let mut expected = vec!["down"; 118];
    expected.push("main");
    check(&source, &expected, "R1003");
}

#[test]
fn a_multiline_assertion_trap_stays_on_one_line() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "main() {\n    a as int = 1;\n    assert a\n        == 2;\n}\n",
    );
    let vm = run_vm(&source, false);
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    let vm_stderr = vm.stderr;
    let said = String::from_utf8_lossy(&vm_stderr).replace("\r\n", "\n");
    assert_eq!(said.lines().count(), 1, "{said}");
    assert!(said.contains("R1016"), "{said}");
    for level in ["0", "2", "3"] {
        let exe = build(&source, level);
        let plain = run_exe(&exe, false);
        assert_eq!(plain.status.code(), Some(101), "-O{level}: {plain:?}");
        let stderr = String::from_utf8_lossy(&plain.stderr).replace("\r\n", "\n");
        assert_eq!(stderr, said, "-O{level}");
    }
}

#[test]
fn decimal_comparison_in_map_equality_answers_everywhere() {
    let case = Case::new();
    let source = case.write(
        "main.ft",
        "eq_map(a as TreeMap<int, decimal>, b as TreeMap<int, decimal>) as bool {\n    return a == b;\n}\nmid(a as TreeMap<int, decimal>, b as TreeMap<int, decimal>) as bool {\n    return eq_map(a, b);\n}\nmain() {\n    a as mut TreeMap<int, decimal> = TreeMap();\n    a.put(1, 170141183460469231731687303715884105727d);\n    a.put(2, 1d);\n    b as mut TreeMap<int, decimal> = TreeMap();\n    b.put(1, 1.5d);\n    b.put(3, 1d);\n    std::io::print(\"{mid(a, b)}\");\n}\n",
    );
    let vm = run_vm(&source, false);
    assert_eq!(vm.status.code(), Some(0), "{vm:?}");
    assert_eq!(String::from_utf8_lossy(&vm.stdout), "false\n");
    for level in ["0", "3"] {
        let exe = build(&source, level);
        let plain = run_exe(&exe, false);
        assert_eq!(plain.status.code(), Some(0), "-O{level}: {plain:?}");
        assert_eq!(plain.stdout, vm.stdout, "-O{level} stdout");
    }
}
