#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};

fn graph(source: &str) -> String {
    let output = run_compiler("graph", source);
    assert!(output.status.success(), "{output:?}\n{source}");
    String::from_utf8(output.stdout).unwrap()
}

fn checked(graph: &str, operation: &str, expected: &str) {
    assert!(
        graph
            .lines()
            .any(|line| line.contains(operation)
                && line.contains(expected)),
        "missing {expected} on {operation}:\n{graph}"
    );
}

const GUARDED: &str = r#"
const TWO as int = 2;

divide(x as int, d as int) as int {
    if d != 0 { return x / d; }
    return 0;
}

unproved(x as int, d as int) as int {
    return x / d;
}

accept(d as int) as ~int requires d != 0 { d }

call(d as int) as int {
    if d != 0 { return accept(d).or(-1); }
    return 0;
}

main() {
    xs as List<int> = [2, 4];
    for i in 0..xs.len() { std::io::print("{xs[i]}"); }
    m as mut Map<int, int> = Map();
    m.put(5, 9);
    k as int = unproved(10, TWO);
    if m.has(k) { std::io::print("{m[k]}"); }
    std::io::print("{divide(12, TWO)}");
    std::io::print("{call(TWO)}");
    std::io::print("{12 / TWO}");
}
"#;

#[test]
fn graph_and_execution_share_proven_guards() {
    let dump = graph(GUARDED);
    let divide = dump.split("function unproved").next().unwrap();
    checked(divide, " / ", "[checked: static]");
    checked(&dump, " / ", "[checked: runtime R1002]");
    checked(&dump, "require", "[checked: static]");
    let main = dump.split("function main").nth(1).unwrap();
    assert_eq!(main.matches("[checked: static]").count(), 3, "{main}");
    let llvm = run_compiler("llvm", GUARDED);
    assert!(llvm.status.success(), "{llvm:?}");
    let llvm = String::from_utf8(llvm.stdout).unwrap();
    let routine = |name: &str| {
        let symbol = native::routine_symbol(&llvm, name);
        let head = format!("define internal i64 {symbol}(");
        llvm.split_once(&head)
            .unwrap()
            .1
            .split_once("\n}")
            .unwrap()
            .0
    };
    assert_eq!(
        routine("divide").matches("call void @fortis_trap").count(),
        1
    );
    assert_eq!(
        routine("unproved").matches("call void @fortis_trap").count(),
        2
    );
    // One branch for the caller's if, one for the stack check, and two
    // for handling the returned optional. The proven clause adds none.
    assert_eq!(routine("call").matches("br i1").count(), 4);
    let out = three_ways(GUARDED, 0);
    assert_eq!(out.stdout, b"2\n4\n9\n6\n2\n6\n");
}

fn trap(source: &str, reason: &str) {
    let out = three_ways(source, 101);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains(reason), "{err}");
}

#[test]
fn nonzero_does_not_discharge_signed_overflow() {
    let source = r#"
remainder(x as int, d as int) as int {
    if d != 0 { return x % d; }
    return 1;
}
divide(x as int, d as int) as int {
    if d != 0 { return x / d; }
    return 1;
}
main() {
    std::io::print("{remainder(-9223372036854775808, -1)}");
    std::io::print("{divide(-9223372036854775808, -1)}");
}
"#;
    let dump = graph(source);
    checked(&dump, " % ", "[checked: static]");
    checked(&dump, " / ", "[checked: static]");
    let out = three_ways(source, 101);
    assert_eq!(out.stdout, b"0\n");
    assert!(String::from_utf8(out.stderr).unwrap().contains("R1001"));
}

#[test]
fn requires_keeps_a_possible_trap_during_condition_evaluation() {
    let source = r#"
accept(d as int) as int requires 3 / d > 0 { return d; }
call(d as int) as int { return accept(d); }
main() { std::io::print("{call(0)}"); }
"#;
    let dump = graph(source);
    checked(&dump, " / ", "[checked: runtime R1002]");
    checked(&dump, "require", "[checked: runtime R1020]");
    trap(source, "R1002");
}

#[test]
fn constants_and_paths_discharge_requires_the_same_way() {
    let source = r#"
use std::math;
const TWO as int = 2;
const YES as bool = true;
accept(d as int, ok as bool) as ~int requires d != 0 requires ok { d }
call(d as int, ok as bool) as int {
    if d != 0 && ok { return accept(d, ok).or(-1); }
    return 0;
}
constant() as int { return accept(TWO, YES).or(-1) + math::clamp(5, 0, TWO); }
open(d as int) as int { return accept(d, true).or(-1); }
main() {
    std::io::print("{constant()}");
    std::io::print("{call(TWO, YES)}");
    std::io::print("{open(0)}");
}
"#;
    let dump = graph(source);
    let body = |name: &str| {
        let rest = dump.split_once(&format!("function {name}\n")).unwrap().1;
        rest.split("\nfunction ").next().unwrap().to_owned()
    };
    for name in ["constant", "call"] {
        let body = body(name);
        let removed = if name == "call" { 2 } else { 3 };
        assert_eq!(body.matches("[checked: static]").count(), removed, "{body}");
        assert!(!body.contains("R1020"), "{body}");
    }
    checked(&body("open"), "require", "[checked: runtime R1020]");
    let out = three_ways(source, 101);
    assert_eq!(out.stdout, b"4\n2\n");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("R1020"),
        "{out:?}"
    );
}

/// A clause that is certainly false on a path stays a runtime trap.
#[test]
fn a_false_clause_on_a_path_is_not_a_build_error() {
    let source = r#"
accept(d as int) as int requires d != 0 { return d; }
call(d as int) as int {
    if d == 0 { return accept(d); }
    return 1;
}
main() { std::io::print("{call(0)}"); }
"#;
    checked(&graph(source), "require", "[checked: runtime R1020]");
    let out = three_ways(source, 101);
    assert!(out.stdout.is_empty(), "{out:?}");
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("R1020"), "{text}");
}

#[test]
fn collection_changes_invalidate_membership() {
    for change in [
        "std::io::print(\"{xs.pop().or(0)}\");",
        "view as MutRef<List<int>> = xs.mut_ref(); std::io::print(\"{view.pop().or(0)}\");",
        "view as MutRef<List<int>> = xs.mut_ref(); shorten(view);",
        "p as *mut List<int> = &mut xs; *p = [];",
    ] {
        let declaration = if change.contains("shorten") {
            "shorten(view as MutRef<List<int>>) { std::io::print(\"{view.pop().or(0)}\"); }"
        } else {
            ""
        };
        let source = format!(
            r#"
{declaration}
take(i as int) {{
    xs as mut List<int> = [1];
    if 0 <= i < xs.len() {{
        {change}
        std::io::print("{{xs[i]}}");
    }}
}}
main() {{ take(0); }}
"#
        );
        checked(&graph(&source), "[r", "[checked: runtime R1004]");
        trap(&source, "R1004");
    }
}

#[test]
fn push_proves_nonempty_only_until_rollback() {
    let source = r#"
take(i as int) as ~int {
    xs as mut List<int> = [];
    empty as List<int> = [];
    absent as ~int = empty.first();
    ~{ std::io::print("{xs[i]}"); }
    xs.push~(1);
    std::io::print("{xs[0]}");
    if 0 <= i < xs.len() {
        std::io::print("{xs[i]}");
        return absent;
    }
    return 2;
}
main() { std::io::print("{take(0).or(0)}"); }
"#;
    let dump = graph(source);
    assert_eq!(dump.matches("[checked: static]").count(), 2, "{dump}");
    checked(&dump, "[r", "[checked: runtime R1004]");
    trap(source, "R1004");
}

#[test]
fn an_opaque_module_write_invalidates_membership() {
    let folder = std::env::temp_dir()
        .join(format!("fortis-facts-module-{}", std::process::id()));
    std::fs::create_dir(&folder).unwrap();
    let path = folder.join("main.ft");
    std::fs::write(
        &path,
        r#"
use writer;
take(i as int) {
    xs as mut List<int> = [1];
    if 0 <= i < xs.len() {
        view as MutRef<List<int>> = xs.mut_ref();
        writer::shorten(view);
        std::io::print("{xs[i]}");
    }
}
main() { take(0); }
"#,
    )
    .unwrap();
    std::fs::write(
        folder.join("writer.ft"),
        r#"
public shorten(xs as MutRef<List<int>>) (io) { std::io::print("{xs.pop().or(0)}"); }
"#,
    )
    .unwrap();
    let invoke = |mode, opt| {
        native::cli(mode, &path, b"", opt)
    };
    let dump = invoke("graph", "0");
    let vm = invoke("run", "0");
    let o0 = invoke("native", "0");
    let o3 = invoke("native", "3");
    std::fs::remove_file(folder.join("writer.ft")).unwrap();
    std::fs::remove_file(path).unwrap();
    std::fs::remove_dir(folder).unwrap();

    assert!(dump.status.success(), "{dump:?}");
    checked(
        &String::from_utf8(dump.stdout).unwrap(),
        "[r",
        "[checked: runtime R1004]",
    );
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert!(
        String::from_utf8_lossy(&vm.stderr).contains("R1004"),
        "{vm:?}"
    );
    for output in [o0, o3] {
        assert_eq!(output.status, vm.status, "{output:?}");
        assert_eq!(output.stdout, vm.stdout);
        assert_eq!(output.stderr, vm.stderr);
    }
}

#[test]
fn a_new_map_key_requires_a_new_membership_proof() {
    let source = r#"
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 9);
    k as mut int = 1;
    if m.has(k) {
        k = 2;
        std::io::print("{m[k]}");
    }
}
"#;
    checked(&graph(source), "[r", "[checked: runtime R1005]");
    trap(source, "R1005");
}

#[test]
fn pool_membership_does_not_prove_a_handle_after_removal() {
    let source = r#"
use std::pool;
main() {
    p as mut pool::Pool<int> = pool::Pool();
    h as pool::Handle<int> = p.insert(7).or_stop("insert");
    if p.has(h.duplicate()) {
        p.remove(h.duplicate()).or_stop("remove");
        p.remove(h.duplicate()).or_else { std::io::print("{~}"); false }~;
    }
}
"#;
    let dump = graph(source);
    let main = dump.split_once("function main\n").unwrap().1;
    let main = main.split("\nfunction ").next().unwrap();
    assert!(!main.contains("[checked: static]"), "{main}");
    let out = three_ways(source, 0);
    assert!(
        String::from_utf8(out.stdout)
            .unwrap()
            .contains("R1023 StaleHandle")
    );
}

#[test]
fn branch_facts_reach_loop_match_short_circuit_and_when_bodies() {
    let source = r#"
via_loop(d as int) as int {
    while d != 0 { return 12 / d; }
    return 0;
}
via_match(d as int) as int {
    return match d {
        0 => 0,
        _ => 12 / d,
    };
}
via_and(d as int, yes as bool) as int {
    if d != 0 && yes { return 12 / d; }
    return 0;
}
via_when(d as int) as int {
    maybe as ~int = d;
    return maybe.when { |n| n != 0 }.then { |n| 12 / n }.or(0);
}
main() {
    std::io::print("{via_loop(2)}");
    std::io::print("{via_match(2)}");
    std::io::print("{via_and(2, true)}");
    std::io::print("{via_when(2)}");
    std::io::print("{via_when(0)}");
}
"#;
    let dump = graph(source);
    assert_eq!(dump.matches("[checked: static]").count(), 4, "{dump}");
    let out = three_ways(source, 0);
    assert_eq!(out.stdout, b"6\n6\n6\n6\n0\n");
}

/// `run`, `build -O0`, and `build -O3` agree and the argument is freed once:
/// a second free ends in `I1003`, a missed one fails `three_ways`.
fn owned_argument(source: &str, expected: &str) {
    let out = three_ways(source, 0);
    let text = String::from_utf8(out.stdout).unwrap();
    // A reason names the source file, so a line is compared by its head.
    assert_eq!(text.lines().count(), expected.lines().count(), "{text}");
    for (line, head) in text.lines().zip(expected.lines()) {
        assert!(line.starts_with(head), "{text}");
    }

    let path = std::env::temp_dir().join(format!(
        "fortis-owned-{}-{:?}.ft",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, source).unwrap();
    let invoke = |mode, opt| {
        native::cli(mode, &path, b"", opt)
    };
    let vm = invoke("run", "0");
    let compiled = [invoke("native", "0"), invoke("native", "3")];
    std::fs::remove_file(&path).unwrap();
    assert!(vm.status.success(), "{vm:?}");
    for native in compiled {
        assert_eq!(native, vm);
    }
}

#[test]
fn an_owned_argument_of_a_proven_clause_is_freed_once() {
    let source = r#"
check(xs as List<int>, i as int) as int requires i < 5 {
    return 1;
}
main() {
    xs as List<int> = [1];
    r as int = check(xs, 1);
    std::io::print("{r}");
}
"#;
    checked(&graph(source), "require", "[checked: static]");
    owned_argument(source, "1\n");
}

const OWNED: &str = r#"
check(xs as List<int>, i as int) as int requires i < 5 {
    return xs.len();
}
call(n as int) {
    xs as List<int> = [1, 2];
    std::io::print("{check(xs, n)}");
}
"#;

#[test]
fn an_owned_argument_of_a_clause_true_at_run_time_is_freed_once() {
    let source = format!("{OWNED}main() {{ call(1); }}\n");
    checked(&graph(&source), "require", "[checked: runtime R1020]");
    owned_argument(&source, "2\n");
}

#[test]
fn an_owned_argument_of_an_unmet_clause_is_freed_once() {
    let source = format!("{OWNED}main() {{ call(9); }}\n");
    checked(&graph(&source), "require", "[checked: runtime R1020]");
    let out = three_ways(&source, 101);
    assert!(out.stdout.is_empty(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("R1020"),
        "{out:?}"
    );
}

/// The first example of the book page on `requires`.
#[test]
fn the_book_example_of_requires_runs_natively() {
    let source = r#"check(xs as List<int>, i as int) as int requires i < xs.len() {
    return xs[i];
}

main() {
    xs as List<int> = [10, 20];
    one as int = 1;
    five as int = 5;
    std::io::print("{check(xs.copy(), one)}");
    std::io::print("{check(xs, five)}");
}
"#;
    let out = three_ways(source, 101);
    assert_eq!(out.stdout, b"20\n");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("R1020"),
        "{out:?}"
    );
}

/// Runs a program through the MIR-VM and native code at `-O0` and `-O3`.
fn every_backend(source: &str, code: i32) -> (Vec<u8>, Vec<u8>) {
    let path = std::env::temp_dir().join(format!(
        "fortis-backends-{}-{:?}.ft",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::write(&path, source).unwrap();
    let vm = native::cli("run", &path, b"", "0");
    let o0 = native::cli("native", &path, b"", "0");
    let o3 = native::cli("native", &path, b"", "3");
    std::fs::remove_file(&path).unwrap();
    assert_eq!(vm.status.code(), Some(code), "{vm:?}\n{source}");
    for (level, got) in [("0", &o0), ("3", &o3)] {
        assert_eq!(got.status.code(), Some(code), "-O{level}: {got:?}\n{source}");
        assert_eq!(got.stdout, vm.stdout, "-O{level}: {got:?}\n{source}");
        assert_eq!(got.stderr, vm.stderr, "-O{level}: {got:?}\n{source}");
    }
    (vm.stdout, vm.stderr)
}

#[test]
fn requires_has_three_outcomes() {
    let proven = r#"
half(n as int) as int requires n % 2 == 0 { return n / 2; }
main() { std::io::print("{half(8)}"); }
"#;
    checked(&graph(proven), "require", "[checked: static]");
    let (stdout, _) = every_backend(proven, 0);
    assert_eq!(stdout, b"4\n");

    let disproved = r#"
half(n as int) as int (pure) requires n % 2 == 0 { return n / 2; }
main() { std::io::print("{half(3)}"); }
"#;
    let out = run_compiler("check", disproved);
    assert!(!out.status.success(), "{out:?}");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(said.contains("E6018"), "{said}");

    let runtime = r#"
half(n as int) as int requires n % 2 == 0 { return n / 2; }
main() { n as int = 3; std::io::print("{half(n)}"); }
"#;
    checked(&graph(runtime), "require", "[checked: runtime R1020]");
    let (stdout, stderr) = every_backend(runtime, 101);
    assert!(stdout.is_empty(), "{stdout:?}");
    let stderr = String::from_utf8(stderr).unwrap();
    assert!(stderr.contains("R1020"), "{stderr}");
    assert!(
        !stderr
            .chars()
            .any(|c| ('\u{0400}'..='\u{04FF}').contains(&c)),
        "{stderr}"
    );
}

#[test]
fn requires_facts_reach_the_caller_unless_the_call_mutates() {
    let source = r#"
at_pos(xs as Ref<List<int>>, i as int) as int requires 0 <= i < xs.len() {
    return xs[i];
}
divide(d as int) as int requires d != 0 {
    return 10 / d;
}
main() {
    xs as List<int> = [7];
    view as Ref<List<int>> = xs.ref();
    std::io::print("{at_pos(view, 0)} {divide(2)}");
}
"#;
    let dump = graph(source);
    let body = |name: &str| {
        dump.split_once(&format!("function {name}\n"))
            .unwrap()
            .1
            .split("\nfunction ")
            .next()
            .unwrap()
            .to_owned()
    };
    let at_pos = body("at_pos");
    assert!(at_pos
        .lines()
        .any(|l| l.contains("[r") && l.contains("[checked: static]")), "{at_pos}");
    let divide = body("divide");
    assert!(divide
        .lines()
        .any(|l| l.contains(" / ") && l.contains("[checked: static]")), "{divide}");
    let (stdout, _) = every_backend(source, 0);
    assert_eq!(stdout, b"7 5\n");

    let after_call = r#"
g(k as int) as int requires k > 0 {
    return k;
}
f(k as int) as int {
    n as int = g(k);
    return 10 / k + n;
}
main() {
    std::io::print("{f(2)}");
}
"#;
    let dump = graph(after_call);
    let f = dump
        .split_once("function f\n")
        .unwrap()
        .1
        .split("\nfunction ")
        .next()
        .unwrap();
    checked(f, "require", "[checked: runtime R1020]");
    checked(f, " / ", "[checked: static]");
    let (stdout, _) = every_backend(after_call, 0);
    assert_eq!(stdout, b"7\n");

    let mutating = r#"
pop1(xs as MutRef<List<int>>) requires xs.len() > 0 {
    xs.pop()~;
}
take(xs as MutRef<List<int>>) as int {
    if xs.len() > 0 {
        pop1(xs);
    }
    return xs[0];
}
main() {
    xs as mut List<int> = [1];
    view as MutRef<List<int>> = xs.mut_ref();
    std::io::print("{take(view)}");
}
"#;
    let dump = graph(mutating);
    let take = dump
        .split_once("function take\n")
        .unwrap()
        .1
        .split("\nfunction ")
        .next()
        .unwrap();
    assert!(take
        .lines()
        .any(|l| l.contains("require") && l.contains("[checked: static]")), "{take}");
    assert!(take
        .lines()
        .any(|l| l.contains("[r") && l.contains("[checked: runtime R1004]")), "{take}");
    let (_, stderr) = every_backend(mutating, 101);
    assert!(String::from_utf8_lossy(&stderr).contains("R1004"));
}

#[test]
fn requires_allows_pure_and_demands_panic_effect() {
    let pure = r#"
half(n as int) as int (pure) requires n > 0 { return n; }
main() { std::io::print("{half(1)}"); }
"#;
    let out = run_compiler("check", pure);
    assert!(out.status.success(), "{out:?}");
    for effect in ["()", "(alloc)", "(io)"] {
        let source = format!(
            "half(n as int) as int {effect} requires n > 0 {{ return n; }}\n\
             caller() {effect} {{ half(1)~; }}\n\
             main() {{ caller(); }}\n"
        );
        let out = run_compiler("check", &source);
        assert!(!out.status.success(), "{effect}: {out:?}");
        let text = String::from_utf8_lossy(&out.stderr);
        let errors = text
            .lines()
            .filter(|l| l.starts_with("error[E6001]"))
            .count();
        assert_eq!(errors, 2, "{effect}: {text}");
    }
}

#[test]
fn void_function_with_requires_runs_on_every_backend() {
    let source = r#"
log(n as int) requires n > 0 {
    std::io::print("{n}");
}
main() {
    log(3);
}
"#;
    let (stdout, _) = every_backend(source, 0);
    assert_eq!(stdout, b"3\n");
}

#[test]
fn unproved_requires_in_atomic_warns_only_on_direct_calls() {
    let source = r#"
half(n as int) as int requires n > 0 { return n; }
q(n as int) as int requires half(n) > 1 { return n; }
helper(n as int) as int { return half(n); }
cell C {
    atomic state.proved(x as int) as int {
        if x > 0 {
            return half(x);
        }
        return 0;
    }
    atomic state.unproved(x as int) as int { return half(x); }
    atomic state.via_helper(x as int) as int { return helper(x); }
    atomic state.via_header(n as int) as int { return q(n); }
}
main() {
}
"#;
    let out = run_compiler("check", source);
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8_lossy(&out.stderr);
    let warnings = text
        .lines()
        .filter(|l| l.starts_with("warning[W3005]"))
        .count();
    assert_eq!(warnings, 2, "{text}");
    assert!(!text.contains("half(n) > 1"), "{text}");
}

#[test]
fn clamp_nan_value_and_bound_agree_on_every_backend() {
    let value_nan = r#"
use std::math;
main() {
    v as f64 = math::div_f64(0.0, 0.0);
    n as f64 = math::clamp_f64(v, 0.0, 1.0);
    std::io::print("{math::is_nan_f64(n)}");
}
"#;
    let (stdout, _) = every_backend(value_nan, 0);
    assert_eq!(stdout, b"true\n");
    let bound_nan = r#"
use std::math;
main() {
    v as f64 = math::div_f64(0.0, 0.0);
    n as f64 = math::clamp_f64(0.5, v, 1.0);
    std::io::print("{n}");
}
"#;
    let (stdout, stderr) = every_backend(bound_nan, 101);
    assert!(stdout.is_empty(), "{stdout:?}");
    assert!(String::from_utf8_lossy(&stderr).contains("R1020"));
}


#[test]
fn has_proves_map_reads_without_runtime_checks() {
    let source = r#"
read_if(ages as Ref<Map<int, int>>, k as int) as int (pure) {
    if ages.has(k) { return ages[k]; }
    return 0;
}
read_req(ages as Ref<Map<int, int>>, k as int) as int (pure)
    requires ages.has(k) { return ages[k]; }
read_tree(ages as Ref<TreeMap<int, int>>, k as int) as int (pure)
    requires ages.has(k) { return ages[k]; }
main() { }
"#;
    let dump = graph(source);
    assert!(dump.contains("[checked: static]"), "{dump}");
    assert!(!dump.contains("R1005"), "{dump}");
}
