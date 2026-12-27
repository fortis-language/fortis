#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

//! Postconditions: proof on every exit, import at direct calls, and erasure.

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};

fn output(command: &str, source: &str) -> String {
    let output = run_compiler(command, source);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{errors}\n{source}");
    String::from_utf8(output.stdout).unwrap()
}

fn accepted(source: &str) {
    output("check", source);
}

/// Error codes of a refused program, in the order they are reported.
fn refused(source: &str, expected: &[&str]) -> String {
    let output = run_compiler("check", source);
    let errors = String::from_utf8(output.stderr).unwrap();
    let found: Vec<_> = errors
        .lines()
        .filter_map(|l| l.strip_prefix("error[")?.split(']').next())
        .collect();
    assert_eq!(found, expected, "{errors}\n{source}");
    errors
}

/// Annotations of the guards in one function of the checked graph.
fn guards(source: &str, function: &str) -> Vec<String> {
    let dump = output("graph", source);
    let head = format!("function {function}\n");
    let body = dump.split(&head).nth(1).unwrap();
    body.split("\nfunction ")
        .next()
        .unwrap()
        .lines()
        .filter_map(|l| Some(l.split_once("[checked: ")?.1))
        .map(|l| l.trim_end_matches(']').to_string())
        .collect()
}

fn assert_guards(source: &str, function: &str, expected: &[&str]) {
    assert_eq!(guards(source, function), expected, "{source}");
}

/// Declarations shared by most programs.
const TYPES: &str = r#"
const LOW as int = 1;
struct P {
    n as mut int;
    xs as mut List<int>;
}
enum C {
    Red,
    Later(days as int),
}
"#;

const VALUES: &str = r#"
nonempty(xs as Ref<List<int>>) out as List<int> (ensures) {
    ensures out.len() > 0;
    ensures 0 within out;
    r as mut List<int> = xs.copy();
    if r.len() == 0 {
        r.push(1);
    }
    return r;
}
divisor(d as int) out as int (pure, ensures) {
    ensures out != 0 && out >= LOW;
    ensures !(out < 1);
    ensures 0 < LOW <= out;
    if d > 0 {
        return d;
    }
    1
}
clamp_index(xs as Ref<List<int>>, i as int) out as ~int (ensures) {
    ensures match out {
        k as int => k within xs,
        ~ => xs.len() == 0,
    };
    if i within xs {
        return i;
    }
    zero as int = 0;
    return zero.when { |_v| xs.len() > 0 };
}
pick(k as int) out as C (ensures) {
    ensures match out {
        C::Red => k <= 0,
        C::Later(days) => days == k && days > 0,
    };
    if k <= 0 {
        return C::Red;
    }
    return C::Later { days = k };
}
build(k as int) out as P (ensures) {
    ensures out.n == k;
    ensures out.xs.len() == 1;
    return P { n = k, xs = [k] };
}
flag(k as int) out as bool (ensures) {
    ensures out;
    return k == k;
}
"#;

#[test]
fn values_optionals_variants_and_fields_are_proved_and_imported() {
    let source = format!(
        "{TYPES}{VALUES}{}",
        r#"
main() {
    empty as List<int> = [];
    e as Ref<List<int>> = empty.ref();
    a as List<int> = nonempty(e);
    print(a[0]);
    print(10 / divisor(5));
    s as Ref<List<int>> = a.ref();
    match clamp_index(s, 9) {
        k as int => { print(a[k]); },
        ~ => { print("empty"); },
    };
    p as P = build(3);
    print(p.xs[0]);
    print(6 / divisor(p.n));
    if flag(1) { print("flag"); }
}
later(k as int) as int {
    return match pick(k) {
        C::Later(days) => 12 / days,
        C::Red => 0,
    };
}
test uses { assert later(4) == 3; }
"#
    );
    assert_guards(&source, "main", &["static"; 5]);
    assert_guards(&source, "later", &["static"]);
    three_ways(&source, 0);
}

const ROLLBACKS: &str = r#"
undo(p as MutRef<P>, k as ~int) out as ~int (ensures) {
    ensures match out {
        _v as int => p.n == 7,
        ~ => p.n == 1,
    };
    ~{ p.n = 1; }
    p.n = 7;
    v as int = k.or_return();
    v
}
reserve(xs as MutRef<List<int>>, k as ~int) out as ~int (ensures) {
    ensures match out {
        _v as int => 0 within xs,
        ~ => true,
    };
    xs.push~(5);
    v as int = k.or_return();
    return v;
}
slot(m as MutRef<Map<int, int>>, at as int, k as ~int) out as ~int (ensures) {
    ensures match out {
        _v as int => at within m,
        ~ => true,
    };
    m.put~(at, 5);
    v as int = k.or_return();
    return v;
}
"#;

#[test]
fn exits_are_checked_after_the_armed_rollbacks() {
    let source = format!(
        "{TYPES}{ROLLBACKS}{}",
        r#"
main() {
    p as mut P = P { n = 0, xs = [] };
    no as ~int = p.xs.first();
    q as MutRef<P> = p.mut_ref();
    undone as ~int = undo(q, no);
    match undone {
        _v as int => { print("done"); },
        ~ => { print(8 / p.n); },
    };
    some as ~int = 2;
    again as MutRef<P> = p.mut_ref();
    done as ~int = undo(again, some);
    match done {
        _v as int => { print(14 / p.n); },
        ~ => { print("undone"); },
    };
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    taken as ~int = reserve(view, some);
    match taken {
        _v as int => { print(xs[0]); },
        ~ => { print("undone"); },
    };
    m as mut Map<int, int> = Map();
    into as MutRef<Map<int, int>> = m.mut_ref();
    put as ~int = slot(into, 4, some);
    match put {
        _v as int => { print(m[4]); },
        ~ => { print("undone"); },
    };
}
"#
    );
    assert_guards(&source, "main", &["static"; 4]);
    let run = three_ways(&source, 0);
    assert_eq!(run.stdout, b"8\n2\n5\n5\n");
}

/// A fact that holds before the rollback proves nothing about the state after it.
#[test]
fn a_fact_true_only_before_a_rollback_is_refused() {
    let undo = |clause: &str| {
        format!(
            "{TYPES}undo(p as MutRef<P>, k as ~int) out as ~int (ensures) {{
    ensures {clause};
    ~{{ p.n = 1; }}
    p.n = 7;
    v as int = k.or_return();
    v
}}
main() {{ }}"
        )
    };
    let said = refused(&undo("p.n == 7"), &["E6021"]);
    assert!(said.contains("k.or_return()"), "{said}");
    refused(&undo("match out { _v as int => true, ~ => p.n == 7 }"), &["E6021"]);
    accepted(&undo("match out { _v as int => p.n == 7, ~ => p.n == 1 }"));
    accepted(&undo("p.n > 0"));

    let push = |clause: &str| {
        format!(
            "reserve(xs as MutRef<List<int>>, k as ~int) out as ~int (ensures) {{
    ensures {clause};
    n as int = xs.len();
    xs.push~(5);
    v as int = k.or_return();
    return v;
}}
main() {{ }}"
        )
    };
    refused(&push("xs.len() > 0"), &["E6021"]);
    refused(&push("0 within xs"), &["E6021"]);
    accepted(&push("match out { _v as int => xs.len() > 0, ~ => true }"));

    let put = |clause: &str| {
        format!(
            "slot(m as MutRef<Map<int, int>>, k as ~int) out as ~int (ensures) {{
    ensures {clause};
    m.put~(4, 5);
    v as int = k.or_return();
    return v;
}}
main() {{ }}"
        )
    };
    refused(&put("4 within m"), &["E6021"]);
    accepted(&put("match out { _v as int => 4 within m, ~ => true }"));

    // The restored state is known when it was known before the change.
    accepted(
        "fill(xs as MutRef<List<int>>, k as ~int) out as ~int (ensures) {
    ensures xs.len() == 1;
    if xs.len() != 1 {
        fresh as List<int> = [1];
        xs = fresh;
        return 1;
    }
    xs.push~(5);
    xs.pop()~;
    k.or_return()
}
main() { }"
            .replace("    xs.push~(5);\n    xs.pop()~;\n", "")
            .as_str(),
    );
    accepted(
        "keep(xs as MutRef<List<int>>, k as ~int) out as ~int (ensures) {
    ensures match out { _v as int => true, ~ => xs.len() == 2 };
    if xs.len() != 2 {
        return 0;
    }
    xs.push~(5);
    v as int = k.or_return();
    return v;
}
main() { }",
    );
}

/// Loops, aliases, callbacks and several rollbacks: each refused program
/// differs from an accepted one only in what the body does.
#[test]
fn a_clause_survives_only_what_the_body_allows() {
    let program = |function: &str| format!("{TYPES}{function}\nmain() {{ }}");
    for function in [
        "f(n as int) out as List<int> (ensures) {
    ensures out.len() > 0;
    r as mut List<int> = [1];
    for i in 0..n { r.push(i); }
    return r;
}",
        "f(n as int) out as int (ensures) {
    ensures out >= 10;
    i as mut int = n;
    while i < 10 { i = i + 1; }
    return i;
}",
        "f(k as int) out as C (ensures) {
    ensures match out { C::Red => k == 0, _ => k != 0 };
    if k == 0 { return C::Red; }
    return C::Later { days = k };
}",
        "f(p as MutRef<P>) (ensures) {
    ensures p.n == 3;
    ensures p.xs.len() == 2;
    q as P = P { n = 3, xs = [1, 2] };
    p = q;
}",
        "f(p as MutRef<P>, q as MutRef<P>) (ensures) {
    ensures q.n == 4;
    p.n = 3;
    q.n = 4;
}",
        "f(p as MutRef<P>, k as ~int) out as ~int (ensures) {
    ensures match out { _v as int => p.n == 9, ~ => p.n == 1 };
    ~{ p.n = 1; }
    ~{ p.n = 2; }
    p.n = 9;
    v as int = k.or_return();
    return v;
}",
        "f(i as int) out as ~int (requires(i > 3 && i < 9), ensures) {
    ensures match out { v as int => 3 < v < 9, ~ => false };
    return i;
}",
        "f(n as i128) out as i128 (ensures) {
    ensures out < 170141183460469231731687303715884105727;
    if n > 3 { return 3; }
    return n;
}",
    ] {
        accepted(&program(function));
    }
    for function in [
        "f(n as int) out as List<int> (ensures) {
    ensures out.len() > 0;
    r as mut List<int> = [1];
    for i in 0..n { r.pop()~; }
    return r;
}",
        "f(n as int) out as int (ensures) {
    ensures out == 10;
    i as mut int = n;
    while i < 10 { i = i + 1; }
    return i;
}",
        "f(k as int) out as C (ensures) {
    ensures match out { C::Red => k != 0, _ => k != 0 };
    if k == 0 { return C::Red; }
    return C::Later { days = k };
}",
        "f(xs as MutRef<List<int>>, g as (MutRef<List<int>>) as int) out as int (ensures) {
    ensures xs.len() > 0;
    xs.push(1);
    return g(xs);
}",
        "f(p as MutRef<P>, q as MutRef<P>) (ensures) {
    ensures p.n == 3;
    p.n = 3;
    q.n = 4;
}",
        "f(p as MutRef<P>, q as *mut P) (ensures) {
    ensures p.n == 3;
    p.n = 3;
    (*q).n = 4;
}",
        "f(p as MutRef<P>, k as ~int) out as ~int (ensures) {
    ensures match out { _v as int => true, ~ => p.n == 2 };
    ~{ p.n = 1; }
    ~{ p.n = 2; }
    p.n = 9;
    v as int = k.or_return();
    return v;
}",
        "f(xs as MutRef<List<int>>, k as ~int) out as ~int (ensures) {
    ensures xs.len() > 0;
    for i in 0..3 {
        xs.push~(i);
        k.or_return()~;
    }
    return 1;
}",
    ] {
        refused(&program(function), &["E6021"]);
    }
}

const LAYERS: &str = r#"
layered(k as int, inner as ~int) out as ~(~int) (ensures) {
    ensures match out {
        _v as int => k > 1,
        _w as ~int => k == 1,
        ~ => k < 1,
    };
    if k > 1 {
        some as ~int = k;
        return some;
    }
    if k == 1 {
        no as ~int = k.when { |_v| false };
        return no;
    }
    xs as List<~int> = [];
    return xs.first();
}
"#;

#[test]
fn layers_of_emptiness_are_told_apart() {
    let source = format!(
        "{LAYERS}{}",
        "main() { no as ~int = 1; print(layered(1, no).or(no).or(4)); }"
    );
    accepted(&source);
    // An exit with an empty inner layer goes to `v as ~T`, whose clause is
    // false, however true the clause of `~` is.
    let inner = |clause: &str| {
        format!(
            "inner(k as int) out as ~(~int) (ensures) {{
    ensures match out {{ _v as int => true, {clause} }};
    no as ~int = k.when {{ |_v| false }};
    return no;
}}
main() {{ }}"
        )
    };
    refused(&inner("_w as ~int => k != k, ~ => true"), &["E6021"]);
    accepted(&inner("_w as ~int => true, ~ => k != k"));
}

#[test]
fn void_functions_are_checked_where_the_body_ends() {
    let source = r#"
ensure(xs as MutRef<List<int>>) (ensures) {
    ensures xs.len() >= 1;
    if xs.len() > 0 {
        return;
    }
    xs.push(4);
}
main() {
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    ensure(view);
    print(xs[0]);
}
"#;
    assert_guards(source, "main", &["static"]);
    three_ways(source, 0);
    let broken = source.replace("    xs.push(4);\n", "");
    let said = refused(&broken, &["E6021"]);
    assert!(said.contains("7 | }"), "{said}");
}

#[test]
fn a_missing_branch_names_the_clause_and_the_exit() {
    let said = refused(
        "f(d as int) out as int (ensures) {
    ensures out > 0;
    ensures out != 7;
    if d > 7 {
        return d;
    }
    return d;
}
main() { }",
        &["E6021", "E6021"],
    );
    assert_eq!(said.matches("ensures out > 0;").count(), 1, "{said}");
    assert!(said.contains("7 |     return d;"), "{said}");
    assert!(!said.contains("5 |         return d;"), "{said}");
}

/// `R1020` leaves an absence before the body starts, so the clause about an
/// absence speaks only when every `requires` is known to hold.
#[test]
fn an_absence_is_explained_only_after_a_proved_entry() {
    let source = |k: &str, d: &str| {
        format!(
            "f(k as int, d as int) out as ~int (requires(k > 0), ensures) {{
    ensures match out {{ v as int => v == 0 && k > 0, ~ => d != 0 }};
    return d.when {{ |v| v == 0 }};
}}
blind(k as int, d as int) as int {{
    return match f(k, d) {{ _v as int => 6 / k, ~ => 1 / d }};
}}
known(k as int, d as int) as int {{
    if k > 0 {{
        return match f(k, d) {{ _v as int => 6 / k, ~ => 8 / d }};
    }}
    return 0;
}}
main() {{
    print(known(1, 2));
    print(known(3, 0));
    print(blind({k}, {d}));
}}"
        )
    };
    let bad = source("0", "0");
    let kept = guards(&bad, "blind");
    assert_eq!(
        kept.iter().filter(|g| *g == "runtime R1002").count(),
        1,
        "{kept:?}"
    );
    assert!(guards(&bad, "known").iter().all(|g| g == "static"));
    let run = three_ways(&bad, 101);
    assert_eq!(run.stdout, b"4\n2\n");
    let said = String::from_utf8(run.stderr).unwrap();
    assert!(said.contains("R1002"), "{said}");
    three_ways(&source("2", "0"), 0);
}

#[test]
fn a_function_value_erases_the_clause_and_teaches_nothing() {
    let source = r#"
divisor(d as int) out as int (pure, ensures) {
    ensures out != 0;
    if d == 0 { return 1; }
    return d;
}
through(f as (int) as int, d as int) as int { return 12 / f(d); }
main() {
    f as (int) as int = divisor;
    g as (int) as int (pure) = divisor;
    print(12 / divisor(4));
    print(12 / f(3));
    print(12 / g(2));
    print(through(divisor, 1));
}
"#;
    assert_guards(
        source,
        "main",
        &["static", "runtime R1002", "runtime R1002"],
    );
    assert_guards(source, "through", &["runtime R1002"]);
    three_ways(source, 0);
    // The word alone is not a contract on effects.
    refused(
        "say(d as int) as int (ensures) { ensures true; print(d); return d; }
main() { f as (int) as int (pure) = say; f(1); }",
        &["E4001"],
    );
}

#[test]
fn a_write_after_the_call_ends_the_imported_fact() {
    let source = r#"
ensure(xs as MutRef<List<int>>) (ensures) {
    ensures xs.len() > 0;
    if xs.len() == 0 { xs.push(4); }
}
touch(xs as MutRef<List<int>>) { xs.pop()~; }
main() {
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    ensure(view);
    print(xs[0]);
    second as MutRef<List<int>> = xs.mut_ref();
    ensure(second);
    touch(second);
    print(xs[0]);
}
"#;
    assert_guards(source, "main", &["static", "runtime R1004"]);
    three_ways(source, 101);
}

#[test]
fn an_index_from_a_clause_expires_with_the_list() {
    let source = r#"
index(xs as Ref<List<int>>) out as ~int (ensures) {
    ensures match out { i as int => i within xs, ~ => xs.len() == 0 };
    zero as int = 0;
    return zero.when { |_z| xs.len() > 0 };
}
main() {
    xs as mut List<int> = [3];
    r as Ref<List<int>> = xs.ref();
    i as int = index(r).or_stop("empty");
    print(xs[i]);
    xs.pop()~;
    print(xs[i]);
}
"#;
    assert_guards(source, "main", &["static", "runtime R1004"]);
    three_ways(source, 101);
}

#[test]
fn proofs_use_only_proved_contracts() {
    accepted(
        "one(d as int) out as int (ensures) { ensures out > 0; return two(d); }
two(d as int) out as int (ensures) {
    ensures out > 1;
    if d > 1 { return d; }
    return 2;
}
main() { print(one(0)); }",
    );
    refused(
        "a(d as int) out as int (ensures) {
    ensures out > 0;
    if d > 5 { return d; }
    return b(d + 1);
}
b(d as int) out as int (ensures) {
    ensures out > 0;
    if d > 5 { return d; }
    return a(d + 1);
}
main() { print(a(0)); }",
        &["E6021", "E6021"],
    );
    refused(
        "a(d as int) out as int (ensures) { ensures out > 0; return a(d); }
main() { print(a(0)); }",
        &["E6021"],
    );
}

#[test]
fn generic_functions_state_facts_about_lengths() {
    let source = r#"
filled<T>(one as T, two as T) out as List<T> (ensures) {
    ensures out.len() > 0;
    r as mut List<T> = [one];
    r.push(two);
    return r;
}
main() {
    ys as List<int> = filled(7, 8);
    print(ys[0]);
}
"#;
    assert_guards(source, "main", &["static"]);
    three_ways(source, 0);
}

/// A client sees the clauses of a function of another module, never its body.
#[test]
fn clauses_cross_a_module_boundary() {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir()
        .join(format!("fortis-ensures-{}-{id}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let main = dir.join("main.ft");
    std::fs::write(
        &main,
        "use m;
main() {
    print(12 / m::stated(3));
    print(12 / m::silent(3));
}",
    )
    .unwrap();
    let graph = |body: &str| {
        std::fs::write(
            dir.join("m.ft"),
            format!(
                "public const LEAST as int = 1;
public stated(d as int) out as int (ensures) {{
    ensures out >= LEAST;
    {body}
}}
public silent(d as int) as int {{
    if d > 0 {{ return d; }}
    return 1;
}}"
            ),
        )
        .unwrap();
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_fortis"))
            .arg("graph")
            .arg(&main)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let dump = String::from_utf8(out.stdout).unwrap();
        let main = dump.split("function main\n").nth(1).unwrap();
        main.split("\nfunction ").next().unwrap().to_string()
    };
    let first = graph("if d > 0 { return d; } return 1;");
    let second = graph("return LEAST;");
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(first, second);
    assert_eq!(first.matches("[checked: static]").count(), 1, "{first}");
    assert_eq!(
        first.matches("[checked: runtime R1002]").count(),
        1,
        "{first}"
    );
}

/// Without the clauses the program has the same graph, cost and machine code.
#[test]
fn clauses_leave_nothing_in_executable_code() {
    let tail = r#"
main() {
    p as mut P = P { n = 0, xs = [] };
    q as MutRef<P> = p.mut_ref();
    some as ~int = 2;
    print(undo(q, some).or(0));
    print(p.n);
}
"#;
    let written = format!("{TYPES}{VALUES}{ROLLBACKS}{tail}");
    let mut depth = 0;
    let bare: String = written
        .replace(" out as ", " as ")
        .replace(" (pure, ensures)", " (pure)")
        .replace(" (ensures)", "")
        .lines()
        .map(|line| {
            let clause = depth > 0 || line.trim().starts_with("ensures ");
            if clause {
                depth += line.matches('{').count();
                depth -= line.matches('}').count();
            }
            if clause { "\n".into() } else { format!("{line}\n") }
        })
        .collect();
    assert!(!bare.contains("ensures"), "{bare}");
    for command in ["graph", "cost", "llvm"] {
        let text = |source| {
            // Every run has a directory of its own.
            output(command, source)
                .split("fortis-cell-")
                .enumerate()
                .map(|(i, part)| match part.split_once("probe.ft") {
                    Some((_, rest)) if i > 0 => rest.to_string(),
                    _ => part.to_string(),
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(text(&written), text(&bare), "{command}");
    }
}

fn clause(clause: &str) -> String {
    format!(
        "{TYPES}
helper(n as int) as int (pure) {{ return n; }}
f(n as int, b as bool, f64s as f64, xs as Ref<List<int>>, m as Ref<Map<int, int>>,
  p as Ref<P>, own as List<int>, name as string) out as int (ensures) {{
    ensures {clause};
    return 1;
}}
main() {{ }}"
    )
}

#[test]
fn conditions_outside_the_subset_are_unsupported() {
    for text in [
        "out > 0 || true",
        "out + 1 > 0",
        "-out < 0",
        "xs[0] == 1",
        "own.len() > 0",
        "1 within own",
        "name.len() > 0",
        "f64s == f64s",
        "b == b",
        "xs.is_empty()",
        "xs.at(0) == empty",
        "p.xs[0] > 0",
        "match n { _ => true }",
        "match out { _ => true }",
        "match out { 1 => true, _ => true }",
    ] {
        // A scalar result has no layers and no variants.
        let codes: &[&str] = if text.starts_with("match out { _") {
            &[]
        } else {
            &["E6022"]
        };
        refused(&clause(text), codes);
    }
    let said = refused(&clause("own.len() > 0"), &["E6022"]);
    assert!(said.contains("Ref<T>"), "{said}");
    accepted(&clause("(n < 3) == (n < 3) && b").replace("(n < 3) == (n < 3) && b", "!(b && !b)"));
}

#[test]
fn effects_and_exits_in_a_clause_are_impure() {
    for text in [
        "helper(1) == 1",
        "p.xs.push(1)",
        "xs.at(0).or_return() == 1",
        "xs.at(0).or_stop(\"no\") == 1",
        "xs.at(0).then { |v| v } == 1",
    ] {
        refused(&clause(text), &["E6002"]);
    }
}

#[test]
fn places_the_caller_does_not_share_are_unsupported() {
    // A pointer, and a struct that is moved even though it is flat.
    refused(
        "f(p as *mut int) (ensures) { ensures *p > 0; } main() { }",
        &["E6022"],
    );
    refused(
        "struct S { n as mut int; }
f(p as *mut S) (ensures) { ensures p.n > 0; } main() { }",
        &["E4010"],
    );
    let said = refused(
        "struct S { n as int; }
f(s as S) out as int (ensures) { ensures out == s.n; return s.n; }
main() { }",
        &["E6022"],
    );
    assert!(said.contains("given into ownership"), "{said}");
    accepted(
        "struct S { n as int; }
f(s as Ref<S>) out as int (ensures) { ensures out == s.n; return s.n; }
g(n as mut int) out as int (ensures) {
    ensures out == n;
    old as int = n;
    n = 9;
    return old;
}
main() { }",
    );
    refused(
        "g(n as mut int) out as int (ensures) {
    ensures out == n;
    n = 9;
    return n;
}
main() { }",
        &["E6021"],
    );
}

#[test]
fn matches_in_clauses_are_complete() {
    refused(
        "f(d as int) out as ~int (ensures) {
    ensures match out { v as int => v == 0 };
    return d.when { |v| v == 0 };
}
main() { }",
        &["E7001"],
    );
    refused(
        "enum C { Red, Blue }
f() out as C (ensures) {
    ensures match out { C::Red => true };
    return C::Red;
}
main() { }",
        &["E7001"],
    );
}

#[test]
fn the_result_name_belongs_to_the_clauses() {
    let body = |statement: &str| {
        format!(
            "f(xs as List<int>) out as int (ensures) {{
    ensures out == 1;
    {statement}
    return 1;
}}
main() {{ }}"
        )
    };
    for statement in [
        "print(out);",
        "out = 2;",
        "out += 2;",
        "if out > 0 { print(1); }",
        "g as () as int = capture(out) () as int { return out; }; g();",
        "print(out.to_i32().or(1));",
        "print(\"{out}\");",
    ] {
        refused(&body(statement), &["E6023"]);
    }
    for statement in [
        "out as int = 1;",
        "shadow out as int = 1;",
        "for out in 0..3 { }",
        "xs.at(0).then { |out| 1 }~;",
        "match xs.at(0) { out as int => { }, ~ => { } };",
        "out() { print(1); }",
    ] {
        refused(&body(statement), &["E3004"]);
    }
    // A nested function has names of its own.
    accepted(&body("own(out as int) as int { return out; } print(own(1));"));
    refused(
        "f(out as int) out as int (ensures) { ensures out > 0; return 1; } main() { }",
        &["E3004"],
    );
    refused(
        "const OUT as int = 1;
f() OUT as int (ensures) { ensures OUT > 0; return 1; } main() { }",
        &["E3004"],
    );
}

#[test]
fn misplaced_forms_are_refused() {
    for source in [
        "f() as int (ensures(true)) { return 1; } main() { }",
        "f() out as int { return 1; } main() { }",
        "f() as int (ensures) { return 1; } main() { }",
        "f() (ensures) { ensures true; print(1); ensures true; } main() { }",
    ] {
        refused(source, &["E6024"]);
    }
    refused("main() (ensures) { ensures true; }", &["E3008"]);
    accepted(
        "ensures(n as int) { print(n); }
main() { ensures(5); ensures as int = 1; print(ensures); }",
    );
}

#[test]
fn every_new_code_is_explained() {
    for code in ["E6021", "E6022", "E6023", "E6024"] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_fortis"))
            .args(["--explain", code])
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success() && text.contains(code), "{text}");
    }
}
