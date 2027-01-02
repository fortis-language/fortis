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

/// Replaces clauses before `{` with spaces, keeping every body position.
fn without_clauses(source: &str) -> String {
    let mut out = String::new();
    let mut rest = source;
    while let Some(at) = rest.find(" ensures ") {
        out.push_str(&rest[..at]);
        let tail = &rest[at..];
        let open = tail.find('{').expect("body brace");
        let mut depth = 0usize;
        let mut close = open;
        for (i, ch) in tail.char_indices().skip_while(|(i, _)| *i < open) {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        close = i;
                        break;
                    }
                }
                _ => {}
            }
        }
        let after = tail[close + 1..].trim_start();
        let body = if after.starts_with('{') {
            tail.len() - after.len()
        } else {
            open
        };
        for ch in tail[..body].chars() {
            if ch == '\n' || ch == '\r' {
                out.push(ch);
            } else {
                out.push(' ');
            }
        }
        rest = &tail[body..];
    }
    out.push_str(rest);
    out.replace(" out as ", "     as ")
}

/// Declarations shared by most programs.
const TYPES: &str = r#"
const LOW as int = 1;
struct P {
    n as mut int;
    xs as mut List<int>;
}
enum C {
    red,
    later(days as int),
}
"#;

const VALUES: &str = r#"
nonempty(xs as Ref<List<int>>) out as List<int> ensures out.len() > 0 ensures 0 < out.len(){r as mut List<int> = xs.copy();
    if r.len() == 0 {
        r.push(1);
    }
    return r;
}
divisor(d as int) out as int (pure) ensures out != 0 && out >= LOW ensures !(out < 1) ensures 0 < LOW <= out{if d > 0 {
        return d;
    }
    1
}
clamp_index(xs as Ref<List<int>>, i as int) out as ~int ensures match out {
        k as int => 0 <= k < xs.len(),
        ~ => xs.len() == 0,
    }{if 0 <= i < xs.len() {
        return i;
    }
    zero as int = 0;
    return zero.when { |_v| xs.len() > 0 };
}
pick(k as int) out as C ensures match out {
        C::red => k <= 0,
        C::later(days) => days == k && days > 0,
    }{if k <= 0 {
        return C::red;
    }
    return C::later { days = k };
}
build(k as int) out as P ensures out::n == k ensures out::xs.len() == 1{return P { n = k, xs = [k] };
}
flag(k as int) out as bool ensures out{return k == k;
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
    std::io::print("{a[0]}");
    std::io::print("{10 / divisor(5)}");
    s as Ref<List<int>> = a.ref();
    match clamp_index(s, 9) {
        k as int => { std::io::print("{a[k]}"); },
        ~ => { std::io::print("empty"); },
    };
    p as P = build(3);
    std::io::print("{p::xs[0]}");
    std::io::print("{6 / divisor(p::n)}");
    if flag(1) { std::io::print("flag"); }
}
later(k as int) as int {
    return match pick(k) {
        C::later(days) => 12 / days,
        C::red => 0,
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
undo(p as MutRef<P>, k as ~int) out as ~int ensures match out {
        _v as int => p::n == 7,
        ~ => p::n == 1,
    }{~{ p::n = 1; }
    p::n = 7;
    v as int = k.or_return();
    v
}
reserve(xs as MutRef<List<int>>, k as ~int) out as ~int ensures match out {
        _v as int => 0 < xs.len(),
        ~ => true,
    }{xs.push~(5);
    v as int = k.or_return();
    return v;
}
slot(m as MutRef<Map<int, int>>, at as int, k as ~int) out as ~int ensures match out {
        _v as int => m.has(at),
        ~ => true,
    }{m.put~(at, 5);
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
    no as ~int = p::xs.first();
    q as MutRef<P> = p.mut_ref();
    undone as ~int = undo(q, no);
    match undone {
        _v as int => { std::io::print("done"); },
        ~ => { std::io::print("{8 / p::n}"); },
    };
    some as ~int = 2;
    again as MutRef<P> = p.mut_ref();
    done as ~int = undo(again, some);
    match done {
        _v as int => { std::io::print("{14 / p::n}"); },
        ~ => { std::io::print("undone"); },
    };
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    taken as ~int = reserve(view, some);
    match taken {
        _v as int => { std::io::print("{xs[0]}"); },
        ~ => { std::io::print("undone"); },
    };
    m as mut Map<int, int> = Map();
    into as MutRef<Map<int, int>> = m.mut_ref();
    put as ~int = slot(into, 4, some);
    match put {
        _v as int => { std::io::print("{m[4]}"); },
        ~ => { std::io::print("undone"); },
    };
}
"#
    );
    assert_guards(&source, "main", &["static"; 4]);
    let run = three_ways(&source, 0);
    assert_eq!(run.stdout, b"8\n2\n5\n5\n");
}

/// Named fault arms take part in `ensures match out` and rollback facts.
#[test]
fn named_fault_arms_carry_ensures_and_rollback_facts() {
    let complete = r#"struct Short { missing as int; }
check(n as int) out as () ~ Short | ~
    ensures match out {
        () => true,
        ~Short { missing, .. } => missing > 0,
        ~_ => true,
    }
{
    if n == 0 { return; }
    if n == 1 { return ~; }
    return ~Short { missing = 2 };
}
main() { }"#;
    accepted(complete);
    let missing = r#"struct Short { missing as int; }
check(n as int) out as () ~ Short | ~
    ensures match out {
        () => true,
        ~Short { missing, .. } => missing > 0,
    }
{
    if n == 0 { return; }
    if n == 1 { return ~; }
    return ~Short { missing = 2 };
}
main() { }"#;
    refused(missing, &["E7001"]);
    let dead = r#"struct Short { missing as int; }
check(n as int) out as () ~ Short | ~
    ensures match out {
        () => true,
        ~_ => true,
        ~Short { missing, .. } => missing > 0,
    }
{
    if n == 0 { return; }
    if n == 1 { return ~; }
    return ~Short { missing = 2 };
}
main() { }"#;
    refused(dead, &["E7002"]);

    let rollback = |clause: &str, expected: &[&str]| {
        let src = format!(
            "struct Short {{ missing as int; }}
             struct P {{ n as mut int; }}
             check(p as MutRef<P>, k as int) out as int ~ Short
                 ensures match out {{
                     v as int => p::n == 7,
                     ~Short {{ missing, .. }} => {clause},
                 }}
             {{
                 ~{{ p::n = 1; }}
                 p::n = 7;
                 if k < 0 {{ return ~Short {{ missing = 1 }}; }}
                 return k;
             }}
             main() {{ }}"
        );
        if expected.is_empty() {
            accepted(&src);
        } else {
            refused(&src, expected);
        }
    };
    rollback("p::n == 7", &["E6021"]);
    rollback("p::n == 1", &[]);
}

/// A fact that holds before the rollback proves nothing about the state after it.
#[test]
fn a_fact_true_only_before_a_rollback_is_refused() {
    let undo = |clause: &str| {
        format!(
            "{TYPES}undo(p as MutRef<P>, k as ~int) out as ~int ensures {clause}{{~{{ p::n = 1; }}
    p::n = 7;
    v as int = k.or_return();
    v
}}
main() {{ }}"
        )
    };
    let said = refused(&undo("p::n == 7"), &["E6021"]);
    assert!(said.contains("k.or_return()"), "{said}");
    refused(&undo("match out { _v as int => true, ~ => p::n == 7 }"), &["E6021"]);
    accepted(&undo("match out { _v as int => p::n == 7, ~ => p::n == 1 }"));
    accepted(&undo("p::n > 0"));

    let push = |clause: &str| {
        format!(
            "reserve(xs as MutRef<List<int>>, k as ~int) out as ~int ensures {clause}{{n as int = xs.len();
    xs.push~(5);
    v as int = k.or_return();
    return v;
}}
main() {{ }}"
        )
    };
    refused(&push("xs.len() > 0"), &["E6021"]);
    refused(&push("0 <= 0 < xs.len()"), &["E6021"]);
    accepted(&push("match out { _v as int => xs.len() > 0, ~ => true }"));

    let put = |clause: &str| {
        format!(
            "slot(m as MutRef<Map<int, int>>, k as ~int) out as ~int ensures {clause}{{m.put~(4, 5);
    v as int = k.or_return();
    return v;
}}
main() {{ }}"
        )
    };
    refused(&put("m.has(4)"), &["E6021"]);
    accepted(&put("match out { _v as int => m.has(4), ~ => true }"));

    // The restored state is known when it was known before the change.
    accepted(
        "fill(xs as MutRef<List<int>>, k as ~int) out as ~int ensures xs.len() == 1{if xs.len() != 1 {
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
        "keep(xs as MutRef<List<int>>, k as ~int) out as ~int ensures match out { _v as int => true, ~ => xs.len() == 2 }{if xs.len() != 2 {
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
        "f(n as int) out as List<int> ensures out.len() > 0{r as mut List<int> = [1];
    for i in 0..n { r.push(i); }
    return r;
}",
        "f(n as int) out as int ensures out >= 10{i as mut int = n;
    while i < 10 { i = i + 1; }
    return i;
}",
        "f(k as int) out as C ensures match out { C::red => k == 0, _ => k != 0 }{if k == 0 { return C::red; }
    return C::later { days = k };
}",
        "f(p as MutRef<P>) ensures p::n == 3 ensures p::xs.len() == 2{q as P = P { n = 3, xs = [1, 2] };
    p = q;
}",
        "f(p as MutRef<P>, q as MutRef<P>) ensures q::n == 4{p::n = 3;
    q::n = 4;
}",
        "f(p as MutRef<P>, k as ~int) out as ~int ensures match out { _v as int => p::n == 9, ~ => p::n == 1 }{~{ p::n = 1; }
    ~{ p::n = 2; }
    p::n = 9;
    v as int = k.or_return();
    return v;
}",
        "f(i as int) out as ~int requires i > 3 && i < 9 ensures match out { v as int => 3 < v < 9, ~ => false }{return i;
}",
        "f(n as i128) out as i128 ensures out < 170141183460469231731687303715884105727{if n > 3 { return 3; }
    return n;
}",
    ] {
        accepted(&program(function));
    }
    for function in [
        "f(n as int) out as List<int> ensures out.len() > 0{r as mut List<int> = [1];
    for i in 0..n { r.pop()~; }
    return r;
}",
        "f(n as int) out as int ensures out == 10{i as mut int = n;
    while i < 10 { i = i + 1; }
    return i;
}",
        "f(k as int) out as C ensures match out { C::red => k != 0, _ => k != 0 }{if k == 0 { return C::red; }
    return C::later { days = k };
}",
        "f(xs as MutRef<List<int>>, g as (MutRef<List<int>>) as int) out as int ensures xs.len() > 0{xs.push(1);
    return g(xs);
}",
        "f(p as MutRef<P>, q as MutRef<P>) ensures p::n == 3{p::n = 3;
    q::n = 4;
}",
        "f(p as MutRef<P>, q as *mut P) ensures p::n == 3{p::n = 3;
    (*q)::n = 4;
}",
        "f(p as MutRef<P>, k as ~int) out as ~int ensures match out { _v as int => true, ~ => p::n == 2 }{~{ p::n = 1; }
    ~{ p::n = 2; }
    p::n = 9;
    v as int = k.or_return();
    return v;
}",
        "f(xs as MutRef<List<int>>, k as ~int) out as ~int ensures xs.len() > 0{for i in 0..3 {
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
layered(k as int, inner as ~int) out as ~(~int) ensures match out {
        _v as int => k > 1,
        _w as ~int => k == 1,
        ~ => k < 1,
    }{if k > 1 {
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
        "main() { no as ~int = 1; std::io::print(\"{layered(1, no).or(no).or(4)}\"); }"
    );
    accepted(&source);
    // An exit with an empty inner layer goes to `v as ~T`, whose clause is
    // false, however true the clause of `~` is.
    let inner = |clause: &str| {
        format!(
            "inner(k as int) out as ~(~int) ensures match out {{ _v as int => true, {clause} }}{{no as ~int = k.when {{ |_v| false }};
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
ensure(xs as MutRef<List<int>>) ensures xs.len() >= 1{if xs.len() > 0 {
        return;
    }
    xs.push(4);
}
main() {
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    ensure(view);
    std::io::print("{xs[0]}");
}
"#;
    assert_guards(source, "main", &["static"]);
    three_ways(source, 0);
    let broken = source.replace("    xs.push(4);\n", "");
    let said = refused(&broken, &["E6021"]);
    assert!(said.contains("5 | }"), "{said}");
}

#[test]
fn a_missing_branch_names_the_clause_and_the_exit() {
    let said = refused(
        "f(d as int) out as int
    ensures out > 0
    ensures out != 7 {
    if d > 7 {
        return d;
    }
    return d;
}
main() { }",
        &["E6021", "E6021"],
    );
    assert_eq!(said.matches("ensures out > 0").count(), 1, "{said}");
    assert!(said.contains("7 |     return d;"), "{said}");
    assert!(!said.contains("5 |         return d;"), "{said}");
}

/// An unmet `requires` stops the program instead of producing an absence;
/// a proved entry lets the postcondition speak about the absence path.
#[test]
fn an_absence_is_explained_only_after_a_proved_entry() {

    let source = |k: &str, d: &str| {
        format!(
            "f(k as int, d as int) out as ~int requires k > 0 ensures match out {{ v as int => v == 0 && k > 0, ~ => d != 0 }}{{return d.when {{ |v| v == 0 }};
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
    std::io::print(\"{{known(1, 2)}}\");
    std::io::print(\"{{known(3, 0)}}\");
    std::io::print(\"{{blind({k}, {d})}}\");
}}"
        )
    };
    let bad = source("0", "0");
    let kept = guards(&bad, "blind");
    assert_eq!(
        kept.iter().filter(|g| *g == "runtime R1020").count(),
        1,
        "{kept:?}"
    );
    assert!(guards(&bad, "known").iter().all(|g| g == "static"));
    let run = three_ways(&bad, 101);
    assert_eq!(run.stdout, b"4\n2\n");
    let said = String::from_utf8(run.stderr).unwrap();
    assert!(said.contains("R1020"), "{said}");
    three_ways(&source("2", "0"), 0);
}

#[test]
fn a_function_value_erases_the_clause_and_teaches_nothing() {
    let source = r#"
divisor(d as int) out as int (pure) ensures out != 0{if d == 0 { return 1; }
    return d;
}
through(f as (int) as int, d as int) as int { return 12 / f(d); }
main() {
    f as (int) as int = divisor;
    g as (int) as int (pure) = divisor;
    std::io::print("{12 / divisor(4)}");
    std::io::print("{12 / f(3)}");
    std::io::print("{12 / g(2)}");
    std::io::print("{through(divisor, 1)}");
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
        "say(d as int) as int ensures true{std::io::print(\"{d}\"); return d; }
main() { f as (int) as int (pure) = say; f(1); }",
        &["E4001"],
    );
}

#[test]
fn a_write_after_the_call_ends_the_imported_fact() {
    let source = r#"
ensure(xs as MutRef<List<int>>) ensures xs.len() > 0{if xs.len() == 0 { xs.push(4); }
}
touch(xs as MutRef<List<int>>) { xs.pop()~; }
main() {
    xs as mut List<int> = [];
    view as MutRef<List<int>> = xs.mut_ref();
    ensure(view);
    std::io::print("{xs[0]}");
    second as MutRef<List<int>> = xs.mut_ref();
    ensure(second);
    touch(second);
    std::io::print("{xs[0]}");
}
"#;
    assert_guards(source, "main", &["static", "runtime R1004"]);
    three_ways(source, 101);
}

#[test]
fn an_index_from_a_clause_expires_with_the_list() {
    let source = r#"
index(xs as Ref<List<int>>) out as ~int ensures match out { i as int => 0 <= i < xs.len(), ~ => xs.len() == 0 }{zero as int = 0;
    return zero.when { |_z| xs.len() > 0 };
}
main() {
    xs as mut List<int> = [3];
    r as Ref<List<int>> = xs.ref();
    i as int = index(r).or_stop("empty");
    std::io::print("{xs[i]}");
    xs.pop()~;
    std::io::print("{xs[i]}");
}
"#;
    assert_guards(source, "main", &["static", "runtime R1004"]);
    three_ways(source, 101);
}

#[test]
fn proofs_use_only_proved_contracts() {
    accepted(
        "one(d as int) out as int ensures out > 0{return two(d); }
two(d as int) out as int ensures out > 1{if d > 1 { return d; }
    return 2;
}
main() { std::io::print(\"{one(0)}\"); }",
    );
    refused(
        "a(d as int) out as int ensures out > 0{if d > 5 { return d; }
    return b(d + 1);
}
b(d as int) out as int ensures out > 0{if d > 5 { return d; }
    return a(d + 1);
}
main() { std::io::print(\"{a(0)}\"); }",
        &["E6021", "E6021"],
    );
    refused(
        "a(d as int) out as int ensures out > 0{return a(d); }
main() { std::io::print(\"{a(0)}\"); }",
        &["E6021"],
    );
}

#[test]
fn generic_functions_state_facts_about_lengths() {
    let source = r#"
filled<T>(one as T, two as T) out as List<T> ensures out.len() > 0{r as mut List<T> = [one];
    r.push(two);
    return r;
}
main() {
    ys as List<int> = filled(7, 8);
    std::io::print("{ys[0]}");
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
    std::io::print(\"{12 / m::stated(3)}\");
    std::io::print(\"{12 / m::silent(3)}\");
}",
    )
    .unwrap();
    let graph = |body: &str| {
        std::fs::write(
            dir.join("m.ft"),
            format!(
                "public const LEAST as int = 1;
public stated(d as int) out as int (pure) ensures out >= LEAST{{{body}
}}
public silent(d as int) as int (pure) {{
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
    std::io::print("{undo(q, some).or(0)}");
    std::io::print("{p::n}");
}
"#;
    let written = format!("{TYPES}{VALUES}{ROLLBACKS}{tail}");
    let bare = without_clauses(&written);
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
  p as Ref<P>, own as List<int>, name as string) out as int ensures {clause}{{return 1;
}}
main() {{ }}"
    )
}

#[test]
fn conditions_outside_the_subset_are_unsupported() {
    for text in [
        "out + 1 > 0",
        "-out < 0",
        "xs[0] == 1",
        "own.len() > 0",
        "name.len() > 0",
        "f64s == f64s",
        "b == b",
        "xs.is_empty()",
        "xs.at(0) == empty",
        "p::xs[0] > 0",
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
    accepted(&clause("out > 0 || true"));
}

#[test]
fn effects_and_exits_in_a_clause_are_impure() {
    for text in [
        "helper(1) == 1",
        "p::xs.push(1)",
        "xs.at(0).or_return() == 1",
        "xs.at(0).or_stop(\"no\") == 1",
        "(xs.at(0).then { |v| v }) == 1",
    ] {
        refused(&clause(text), &["E6002"]);
    }
}

#[test]
fn places_the_caller_does_not_share_are_unsupported() {
    // A pointer, and a struct that is moved even though it is flat.
    refused(
        "f(p as *mut int) ensures *p > 0{} main() { }",
        &["E6022"],
    );
    refused(
        "struct S { n as mut int; }
f(p as *mut S) ensures p::n > 0{} main() { }",
        &["E4010"],
    );
    let said = refused(
        "struct S { n as int; }
f(s as S) out as int ensures out == s::n{return s::n; }
main() { }",
        &["E6022"],
    );
    assert!(said.contains("given into ownership"), "{said}");
    accepted(
        "struct S { n as int; }
f(s as Ref<S>) out as int ensures out == s::n{return s::n; }
g(n as mut int) out as int ensures out == n{old as int = n;
    n = 9;
    return old;
}
main() { }",
    );
    refused(
        "g(n as mut int) out as int ensures out == n{n = 9;
    return n;
}
main() { }",
        &["E6021"],
    );
}

#[test]
fn matches_in_clauses_are_complete() {
    refused(
        "f(d as int) out as ~int ensures match out { v as int => v == 0 }{return d.when { |v| v == 0 };
}
main() { }",
        &["E7001"],
    );
    refused(
        "enum C { red, blue }
f() out as C ensures match out { C::red => true }{return C::red;
}
main() { }",
        &["E7001"],
    );
}

#[test]
fn the_result_name_belongs_to_the_clauses() {
    let body = |statement: &str| {
        format!(
            "f(xs as List<int>) out as int ensures out == 1{{{statement}
    return 1;
}}
main() {{ }}"
        )
    };
    for statement in [
        "std::io::print(\"{out}\");",
        "out = 2;",
        "out += 2;",
        "if out > 0 { std::io::print(\"{1}\"); }",
        "g as () as int = capture(out) () as int { return out; }; g();",
        "std::io::print(\"{out.to_i32().or(1)}\");",
        "std::io::print(\"{out}\");",
    ] {
        refused(&body(statement), &["E6023"]);
    }
    for statement in [
        "out as int = 1;",
        "shadow out as int = 1;",
        "for out in 0..3 { }",
        "xs.at(0).then { |out| 1 }~;",
        "match xs.at(0) { out as int => { }, ~ => { } };",
        "out() { std::io::print(\"{1}\"); }",
    ] {
        refused(&body(statement), &["E3004"]);
    }
    // A nested function has names of its own.
    accepted(&body("own(out as int) as int { return out; } std::io::print(\"{own(1)}\");"));
    refused(
        "f(out as int) out as int ensures out > 0{return 1; } main() { }",
        &["E3004"],
    );
    refused(
        "const OUT as int = 1;
f() OUT as int ensures OUT > 0{return 1; } main() { }",
        &["E3012", "E3004"],
    );
}

#[test]
fn misplaced_forms_are_refused() {
    for source in [
        "f() out as int { return 1; } main() { }",
        "struct S { state.f() as int ensures true { return 1; } }",
    ] {
        refused(source, &["E6024"]);
    }
    for source in [
        "f() as int (ensures(true)) { return 1; } main() { }",
        "f() as int (ensures) { return 1; } main() { }",
        "f() out as int (ensures) { return 1; } main() { }",
        "f() as int { ensures true; return 1; } main() { }",
    ] {
        refused(source, &["E2015"]);
    }
    refused("main() ensures true { }", &["E3008"]);
    accepted(
        "ensures(n as int) { std::io::print(\"{n}\"); }
main() { ensures(5); ensures as int = 1; std::io::print(\"{ensures}\"); }",
    );
}

#[test]
fn disjunctions_are_proved_and_imported() {
    accepted(
        "pick(n as int) out as int ensures out > 0 || out == 0 {
    if n > 0 { return n; }
    return 0;
}
main() { std::io::print(\"{pick(0)}\"); }",
    );
    let both = r#"
either(n as int) out as int ensures out > 0 || out < 0 {
    if n > 0 { return n; }
    return 1;
}
main() {
    x as int = either(0);
    if x <= 0 { std::io::print("{10 / x}"); }
    if x >= 0 { std::io::print("{10 / x}"); }
}
"#;
    assert_guards(both, "main", &["static", "static"]);
    three_ways(both, 0);
    let chain = r#"
nonzero(n as int) out as int
    ensures out > 10 || out < -10 || out != 0 {
    if n > 10 { return n; }
    if n < -10 { return n; }
    if n != 0 { return n; }
    return 1;
}
main() {
    x as int = nonzero(0);
    if x <= 10 && x >= -10 {
        std::io::print("{10 / x}");
    }
}
"#;
    assert_guards(chain, "main", &["static"]);
    three_ways(chain, 0);
    accepted(
        "check(n as int) out as ~int ensures match out {
    v as int => v > 0 || v < -5,
    ~ => true,
} {
    if n == 0 { return ~; }
    if n > 0 { return n; }
    if n < -5 { return n; }
    return ~;
}
main() { }",
    );
    refused(
        "f() out as int ensures out > 0 || out < 0 { return 0; }
main() { }",
        &["E6021"],
    );
}

#[test]
fn explicit_return_absence_reports_its_site() {
    let source = "half() as ~int {\n    return ~;\n}\nmain() {\n    no as ~int = half();\n    no.or_else { std::io::print(\"{~}\"); 0 }~;\n}\n";
    let text = output("run", source);
    assert!(text.contains("R1012 Rejected: return ~ — "), "{text}");
    assert!(text.contains("probe.ft:2"), "{text}");
    three_ways(source, 0);
    let said = refused("f() as int { return ~; } main() { }", &["E4001"]);
    assert!(said.contains("declare the result as `~T`"), "{said}");
    refused("f() { return ~; } main() { }", &["E4029"]);
    refused(
        "f() as ~int { ~{ return ~; } return 1; } main() { }",
        &["E5023"],
    );
}

#[test]
fn explicit_return_absence_rolls_back_and_closes_cells() {
    let source = r#"
struct P { n as mut int; }
cell Counter {
    count as mut int = 0;

    mut state.bump() {
        state::count = state::count + 1;
    }
}

undo(p as MutRef<P>, xs as MutRef<List<int>>, m as MutRef<Map<int, int>>)
    out as ~int
    ensures match out {
        _v as int => true,
        ~ => p::n == 1,
    } {
    ~{ p::n = 1; }
    xs.push~(1);
    m.put~(2, 3);
    return ~;
}

make_cell(xs as MutRef<List<int>>) as ~int {
    c as Cell<Counter> = create Counter();
    c.post().bump();
    xs.push~(9);
    return ~;
}

main() {
    p as mut P = P { n = 0 };
    pv as MutRef<P> = p.mut_ref();
    xs as mut List<int> = [];
    xv as MutRef<List<int>> = xs.mut_ref();
    m as mut Map<int, int> = Map();
    mv as MutRef<Map<int, int>> = m.mut_ref();
    no as ~int = undo(pv, xv, mv);
    no.then { |_v| std::io::print("unexpected"); }~;
    std::io::print("{p::n} {xs.len()} {m.len()}");
    ys as mut List<int> = [];
    yv as MutRef<List<int>> = ys.mut_ref();
    stopped as ~int = make_cell(yv);
    stopped.then { |_v| std::io::print("unexpected"); }~;
    std::io::print("{ys.len()}");
}
"#;
    let run = three_ways(source, 0);
    assert_eq!(run.stdout, b"1 0 0\n0\n");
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
