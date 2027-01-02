//! Typed MIR-VM regression and R2 structural/stress tests.

use fortis_diagnostics::{Sink, SourceFile};
use fortis_interp::{
    CONST_BUDGET, ConstStop, Detail, Ended, Escape, Output, Proof, prepare_consts, run_prepared,
    run_proofs_prepared,
};
use fortis_lexer::Lexer;

#[derive(Default, PartialEq, Eq, Debug)]
struct Captured {
    stdout: String,
    stderr: String,
}

impl Output for Captured {
    fn line(&mut self, text: &str) {
        self.stdout.push_str(text);
        self.stdout.push('\n');
    }
    fn text(&mut self, text: &str) {
        self.stdout.push_str(text);
    }
    fn err(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

fn compile(source: &str) -> (fortis_tree::Program, fortis_check::CheckArtifact) {
    let file = SourceFile::new(0, "mir-vm-diff", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let checked = fortis_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    (program, checked)
}

fn run_vm(source: &str) -> (Result<Ended, Escape>, Captured) {
    let (program, checked) = compile(source);
    let consts = prepare_consts(&program, &checked, CONST_BUDGET).expect("const prep");
    let mut out = Captured::default();
    let res = run_prepared(&program, &checked, &consts, &mut out);
    (res, out)
}

#[test]
fn rollback_scenarios_preserve_lifo_semantics() {
    let helper = r#"
show_list(xs as Ref<List<int>>) as string {
    if xs.len() == 0 { return "-"; }
    out as mut string = "";
    i as mut int = 0;
    while i < xs.len() {
        if i > 0 { out = "{out},"; }
        out = "{out}{xs[i]}";
        i = i + 1;
    }
    return out;
}
show_opt(v as ~int) as string {
    return match v { n as int => "{n}", ~ => "-" };
}
fail_opt() as ~int {
    none as List<int> = [];
    return none.first();
}
"#;
    let cases = [
        (
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(20);
    m.put~(1, 999);
    m.put~(2, 55);
    return fail_opt();
}}
main() {{
    xs as mut List<int> = [10];
    m as mut Map<int, int> = Map();
    m.put(1, 100);
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    fortis_print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
            "10 | 100,-\n",
        ),
        (
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(20);
    m.put~(1, 999);
    m.put~(2, 55);
    return 1;
}}
main() {{
    xs as mut List<int> = [10];
    m as mut Map<int, int> = Map();
    m.put(1, 100);
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    fortis_print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
            "10,20 | 999,55\n",
        ),
        (
            format!(
                r#"{helper}
inner(b as MutRef<List<int>>) as ~int {{
    b.push~(77);
    return fail_opt();
}}
outer(a as MutRef<List<int>>, b as MutRef<List<int>>) as ~int {{
    a.push~(1);
    inner(b).or(0);
    a.push~(2);
    return 1;
}}
main() {{
    a as mut List<int> = [];
    b as mut List<int> = [];
    ar as MutRef<List<int>> = a.mut_ref();
    br as MutRef<List<int>> = b.mut_ref();
    outer(ar, br).or(0);
    av as Ref<List<int>> = a.ref();
    bv as Ref<List<int>> = b.ref();
    fortis_print("{{show_list(av)}};{{show_list(bv)}} | -");
}}"#
            ),
            "1,2;- | -\n",
        ),
        (
            format!(
                r#"{helper}
inner(a as MutRef<List<int>>) as ~int {{
    a.push~(5);
    return 1;
}}
outer(a as MutRef<List<int>>, b as MutRef<List<int>>) as ~int {{
    inner(a).or(0);
    b.push~(6);
    return fail_opt();
}}
main() {{
    a as mut List<int> = [];
    b as mut List<int> = [];
    ar as MutRef<List<int>> = a.mut_ref();
    br as MutRef<List<int>> = b.mut_ref();
    outer(ar, br).or(0);
    av as Ref<List<int>> = a.ref();
    bv as Ref<List<int>> = b.ref();
    fortis_print("{{show_list(av)}};{{show_list(bv)}} | -");
}}"#
            ),
            "5;- | -\n",
        ),
        (
            format!(
                r#"{helper}
inner(m as MutRef<Map<int, int>>) as ~int {{
    m.put~(1, 30);
    return 1;
}}
outer(m as MutRef<Map<int, int>>) as ~int {{
    inner(m).or(0);
    m.put~(1, 20);
    return fail_opt();
}}
main() {{
    m as mut Map<int, int> = Map();
    m.put(1, 10);
    mr as MutRef<Map<int, int>> = m.mut_ref();
    outer(mr).or(0);
    fortis_print("- | {{show_opt(m.get(1))}}");
}}"#
            ),
            "- | 30\n",
        ),
        (
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(1);
    xs.push~(2);
    m.put~(1, 7);
    m.put~(1, 8);
    m.put~(2, 9);
    return fail_opt();
}}
main() {{
    xs as mut List<int> = [];
    m as mut Map<int, int> = Map();
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    fortis_print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
            "- | -,-\n",
        ),
    ];

    for (src, want) in &cases {
        let (res, out) = run_vm(src);
        assert_eq!(res, Ok(Ended::Fine));
        assert_eq!(out.stdout, *want);
    }
}

#[test]
fn const_and_requires_respect_budget() {
    let src = r#"
const BASE as int = 7;
const DOUBLED as int = BASE * 2 + 3;
checked(x as int) as ~int (pure) requires x > 0 {
    return x + DOUBLED;
}
main() {
    a as ~int = checked(5);
    fortis_print("{a.or(-99)}");
}
"#;
    let (res, out) = run_vm(src);
    assert_eq!(res, Ok(Ended::Fine));
    assert_eq!(out.stdout, "22\n");

    let loop_src = r#"
spin(n as int) as int (pure) {
    i as mut int = 0;
    while i < n { i = i + 1; }
    return i;
}
const TOO_BIG as int = spin(10000);
main() {}
"#;
    let (prog, checked) = compile(loop_src);
    assert_eq!(
        prepare_consts(&prog, &checked, 50),
        Err(ConstStop::Budget("TOO_BIG".into()))
    );
}

#[test]
fn proofs_and_scenarios_report_expected_outcomes() {
    let src = r#"
test ok_test {
    x as int = 2 + 3;
    assert x == 5;
}
test fail_test {
    assert 1 == 2;
}
scenario counter_ok {
    c as mut int = 0;
    invariant c >= 0;
    c = c + 1;
    c = c + 1;
    invariant c == 2;
}
scenario counter_fail {
    c as mut int = 5;
    invariant c >= 0;
    c = c - 10;
}
"#;
    let (program, checked) = compile(src);
    let consts = prepare_consts(&program, &checked, CONST_BUDGET).expect("const");
    let mut out = Captured::default();
    let proofs = run_proofs_prepared(&program, &checked, &consts, &mut out);
    assert_eq!(proofs.len(), 4);
    assert!(matches!(proofs[0], (ref n, Proof::Passed) if n == "ok_test"));
    assert!(matches!(proofs[1], (ref n, Proof::Broke(_, None)) if n == "fail_test"));
    assert!(matches!(proofs[2], (ref n, Proof::Passed) if n == "counter_ok"));
    assert!(matches!(proofs[3], (ref n, Proof::Broke(_, Some(_))) if n == "counter_fail"));
}

#[test]
fn generic_box_of_optional_executes_cleanly() {
    let src = r#"
struct Box<T> {
    value as T;
}
read_box(b as Box<~int>) as ~int {
    x as ~int = b::value;
    return x;
}
main() {
    none as List<int> = [];
    full as Box<~int> = Box { value = 42 };
    empty_box as Box<~int> = Box { value = none.first() };
    a as ~int = read_box(full.copy());
    b as ~int = read_box(empty_box.copy());
    c as int = match full::value {
        v as int => v,
        ~ => -1,
    };
    d as int = match empty_box::value {
        v as int => v,
        ~ => -1,
    };
    fortis_print("{a.or(-9)} {b.or(-9)} {c} {d} {full::value.or(-9)} {empty_box::value.or(-9)}");
}
"#;
    let (res, out) = run_vm(src);
    assert_eq!(res, Ok(Ended::Fine));
    assert_eq!(out.stdout, "42 -9 42 -1 42 -9\n");
}

#[test]
fn or_stop_literal_vs_dynamic_fault_detail() {
    let lit_src = r#"
fail_opt() as ~int {
    xs as List<int> = [];
    return xs.first();
}
main() {
    fail_opt().or_stop("boom");
}
"#;
    let (res, _) = run_vm(lit_src);
    assert!(matches!(res, Err(Escape::Fault(f)) if matches!(f.detail(), Detail::Literal(_))));

    let dyn_src = r#"
fail_opt() as ~int {
    xs as List<int> = [];
    return xs.first();
}
main() {
    tag as string = "ctx";
    fail_opt().or_stop("{tag}: {~}");
}
"#;
    let (res, _) = run_vm(dyn_src);
    assert!(matches!(res, Err(Escape::Fault(f)) if matches!(f.detail(), Detail::Said(_))));
}

#[test]
fn r2_stress_nested_branches_and_loop_control() {
    let src = r#"
compute(n as int) as int {
    acc as mut int = 0;
    i as mut int = 0;
    while i < n {
        i = i + 1;
        if i % 3 == 0 {
            continue;
        }
        if i > 8 {
            break;
        }
        if i % 2 == 0 {
            if i == 4 {
                acc = acc + 100;
            } else {
                acc = acc + i * 2;
            }
        } else {
            acc = acc + i;
        }
    }
    return acc;
}
main() {
    fortis_print("{compute(0)} {compute(5)} {compute(20)}");
}
"#;
    let (res, out) = run_vm(src);
    assert_eq!(res, Ok(Ended::Fine));
    // i=1:+1, 2:+4, 3:skip, 4:+100, 5:+5, 6:skip, 7:+7, 8:+16, 9:skip, 10:break
    assert_eq!(out.stdout, "0 110 133\n");
}

#[test]
fn r2_stress_nested_optional_match_and_layers() {
    let src = r#"
wrap(mode as int) as ~(~int) {
    xs as List<int> = [];
    if mode == 0 {
        outer as List<~int> = [];
        return outer.first();
    }
    if mode == 1 {
        inner as ~int = xs.first();
        return inner;
    }
    full as ~int = 42;
    return full;
}
describe(v as ~(~int)) as int {
    return match v {
        inner as ~int => match inner {
            n as int => n,
            ~ => -1,
        },
        ~ => -2,
    };
}
main() {
    fortis_print("{describe(wrap(0))} {describe(wrap(1))} {describe(wrap(2))}");
}
"#;
    let (res, out) = run_vm(src);
    assert_eq!(res, Ok(Ended::Fine));
    assert_eq!(out.stdout, "-2 -1 42\n");
}

#[test]
fn r2_stress_partial_moves_and_undo_blocks() {
    let src = r#"
struct Pair {
    first as int;
    second as List<int>;
}
fail_opt() as ~int {
    xs as List<int> = [];
    return xs.first();
}
step(log as MutRef<List<string>>, fail as bool) as ~int {
    ~{
        log.push("undo-1");
    }
    ~{
        log.push("undo-2");
    }
    p as Pair = Pair { first = 7, second = [10, 20] };
    moved as List<int> = p::second;
    log.push("moved-{p::first}-{moved.len()}");
    if fail {
        return fail_opt();
    }
    return p::first + moved[1];
}
main() {
    log as mut List<string> = [];
    r_ref as MutRef<List<string>> = log.mut_ref();
    r as ~int = step(r_ref, true);
    ok_ref as MutRef<List<string>> = log.mut_ref();
    ok as ~int = step(ok_ref, false);
    fortis_print("{r.or(-1)} {ok.or(-1)} {log.len()}");
    for item in log {
        fortis_print("{item}");
    }
}
"#;
    let (res, out) = run_vm(src);
    assert_eq!(res, Ok(Ended::Fine));
    assert_eq!(
        out.stdout,
        "-1 27 4\nmoved-7-2\nundo-2\nundo-1\nmoved-7-2\n"
    );
}

#[test]
fn cell_implicit_close_propagates_queued_fault_and_drains_live_cells() {
    let post_src = r#"
cell Worker {
    seen as mut int = 0;
    mut state.bad(x as int) {
        state::seen = 10 / x;
    }
    state.noop() as int {
        return state::seen;
    }
}
main() {
    w as Cell<Worker> = create Worker();
    w.post().bad(0);
    w.ask().noop()~;
}
"#;
    let (res, _) = run_vm(post_src);
    assert!(
        matches!(res, Err(Escape::Fault(_))),
        "expected Fault from posted bad(0), got {res:?}"
    );
    assert_eq!(fortis_interp::live_cells(), 0);

    let emit_src = r#"
cell Log {
    seen as mut int = 0;
    mut state.boom(x as int) {
        state::seen = 10 / x;
    }
}
cell Sender {
    log as Addr<Log>;
    make(l as Addr<Log>) as State {
        State { log = l }
    }
    atomic mut state.send_bad() as int {
        emit state::log.boom(0);
        return 1;
    }
}
main() {
    log as Cell<Log> = create Log();
    s as Cell<Sender> = create Sender(&log);
    s.ask().send_bad()~;
}
"#;
    let (res, _) = run_vm(emit_src);
    assert!(
        matches!(res, Err(Escape::Fault(_))),
        "expected Fault from emitted boom(0), got {res:?}"
    );
    assert_eq!(fortis_interp::live_cells(), 0);
}
