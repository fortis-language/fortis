#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::PathBuf;
use std::process::Output;

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("time")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "fortis-transaction-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn cli(command: &str, text: &str) -> Output {
    let dir = workshop();
    let path = dir.join("main.ft");
    std::fs::write(&path, text).unwrap();
    let out = native::cli(command, &path, b"", "0");
    std::fs::remove_dir_all(&dir).ok();
    out
}

fn run_ok(text: &str) -> String {
    let out = cli("run", text);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn native_agrees(text: &str, expected: &str) {
    for level in ["0", "3"] {
        let dir = workshop();
        let path = dir.join("main.ft");
        std::fs::write(&path, text).unwrap();
        let ran = native::cli("native", &path, b"", level);
        std::fs::remove_dir_all(&dir).ok();
        assert!(
            ran.status.success(),
            "-O{level}: {}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout),
            expected,
            "-O{level}"
        );
    }
}

fn refused(text: &str, code: &str) -> String {
    let out = cli("check", text);
    let said = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!out.status.success(), "{said}");
    assert!(said.contains(&format!("error[{code}]")), "{said}");
    said
}

#[test]
fn row_1_tail_and_unit_keep_armed_mutation() {
    let src = r#"
main() {
    xs as mut List<int> = [0];
    r as int = match {
        xs.push~(1);
        if xs.len() == 999 { ~?; }
        10
    } {
        v as int => v,
        ~ => -1,
    };
    line as string = match {
        xs.push~(2);
        if xs.len() == 999 { ~?; }
    } {
        () => "unit {xs.len()}",
        ~ => "fault",
    };
    std::io::print("{r} {line}");
}
"#;
    assert_eq!(run_ok(src), "10 unit 3\n");
    native_agrees(src, "10 unit 3\n");
}

#[test]
fn row_2_named_fault_payload_and_local_restore() {
    let src = r#"
struct Big { s as string; xs as List<int>; n as int; }
struct P { n as mut int; }
get(v as int) as Big ~ Big {
    if v == 1 { return ~Big { s = "err", xs = [9, 8], n = 7 }; }
    return Big { s = "ok", xs = [1], n = 3 };
}
probe(p as MutRef<P>, v as int) as int {
    r as int = match {
        p::n = 1;
        ~{ p::n = 0; }
        get(v)
    } {
        b as Big => b::n + p::n,
        ~b as Big => b::n + p::n + b::s.len() + b::xs.len(),
    };
    return r;
}
main() {
    p as mut P = P { n = 0 };
    v as MutRef<P> = p.mut_ref();
    a as int = probe(v, 0);
    b as int = probe(v, 1);
    std::io::print("{a} {b} {p::n}");
}
"#;
    assert_eq!(run_ok(src), "4 12 0\n");
}

#[test]
fn row_3_local_exit_forms_pick_their_channel() {
    let src = r#"
struct E { n as int; }
pick(fail as bool) as int ~ E {
    if fail { return ~E { n = 7 }; }
    return 3;
}
main() {
    a as int = match {
        v as int = pick(false)?;
        v
    } {
        x as int => x,
        ~e as E => -1,
    };
    b as int = match {
        ~E { n = 8 }?;
    } {
        ~e as E => e::n,
    };
    c as int = match {
        ~?;
    } {
        ~ => 9,
    };
    d as int = match {
        v as int = pick(true)? ~E { n = 5 };
        v
    } {
        x as int => x,
        ~e as E => e::n,
    };
    std::io::print("{a} {b} {c} {d}");
}
"#;
    assert_eq!(run_ok(src), "3 8 9 5\n");
    native_agrees(src, "3 8 9 5\n");
}

#[test]
fn row_4_deep_return_unwinds_innermost_first() {
    let src = r#"
struct E { n as int; }
deep() as int ~ E {
    xs as mut List<int> = [];
    r as int = match {
        xs.push~(1);
        ~{ std::io::print("outer {xs.len()}"); }
        if xs.len() == 999 { ~E { n = 0 }?; }
        a as int = match {
            xs.push~(2);
            ~{ std::io::print("inner {xs.len()}"); }
            if xs.len() == 999 { ~E { n = 0 }?; }
            b as int = match {
                xs.push~(3);
                ~{ std::io::print("inner2 {xs.len()}"); }
                if xs.len() == 999 { ~E { n = 0 }?; }
                return ~E { n = 99 };
            } {
                ~e as E => e::n,
            };
            b
        } {
            v as int => v,
            ~e as E => e::n,
        };
        a
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return r;
}
main() {
    got as int ~ E = deep();
    line as string = match got {
        v as int => "val {v}",
        ~e as E => "err {e::n}",
    };
    std::io::print("{line}");
}
"#;
    assert_eq!(
        run_ok(src),
        "inner2 3\ninner 2\nouter 1\nerr 99\n"
    );
}

#[test]
fn row_5_return_before_registration_keeps_root_mutation() {
    let src = r#"
struct E { n as int; }
f(xs as MutRef<List<int>>, c as bool) as int ~ E {
    xs.push~(1);
    r as int = match {
        if c { return 42; }
        if c { ~E { n = 1 }?; }
        7
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return r;
}
main() {
    xs as mut List<int> = [0];
    v as MutRef<List<int>> = xs.mut_ref();
    got as int ~ E = f(v, true);
    line as string = match got {
        n as int => "{n} len {xs.len()}",
        ~e as E => "err {e::n}",
    };
    std::io::print("{line}");
}
"#;
    assert_eq!(run_ok(src), "42 len 2\n");
}

#[test]
fn row_6_armed_successful_returns_report_e5023() {
    let undo = refused(
        r#"
struct P { n as mut int; }
f() as int {
    p as mut P = P { n = 0 };
    r as int = match {
        p::n = 1;
        ~{ p::n = 0; }
        if p::n == 999 { ~?; }
        if p::n == 1 { return 5; }
        1
    } {
        v as int => v,
        ~ => 0,
    };
    return r;
}
main() { std::io::print("{f()}"); }
"#,
        "E5023",
    );
    assert!(undo.contains("return 5;"), "{undo}");
    let push = refused(
        r#"
f() as int {
    xs as mut List<int> = [];
    r as int = match {
        xs.push~(1);
        if xs.len() == 999 { ~?; }
        if xs.len() == 1 { return 5; }
        1
    } {
        v as int => v,
        ~ => 0,
    };
    return r;
}
main() { std::io::print("{f()}"); }
"#,
        "E5023",
    );
    assert!(push.contains("return 5;"), "{push}");
    let put = refused(
        r#"
f() as int {
    m as mut Map<int, int> = Map();
    r as int = match {
        m.put~(1, 2);
        if m.len() == 999 { ~?; }
        if m.len() == 1 { return 5; }
        1
    } {
        v as int => v,
        ~ => 0,
    };
    return r;
}
main() { std::io::print("{f()}"); }
"#,
        "E5023",
    );
    assert!(put.contains("return 5;"), "{put}");
}

#[test]
fn row_7_unit_return_before_arm_and_after_arm() {
    let ok = r#"
struct E { n as int; }
probe(c as bool, fail as bool) as () ~ E {
    line as string = match {
        if c { return; }
        if fail { ~?; }
        "ok"
    } {
        v as string => v,
        ~ => "fault",
    };
    std::io::print("{line}");
    return ~E { n = 1 };
}
main() {
    got as () ~ E = probe(true, false);
    line as string = match got {
        () => "unit",
        ~e as E => "{e::n}",
    };
    std::io::print("{line}");
}
"#;
    assert_eq!(run_ok(ok), "unit\n");
    refused(
        r#"
struct E { n as int; }
struct P { n as mut int; }
probe(p as MutRef<P>, c as bool) as () ~ E {
    line as string = match {
        p::n = 1;
        ~{ p::n = 0; }
        if c { return; }
        if p::n == 999 { ~?; }
        "ok"
    } {
        v as string => v,
        ~ => "fault",
    };
    std::io::print("{line}");
    return ~E { n = 1 };
}
main() {
    p as mut P = P { n = 0 };
    v as MutRef<P> = p.mut_ref();
    _got as () ~ E = probe(v, true);
}
"#,
        "E5023",
    );
}

#[test]
fn row_8_break_and_continue_before_arm_reset_frame() {
    let src = r#"
probe_break(xs as MutRef<List<int>>) as int {
    total as mut int = 0;
    for i in 0..3 {
        r as int = match {
            if i == 1 { break; }
            if i == 9 { ~?; }
            xs.push~(i);
            i
        } {
            v as int => v,
            ~ => 0,
        };
        total += r + 1;
    }
    return total;
}
probe_continue(xs as MutRef<List<int>>) as int {
    total as mut int = 0;
    for i in 0..3 {
        r as int = match {
            if i == 1 { continue; }
            if i == 9 { ~?; }
            xs.push~(i);
            i
        } {
            v as int => v,
            ~ => 0,
        };
        total += r;
    }
    return total;
}
main() {
    a as mut List<int> = [0];
    va as MutRef<List<int>> = a.mut_ref();
    ta as int = probe_break(va);
    b as mut List<int> = [0];
    vb as MutRef<List<int>> = b.mut_ref();
    tb as int = probe_continue(vb);
    std::io::print("{ta} {a.len()} {tb} {b.len()}");
}
"#;
    assert_eq!(run_ok(src), "1 2 2 3\n");
    native_agrees(src, "1 2 2 3\n");
}

#[test]
fn row_9_outward_jumps_and_inner_jumps() {
    let src = r#"
f() as int {
    xs as mut List<int> = [];
    for i in 0..2 {
        r as int = match {
            xs.push~(i);
            if i == 9 { ~?; }
            if i == 0 { break; }
            i
        } {
            v as int => v,
            ~ => 0,
        };
        if r == 99 { return 0; }
    }
    return 0;
}
main() { std::io::print("{f()}"); }
"#;
    refused(src, "E5023");
    let ok = r#"
probe() as int {
    xs as mut List<int> = [0];
    total as mut int = 0;
    iterations as mut int = 0;
    r as int = match {
        xs.push~(1);
        if xs.len() == 999 { ~?; }
        for i in 0..3 {
            iterations += 1;
            v as int = match {
                if i == 9 { ~?; }
                w as int = match {
                    if i == 9 { ~?; }
                    z as int = match {
                        if i == 9 { ~?; }
                        if i == 0 { continue; }
                        if i == 2 { break; }
                        i + 10
                    } {
                        q as int => q,
                        ~ => 0,
                    };
                    z + 1
                } {
                    q as int => q,
                    ~ => 0,
                };
                w
            } {
                q as int => q,
                ~ => 0,
            };
            total += v;
        }
        7
    } {
        v as int => v,
        ~ => 0,
    };
    std::io::print("{r} {total} {iterations}");
    return r;
}
main() { probe(); }
"#;
    assert_eq!(run_ok(ok), "7 12 3\n");
}

#[test]
fn atomic_protected_pair_and_forbidden_sites() {
    let ok = r#"
struct E { n as int; }
struct Pair { a as mut int; }
cell C {
    pair as mut Pair;
    xs as mut List<int> = [];
    make() as State { State { pair = Pair { a = 0 }, xs = [] } }
    atomic mut state.run(fail as bool) as int ~ E {
        v as int = match {
            state::pair::a = 5;
            ~{ state::pair::a = 0; }
            state::xs.push~(9);
            if fail { ~E { n = 4 }?; }
            5
        } {
            v as int => v,
            ~e as E => e::n,
        };
        if fail { return v; }
        return v + state::pair::a;
    }
    state.get_a() as int { return state::pair::a; }
    state.get_xs() as int { return state::xs.len(); }
}
main() {
    c as Cell<C> = create C();
    r1 as int ~ E = c.ask().run(true);
    n1 as int = match r1 { v as int => v, ~e as E => e::n };
    r2 as int ~ E = c.ask().run(false);
    n2 as int = match r2 { v as int => v, ~e as E => e::n };
    std::io::print("{n1} {c.ask().get_a()} {c.ask().get_xs()} {n2}");
}
"#;
    assert_eq!(run_ok(ok), "4 5 1 10\n");
    native_agrees(ok, "4 5 1 10\n");
    refused(
        r#"
struct E { n as int; }
cell C {
    n as mut int = 0;
    make() as State { State { n = 0 } }
    atomic mut state.bad() as int ~ E {
        v as int = match {
            state::n = 1;
            if state::n == 999 { ~E { n = 1 }?; }
            5
        } {
            v as int => v,
            ~e as E => e::n,
        };
        return v;
    }
}
main() {
    c as Cell<C> = create C();
    _r as int ~ E = c.ask().bad();
}
"#,
        "E6007",
    );
}

#[test]
fn review_v2_move_after_rollback_is_rejected() {
    let eat = r#"
struct E { n as int; }
sh(r as int ~ E) as string {
    return match r { v as int => "v {v}", ~e as E => "e {e::n}", };
}
eat(xs as List<int>) as int { return xs.len(); }
f() as int ~ E {
    xs as mut List<int> = [1];
    xs.push~(2);
    n as int = eat(xs);
    return ~E { n = n };
}
main() { _r as int ~ E = f(); }
"#;
    refused(eat, "E5001");
    let alias = r#"
struct E { n as int; }
f() as int ~ E {
    xs as mut List<int> = [1];
    xs.push~(2);
    ys as List<int> = xs;
    return ~E { n = ys.len() };
}
main() { _r as int ~ E = f(); }
"#;
    refused(alias, "E5001");
    let map = r#"
struct E { n as int; }
f() as int ~ E {
    m as mut Map<int, int> = Map();
    m.put~(1, 2);
    ys as Map<int, int> = m;
    return ~E { n = ys.len() };
}
main() { _r as int ~ E = f(); }
"#;
    refused(map, "E5001");
    let field = r#"
struct E { n as int; }
struct P { xs as mut List<int>; }
f() as int ~ E {
    p as mut P = P { xs = [1] };
    p::xs.push~(2);
    q as P = p;
    return ~E { n = q::xs.len() };
}
main() { _r as int ~ E = f(); }
"#;
    refused(field, "E5001");
    let compensation = r#"
struct E { n as int; }
eat(xs as List<int>) as int { return xs.len(); }
f() as int ~ E {
    xs as mut List<int> = [1];
    xs.push~(2);
    ~{ eat(xs); }
    return ~E { n = 1 };
}
main() { _r as int ~ E = f(); }
"#;
    refused(compensation, "E5001");
    let loop_move = r#"
struct E { n as int; }
f() as int ~ E {
    xs as mut List<int> = [1];
    out as mut List<List<int>> = [];
    for i in 0..2 {
        xs.push~(i);
        out.push(xs);
    }
    return ~E { n = 1 };
}
main() { _r as int ~ E = f(); }
"#;
    refused(loop_move, "E5001");
    let inner = r#"
struct E { n as int; }
f() as int ~ E {
    xs as mut List<int> = [1];
    xs.push~(2);
    r as int = match {
        b as List<int> = xs;
        if xs.len() == 99 { ~E { n = 0 }?; }
        1
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = r };
}
main() { _r as int ~ E = f(); }
"#;
    refused(inner, "E5001");
    let outer_moved = r#"
struct E { n as int; }
eat(xs as List<int>) as int { return xs.len(); }
f() as int ~ E {
    xs as mut List<int> = [1];
    xs.push~(2);
    r as int = match {
        if xs.len() == 99 {
            n as int = eat(xs);
        }
        if xs.len() == 98 { ~E { n = 0 }?; }
        1
    } {
        v as int => v,
        ~e as E => e::n,
    };
    return ~E { n = r };
}
main() { _r as int ~ E = f(); }
"#;
    refused(outer_moved, "E5001");
}

#[test]
fn review_v2_put_then_push_unwinds_chronologically() {
    let src = r#"
struct E { n as int; }
f(m as MutRef<Map<int, List<string>>>) as int ~ E {
    m.put~(1, []);
    m[1].push~("n5");
    return ~E { n = 1 };
}
g(m as MutRef<Map<int, List<int>>>) as int ~ E {
    m.put~(1, [1, 2, 3, 4]);
    m[1].push~(5);
    return ~E { n = 2 };
}
main() {
    m as mut Map<int, List<string>> = Map();
    m.put(1, ["a1", "b1"]);
    v as MutRef<Map<int, List<string>>> = m.mut_ref();
    r1 as int ~ E = f(v);
    n1 as int = match r1 { x as int => x, ~e as E => e::n, };
    std::io::print("{n1} {m}");
    n as mut Map<int, List<int>> = Map();
    w as MutRef<Map<int, List<int>>> = n.mut_ref();
    r2 as int ~ E = g(w);
    n2 as int = match r2 { x as int => x, ~e as E => e::n, };
    std::io::print("{n2} {n}");
}
"#;
    assert_eq!(
        run_ok(src),
        "1 Map { 1 = [\"a1\", \"b1\"] }\n2 Map {}\n"
    );
}

#[test]
fn review_v2_loop_and_equal_index_rules() {
    let pre = "struct E { n as int; }\n";
    let loop_cases = [
        r#"
f(xs as MutRef<List<List<int>>>) as int ~ E {
    for i in 0..3 {
        k as int = i;
        xs[k].push~(i);
    }
    return ~E { n = 1 };
}
main() {
    xs as mut List<List<int>> = [[1], [2], [3]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v);
}
"#,
        r#"
f(xs as MutRef<List<List<int>>>) as int ~ E {
    for i in 0..3 {
        k as int = i;
        q as MutRef<List<int>> = xs[k].mut_ref();
        q.push~(i);
    }
    return ~E { n = 1 };
}
main() {
    xs as mut List<List<int>> = [[1], [2], [3]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v);
}
"#,
        r#"
f(xs as MutRef<List<List<int>>>) as int ~ E {
    for q in xs { q.push~(9); }
    return ~E { n = 1 };
}
main() {
    xs as mut List<List<int>> = [[1], [2], [3]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v);
}
"#,
        r#"
struct S { xs as mut List<int>; }
f(ss as MutRef<List<S>>) as int ~ E {
    for s in ss { s::xs.push~(9); }
    return ~E { n = 1 };
}
main() {
    ss as mut List<S> = [S { xs = [1] }];
    v as MutRef<List<S>> = ss.mut_ref();
    _r as int ~ E = f(v);
}
"#,
        r#"
struct S { xs as mut List<int>; }
f(xs as MutRef<List<S>>) as int ~ E {
    r as int = match {
        for s in xs {
            v as int = match s {
                S { xs } => { xs.push~(9); 1 },
            };
            if v == 9 { ~?; }
        }
        1
    } {
        v as int => v,
        ~ => 0,
    };
    return ~E { n = r };
}
main() {
    xs as mut List<S> = [S { xs = [1] }];
    v as MutRef<List<S>> = xs.mut_ref();
    _r as int ~ E = f(v);
}
"#,
    ];
    for case in loop_cases {
        refused(&format!("{pre}{case}"), "E5025");
    }
    let fresh = r#"
f() as int ~ E {
    for i in 0..3 {
        xs as mut List<int> = [];
        xs.push(100 + i);
        xs.push~(i);
    }
    return ~E { n = 1 };
}
main() {
    r as int ~ E = f();
    n as int = match r { x as int => x, ~e as E => e::n, };
    std::io::print("{n}");
}
"#;
    assert_eq!(run_ok(&format!("{pre}{fresh}")), "1\n");
    let index_cases = [
        r#"
f(ms as MutRef<List<Map<int, int>>>, i as int, j as int) as int ~ E {
    ms[i].put~(1, 10);
    ms[j].put(3, 30);
    return ~E { n = 9 };
}
main() {
    ms as mut List<Map<int, int>> = [Map(), Map()];
    v as MutRef<List<Map<int, int>>> = ms.mut_ref();
    _r as int ~ E = f(v, 0, 0);
}
"#,
        r#"
f(xs as MutRef<List<List<int>>>, i as int, j as int) as int ~ E {
    xs[i].push~(5);
    xs[j].push(6);
    return ~E { n = 9 };
}
main() {
    xs as mut List<List<int>> = [[1], [2]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v, 0, 0);
}
"#,
        r#"
f(ms as MutRef<List<Map<int, int>>>, i as int, j as int) as int ~ E {
    r as int = match {
        ms[i].put~(1, 10);
        a as int = match {
            ms[j].put~(2, 20);
            if a == 9 { ~?; }
            1
        } {
            x as int => x,
            ~ => 0,
        };
        1
    } {
        v as int => v,
        ~ => 0,
    };
    return ~E { n = r };
}
main() {
    ms as mut List<Map<int, int>> = [Map(), Map()];
    v as MutRef<List<Map<int, int>>> = ms.mut_ref();
    _r as int ~ E = f(v, 0, 1);
}
"#,
        r#"
f(xs as MutRef<List<List<int>>>) as int ~ E {
    xs[00].push~(5);
    xs[0].push(6);
    return ~E { n = 9 };
}
main() {
    xs as mut List<List<int>> = [[1], [2]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v);
}
"#,
    ];
    for case in index_cases {
        refused(&format!("{pre}{case}"), "E5024");
    }
    let once = r#"
struct E { n as int; }
idx(k as int) as int { std::io::print("idx {k}"); return k; }
f(xs as MutRef<List<List<int>>>) as int ~ E {
    xs[idx(0)].push~(5);
    return ~E { n = 1 };
}
g(xs as MutRef<List<List<int>>>, q as MutRef<List<int>>) as int ~ E {
    xs[q.pop().or(0)].push~(5);
    return ~E { n = 2 };
}
main() {
    xs as mut List<List<int>> = [[1], [2], [3]];
    vx as MutRef<List<List<int>>> = xs.mut_ref();
    r1 as int ~ E = f(vx);
    n1 as int = match r1 { x as int => x, ~e as E => e::n, };
    std::io::print("{n1} {xs}");
    ys as mut List<List<int>> = [[1], [2], [3]];
    q as mut List<int> = [0, 1, 2];
    vy as MutRef<List<List<int>>> = ys.mut_ref();
    vq as MutRef<List<int>> = q.mut_ref();
    r2 as int ~ E = g(vy, vq);
    n2 as int = match r2 { x as int => x, ~e as E => e::n, };
    std::io::print("{n2} {ys} q {q}");
}
"#;
    assert_eq!(
        run_ok(once),
        "idx 0\n1 [[1], [2], [3]]\n2 [[1], [2], [3]] q [0, 1]\n"
    );
}

#[test]
fn review_v2_alias_loop_and_atomic_rules() {
    let alias = r#"
struct E { n as int; }
struct S { xs as mut List<int>; }
f(xs as MutRef<List<List<int>>>) as int ~ E {
    xs[0].push~(1);
    for q in xs { q.push(5); }
    return ~E { n = 1 };
}
g(s as MutRef<S>) as int ~ E {
    s::xs.push~(5);
    r as int = match s {
        S { xs } => { xs.push(9); 1 },
    };
    return ~E { n = r };
}
main() {
    xs as mut List<List<int>> = [[1], [2]];
    v as MutRef<List<List<int>>> = xs.mut_ref();
    _r as int ~ E = f(v);
    s as mut S = S { xs = [1] };
    w as MutRef<S> = s.mut_ref();
    _q as int ~ E = g(w);
}
"#;
    let said = refused(alias, "E5024");
    assert!(said.contains("error[E5024]"));
    let atomic = r#"
struct E { n as int; }
struct P { a as mut int; }
struct S2 { ys as mut List<int>; }
cell C {
    ps as mut List<P> = [P { a = 0 }];
    rows as mut List<List<int>> = [[0], [0]];
    s2 as mut S2 = S2 { ys = [0] };
    make() as State {
        State {
            ps = [P { a = 0 }],
            rows = [[0], [0]],
            s2 = S2 { ys = [0] },
        }
    }
    atomic mut state.a1() as int ~ E {
        q as MutRef<List<P>> = state::ps.mut_ref();
        v as int = match {
            for p in q { p::a = 50; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.a2() as int ~ E {
        v as int = match {
            for p in state::rows { p.push(50); }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.a3() as int ~ E {
        v as int = match {
            for p in state::rows { p[0] = 50; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.a4() as int ~ E {
        v as int = match {
            for p in state::rows { p.push~(50); }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.a5() as int ~ E {
        q as MutRef<S2> = state::s2.mut_ref();
        v as int = match {
            out as int = match q { S2 { ys } => { ys.push(50); 1 }, };
            if out == 9 { ~E { n = 0 }?; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.a6() as int ~ E {
        shadow i0 as mut int = 0;
        v as int = match {
            state::rows[i0] = [50];
            ~{ state::rows[i0] = [1]; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
}
main() {
    c as Cell<C> = create C();
    _r as int ~ E = c.ask().a1();
}
"#;
    refused(atomic, "E6007");
    let positive = r#"
struct E { n as int; }
cell C {
    xs as mut List<int> = [0, 0, 0];
    make() as State { State { xs = [0, 0, 0] } }
    atomic mut state.good(i as int, fail as bool) as int ~ E {
        k as int = i;
        v as int = match {
            state::xs[k] = 50;
            ~{ state::xs[k] = 1; }
            if fail { ~E { n = 1 }?; }
            5
        } { v as int => v, ~e as E => e::n, };
        return v;
    }
}
main() {
    c as Cell<C> = create C();
    r as int ~ E = c.ask().good(0, false);
    n as int = match r { v as int => v, ~e as E => e::n, };
    std::io::print("{n}");
}
"#;
    assert_eq!(run_ok(positive), "5\n");
}

#[test]
fn review_v2_inner_epoch_and_owned_value() {
    let pre = "struct E { n as int; }\n";
    let epoch = r#"
f(xs as MutRef<List<List<int>>>, i0 as int) as int ~ E {
    xs[0].push~(1);
    ~{ std::io::print("undo {xs[0].len()}"); }
    r as int = match {
        xs[i0].push~(2);
        if i0 == 9 { ~?; }
        1
    } { v as int => v, ~ => 0, };
    return ~E { n = r };
}
main() {
    a as mut List<List<int>> = [[7], [7]];
    va as MutRef<List<List<int>>> = a.mut_ref();
    r1 as int ~ E = f(va, 0);
    n1 as int = match r1 { x as int => x, ~e as E => e::n, };
    std::io::print("{n1} {a}");
    b as mut List<List<int>> = [[7], [7]];
    vb as MutRef<List<List<int>>> = b.mut_ref();
    r2 as int ~ E = f(vb, 0);
    n2 as int = match r2 { x as int => x, ~e as E => e::n, };
    std::io::print("{n2} {b}");
}
"#;
    assert_eq!(
        run_ok(&format!("{pre}{epoch}")),
        "undo 2\n1 [[7], [7]]\nundo 2\n1 [[7], [7]]\n"
    );
    let owned = r#"
struct E { n as int; }
probe(fail as bool) as List<int> {
    r as List<int> = match {
        x as List<int> = [1];
        if fail { ~E { n = 7 }?; }
        x
    } {
        v as List<int> => v,
        ~e as E => [e::n],
    };
    return r;
}
word(fail as bool) as string {
    r as string = match {
        x as string = "hi";
        if fail { ~E { n = 7 }?; }
        x
    } {
        v as string => v,
        ~e as E => "e {e::n}",
    };
    return r;
}
main() {
    std::io::print("{probe(false)} {probe(true)}");
    std::io::print("{word(false)} {word(true)}");
}
"#;
    assert_eq!(run_ok(owned), "[1] [7]\nhi e 7\n");
    native_agrees(owned, "[1] [7]\nhi e 7\n");
}

#[test]
fn review_v2_atomic_map_keys() {
    let cell = r#"
struct E { n as int; }
cell C {
    m as mut Map<int, int> = Map();
    make() as State { State { m = Map() } }
    atomic mut state.good() as int ~ E {
        v as int = match {
            state::m.put(3, 4);
            ~{ state::m.remove(3)~; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.bad() as int ~ E {
        v as int = match {
            state::m.put(3, 4);
            ~{ state::m.remove(9)~; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.bad_key() as int ~ E {
        k as mut int = 3;
        v as int = match {
            state::m.put(k, 4);
            ~{ state::m.remove(k)~; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
    atomic mut state.bad_expr() as int ~ E {
        k as int = 3;
        v as int = match {
            state::m.put(k + 1, 4);
            ~{ state::m.remove(k + 2)~; }
            ~E { n = 1 }?;
        } { ~e as E => e::n, };
        return v;
    }
}
main() { c as Cell<C> = create C(); _r as int ~ E = c.ask().good(); }
"#;
    refused(cell, "E6007");
}

#[test]
fn review_v3_regressions() {
    let n1 = include_str!(
        "../../../probes/transaction/77_n1_alias_branch_rollback.ft"
    );
    let n1_out = "f false 1 [1]\nf true 1 [1]\ng false 1 [1]\n\
g true 1 [1]\nh false 3 [1]\nh true 3 [2]\nd false 4 [3]\n\
d true 4 [4]\nk false 2 [1]\nk true 2 [1]\n";
    assert_eq!(run_ok(n1), n1_out);
    native_agrees(n1, n1_out);

    let n2 = include_str!(
        "../../../probes/transaction/78_n2_mutation_order_rollback.ft"
    );
    let n2_out = "map1 false 1 Map { 1 = [\"a1\", \"b1\"] }\n\
map1 true 1 Map { 1 = [\"a1\", \"b1\"] }\n\
map1 absent false 1 Map {}\n\
map2 1 Map { 1 = [\"a1\", \"b1\"], 2 = [\"c2\", \"y\"] }\n\
obs 1\nmap3 false 0 Map { 1 = [\"a1\", \"b1\"] }\n\
obs 1\nmap3 true 0 Map { 1 = [\"a1\", \"b1\"] }\n\
list1 false 1 [[1, 2]]\nlist1 true 1 [[1, 2], [3]]\n\
UNARMED 0\nepochs false 2 []\nUNARMED 1\nepochs true 2 []\n";
    assert_eq!(run_ok(n2), n2_out);
    native_agrees(n2, n2_out);

    let loops = include_str!(
        "../../../probes/transaction/79_n2_loop_local_rollback.ft"
    );
    assert_eq!(
        run_ok(loops),
        "loop1 1 [[1]]\nloop_local_list 1\nloop_local_map 1\n"
    );

    let accepted = include_str!(
        "../../../probes/transaction/84_n3_match_block_in_loop_ok.ft"
    );
    assert_eq!(run_ok(accepted), "0 [[1], [2], [3]]\n");

    let n4 = include_str!(
        "../../../probes/transaction/85_n4_put_order_rollback.ft"
    );
    let n4_out = "idx 0\nidx 3\nidx 4\norder 1 [Map {}, Map {}]\n\
ok 7 p 1 [Map { 1 = 5 }, Map {}]\n\
fail 2 p 1 [Map {}, Map {}]\n";
    assert_eq!(run_ok(n4), n4_out);
    native_agrees(n4, n4_out);

    for (src, code) in [
        (
            include_str!(
                "../../../probes/transaction/80_n3_nested_for_fail.ft"
            ),
            "E5025",
        ),
        (
            include_str!(
                "../../../probes/transaction/81_n3_nested_while_fail.ft"
            ),
            "E5025",
        ),
        (
            include_str!(
                "../../../probes/transaction/82_n3_alias_inner_loop_fail.ft"
            ),
            "E5025",
        ),
        (
            include_str!(
                "../../../probes/transaction/83_n3_atomic_nested_loop_fail.ft"
            ),
            "E5025",
        ),
        (
            include_str!(
                "../../../probes/transaction/86_atomic_conditional_restore_fail.ft"
            ),
            "E6007",
        ),
    ] {
        refused(src, code);
    }
}

#[test]
fn cell_handlers_and_ask_answer_shapes() {
    let ok = r#"
struct E { n as int; }
cell C {
    xs as mut List<int> = [];
    make() as State { State { xs = [] } }
    mut state.one() as int ~ E {
        state::xs.push~(1);
        ~{ std::io::print("undo {state::xs.len()}"); }
        return ~E { n = 1 };
    }
    mut state.two() as int ~ E {
        state::xs.push~(2);
        return state::xs.len();
    }
    mut state.three() as int {
        state::xs.push(3);
        return state::xs.len();
    }
}
main() {
    c as Cell<C> = create C();
    r as int ~ E = c.ask().one();
    line as string = match r { v as int => "val {v}", ~e as E => "err {e::n}" };
    std::io::print("{line}");
    t as int ~ E = c.ask().two();
    nt as int = match t { v as int => v, ~e as E => -e::n };
    std::io::print("two {nt}");
    std::io::print("three {c.ask().three()}");
}
"#;
    assert_eq!(run_ok(ok), "undo 1\nerr 1\ntwo 1\nthree 2\n");
    native_agrees(ok, "undo 1\nerr 1\ntwo 1\nthree 2\n");
    refused(
        r#"
struct E { n as int; }
cell W {
    make() as State { State {} }
    state.value() as int ~ E { return ~E { n = 1 }; }
}
main() {
    w as Cell<W> = create W();
    w.post().value();
}
"#,
        "E6010",
    );
}

#[test]
fn review_v4_segment_keyed_rollback_slots() {
    let loss = include_str!(
        "../../../probes/transaction/87_loss_own_slot.ft"
    );
    let loss_out = "obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
f false 1 Map { 1 = [\"a1\", \"b1\"] }\n\
obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
f true 1 Map { 1 = [\"a1\", \"b1\"] }\n\
obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
g false -1 Map { 1 = [\"a1\", \"b1\"] }\n\
obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
g true -1 Map { 1 = [\"a1\", \"b1\"] }\n";
    assert_eq!(run_ok(loss), loss_out);
    native_agrees(loss, loss_out);

    let nested = include_str!(
        "../../../probes/transaction/88_nested_only.ft"
    );
    let nested_out = "obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
nested false 1 Map { 1 = [\"a1\", \"b1\"] }\n\
obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
nested true 1 Map { 1 = [\"a1\", \"b1\"] }\n";
    assert_eq!(run_ok(nested), nested_out);
    native_agrees(nested, nested_out);

    let rollback = include_str!(
        "../../../probes/transaction/89_inner_rollback.ft"
    );
    let rollback_out = "obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
inner false 0 Map { 1 = [\"a1\", \"b1\"] }\n\
obs Map { 1 = [\"a1\", \"b1\", \"o\"] }\n\
inner true 0 Map { 1 = [\"a1\", \"b1\"] }\n";
    assert_eq!(run_ok(rollback), rollback_out);
    native_agrees(rollback, rollback_out);

    let seen = include_str!(
        "../../../probes/transaction/90_seen_observer.ft"
    );
    let seen_out = "seen false 1 Map { 1 = [1] } [2]\n\
seen true 1 Map { 1 = [1] } [2]\n";
    assert_eq!(run_ok(seen), seen_out);
    native_agrees(seen, seen_out);

    let lists = include_str!(
        "../../../probes/transaction/91_list_of_lists_segment.ft"
    );
    let lists_out = "obs [[7], [8, 1]]\n\
ll false 2 [[7], [8]]\n\
obs [[7], [8, 1]]\n\
ll true 2 [[7], [8]]\n";
    assert_eq!(run_ok(lists), lists_out);
    native_agrees(lists, lists_out);
}
