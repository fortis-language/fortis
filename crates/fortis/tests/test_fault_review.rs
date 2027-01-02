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
        "fortis-review-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn check(text: &str) -> Output {
    let dir = workshop();
    let path = dir.join("main.ft");
    std::fs::write(&path, text).unwrap();
    let out = native::cli("check", &path, b"", "");
    std::fs::remove_dir_all(&dir).ok();
    out
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    )
}

fn both_native(text: &str) -> Vec<Output> {
    let dir = workshop();
    let path = dir.join("main.ft");
    std::fs::write(&path, text).unwrap();
    let mut out = Vec::new();
    for level in ["0", "3"] {
        let ran = native::cli("native", &path, b"", level);
        out.push(ran);
    }
    std::fs::remove_dir_all(&dir).ok();
    out
}

#[test]
fn fallible_layout_keeps_later_records_aligned_three_ways() {
    let src = r#"
struct Bag { n as int; }
struct Has { r as int ~ Bag; }
struct Pt { x as int; y as int; z as int; }
entity Node { v as int; next as ~Node; }
show(a as Pt, b as Pt) as int { return a::x + b::y + b::z; }
v_of(n as Node) as int { return n::v; }
main() {
    h as Has = Has { r = ~Bag { n = 1 } };
    p as Pt = Pt { x = 1, y = 2, z = 3 };
    q as Pt = Pt { x = 4, y = 5, z = 6 };
    n as Node = Node { v = 5, next~ };
    std::io::print("{show(p, q)}");
    std::io::print("{h::r.or(8)}");
    std::io::print("{v_of(n)}");
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{out:?}");
    for ran in both_native(src) {
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "12\n8\n5\n");
    }
}

#[test]
fn named_match_through_reference_reads_values_three_ways() {
    let src = r#"
struct Bag { s as string; }
value(r as Ref<int ~ Bag>) as int {
    return match r {
        v as int => v,
        ~b as Bag => b::s.len(),
    };
}
main() {
    x as int ~ Bag = 4;
    view as Ref<int ~ Bag> = x.ref();
    std::io::print("{value(view)}");
    y as int ~ Bag = ~Bag { s = "abc" };
    fail as Ref<int ~ Bag> = y.ref();
    std::io::print("{value(fail)}");
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{out:?}");
    for ran in both_native(src) {
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "4\n3\n");
    }
}

#[test]
fn named_match_through_reference_does_not_copy_under_no_alloc() {
    let src = r#"
struct Bag { s as string; }
len_of(r as Ref<int ~ Bag>) as int (no_alloc) {
    return match r {
        ~Bag { s } => s.len(),
        v as int => v,
    };
}
main() {
    x as int ~ Bag = ~Bag { s = "hi" };
    view as Ref<int ~ Bag> = x.ref();
    std::io::print("{len_of(view)}");
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{out:?}");
    let dir = workshop();
    let path = dir.join("main.ft");
    std::fs::write(&path, src).unwrap();
    let llvm = native::cli("llvm", &path, b"", "");
    std::fs::remove_dir_all(&dir).ok();
    assert!(llvm.status.success(), "{llvm:?}");
    let ll = String::from_utf8_lossy(&llvm.stdout);
    assert!(!ll.contains("text_copy"), "hidden copy in {ll}");
    for ran in both_native(src) {
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "2\n");
    }
}

#[test]
fn named_match_through_mut_ref_checks_borrows() {
    let src = r#"
struct Bag { s as string; xs as List<int>; }
edit(r as MutRef<int ~ Bag>) as int {
    return match r {
        ~Bag { s, xs } => { r = 5; std::io::print("{s}"); xs.len() },
        v as int => v,
    };
}
main() { }
"#;
    let out = check(src);
    assert!(!out.status.success());
    assert!(text(&out).contains("error[E5020]"), "{:?}", text(&out));
}

#[test]
fn moving_a_named_payload_from_behind_a_reference_is_a_clean_error() {
    for body in ["return ~b;", "return ~(b);", "return b;"] {
        let src = format!(
            r#"
struct Bag {{ s as string; }}
take(r as Ref<int ~ Bag>) as int ~ Bag {{
    return match r {{
        v as int => v,
        ~b as Bag => {{ {body} }},
    }};
}}
main() {{ }}
"#
        );
        let out = check(&src);
        assert!(!out.status.success(), "{body}: {out:?}");
        let said = text(&out);
        assert!(
            said.contains("error[E4001]") || said.contains("error[E5018]"),
            "{body}: {said}"
        );
        assert!(!said.contains("I1004"), "{body}: {said}");
    }
}

#[test]
fn or_stop_with_computed_message_keeps_named_cause_three_ways() {
    let sources = [
        r#"
struct Short { missing as int; }
make(k as int) as string ~ Short {
    if k > 0 { return ~Short { missing = k }; }
    return "ok";
}
main() {
    k as int = 1;
    x as string = make(k).or_stop("bad {k}");
    std::io::print("{x}");
}
"#,
        r#"
struct Short { missing as int; }
make(k as int) as int ~ Short {
    if k > 0 { return ~Short { missing = k }; }
    return 4;
}
main() {
    k as int = 1;
    r as int ~ Short = make(k).or_stop("bad {k}");
    std::io::print("{r.or(0)}");
}
"#,
    ];
    for src in sources {
        let mut outputs = both_native(src);
        outputs.push({
            let dir = workshop();
            let path = dir.join("main.ft");
            std::fs::write(&path, src).unwrap();
            let out = native::cli("run", &path, b"", "");
            std::fs::remove_dir_all(&dir).ok();
            out
        });
        for out in &outputs {
            assert_eq!(out.status.code(), Some(101), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            let said = String::from_utf8_lossy(&out.stderr);
            assert!(said.contains("bad 1"), "{said}");
            assert!(said.contains("absent because: Short"), "{said}");
        }
    }
}

#[test]
fn try_without_a_fault_channel_rejects_a_field_with_named_faults() {
    let src = r#"
struct A { n as int; }
struct P { v as int ~ A; }
main() {
    xs as List<P> = [];
    p as ~P = xs.at(0);
    shown as int = match p?::v { v as int => v, ~a as A => a::n };
    std::io::print("{shown}");
}
"#;
    let out = check(src);
    assert!(!out.status.success());
    let said = text(&out);
    assert!(said.contains("error[E4006]"), "{said}");
    assert_eq!(said.matches("error[E4006]").count(), 1, "{said}");
}

#[test]
fn try_exit_passes_named_and_unnamed_faults_from_a_field() {
    let src = r#"
struct A { n as int; }
struct P { v as int ~ A; }
none() as ~P { return ~; }
project(p as ~P) as int ~ A | ~ { return p?::v; }
describe(r as int ~ A | ~) as int {
    return match r {
        v as int => v,
        ~a as A => a::n,
        ~ => -1,
    };
}
main() {
    a as int ~ A | ~ = project(P { v = 5 });
    b as int ~ A | ~ = project(P { v = ~A { n = 7 } });
    c as int ~ A | ~ = project(none());
    std::io::print("{describe(a)}");
    std::io::print("{describe(b)}");
    std::io::print("{describe(c)}");
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{:?}", text(&out));
    for ran in both_native(src) {
        assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "5\n7\n-1\n");
    }
}

#[test]
fn ensures_with_merged_parameterized_faults_is_sound() {
    let bad = r#"
struct Bad<T> {}
f<T, U>() out as () ~ Bad<T> | Bad<U>
    ensures match out {
        () => true,
        ~a as Bad<T> => false,
        ~b as Bad<U> => true,
    }
{
    return ~Bad::<U> {};
}
main() { f::<int, int>()~; }
"#;
    let out = check(bad);
    assert!(!out.status.success());
    assert!(text(&out).contains("error[E6021]"), "{:?}", text(&out));
    let good = bad.replace("~a as Bad<T> => false", "~a as Bad<T> => true");
    let out = check(&good);
    assert!(out.status.success(), "{:?}", text(&out));
}

#[test]
fn a_type_growing_into_itself_is_refused() {
    for src in [
        "entity N<T> { next as ~N<List<T>>; } f(x as N<int>) {} main() {}",
        "struct N<T> { next as List<N<List<T>>>; } f(x as N<int>) {} main() {}",
    ] {
        let out = check(src);
        assert!(!out.status.success(), "{src}");
        assert!(text(&out).contains("error[E4043]"), "{:?}", text(&out));
    }
}

#[test]
fn atomic_restores_state_in_a_thousand_faulting_steps_without_leaks() {
    let src = r#"
struct Bomb { s as string; }
cell Counter {
    n as mut int = 0;
    make(start as int) as State { State { n = start } }
    atomic mut state.step() as int ~ Bomb {
        old as int = state::n;
        state::n = 99;
        ~{ state::n = old; }
        return ~Bomb { s = "boom {state::n}" };
    }
    state.get() as int { return state::n; }
}
main() {
    c as Cell<Counter> = create Counter(7);
    i as mut int = 0;
    while i < 1000 {
        r as int ~ Bomb = c.ask().step();
        line as string = match r {
            v as int => "value {v}",
            ~b as Bomb => b::s,
        };
        if line.len() == 0 { std::io::print("bad"); }
        i = i + 1;
    }
    std::io::print("{c.ask().get()}");
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{out:?}");
    for ran in both_native(src) {
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(String::from_utf8_lossy(&ran.stdout), "7\n");
    }
}

#[test]
fn parser_recovery_keeps_the_following_declaration() {
    let src = "struct A {}\nconst bad as ~int ~ A = 1;\nnext() { x as ; }\nmain() {}\n";
    let out = check(src);
    let said = text(&out);
    assert!(said.contains("error[E2006]"), "{said}");
    assert!(said.contains("error[E2001]"), "{said}");
}
