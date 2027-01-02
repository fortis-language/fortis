#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use fortis_diagnostics::Sink;

static NEXT: AtomicUsize = AtomicUsize::new(0);

fn workspace() -> PathBuf {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-audit-b6-{}-{id}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(dir: &Path, name: &str, src: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path
}

fn module(src: &str) -> (String, PathBuf) {
    let dir = workspace();
    let path = write(&dir, "probe.ft", src);
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("program loads");
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("prepare failed: {:?}", sink.diagnostics()));
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let ir = native::module_with_bodies(
        "audit_b6",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("LLVM IR builds");
    (ir, dir)
}

#[test]
fn b6a_default_box_and_b6b_emit_fail_no_alloc() {
    let dir = workspace();
    let cases = [
        (
            "default_box.ft",
            "entity N {
                 v as int;
                 next as ~N = N { v = 7, next~ };
             }
             mk() as N (no_alloc) {
                 return N { v = 1 };
             }
             main() {}",
            "E6002",
        ),
        (
            "emit_alloc.ft",
            "cell Log {
                 n as mut int = 0;
                 mut state.hit() { state::n = state::n + 1; }
                 atomic state.send(a as Addr<Log>) (no_alloc) {
                     emit a.hit();
                 }
             }
             main() {}",
            "E6002",
        ),
    ];
    for (name, src, code) in cases {
        let path = write(&dir, name, src);
        let out = native::cli("check", &path, b"", "");
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains(code), "{name}: {err}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn b6c_deref_reads_do_not_copy_and_refuse_growth() {
    let src = r#"struct Box { xs as List<int>; }
struct TBox { xs as List<string>; }

walk(p as *mut List<int>) as int {
    n as mut int = 0;
    for x in *p {
        n = n + x;
    }
    return n;
}

field(p as *mut Box) as int {
    return (*p)::xs.at(0).or(0);
}

anyq(p as *mut List<int>) as bool {
    return (*p).any[k](k > 1);
}

firstq(p as *mut List<string>) as int {
    return (*p).first().then { |s| s.len() }.or(0);
}

walk_nested(p as *mut List<List<int>>) as int {
    n as mut int = 0;
    for x in (*p)[0] {
        n = n + x;
    }
    return n;
}

walk_map(p as *mut Map<int, List<int>>) as int {
    n as mut int = 0;
    for x in (*p)[1] {
        n = n + x;
    }
    return n;
}

walk_field(p as *mut List<Box>) as int {
    n as mut int = 0;
    for x in (*p)[0]::xs {
        n = n + x;
    }
    return n;
}

field_index(p as *mut TBox) as int {
    return (*p)::xs[0].len();
}

any_text(p as *mut List<string>) as bool {
    return (*p).any[x](x.len() > 1);
}

find_text(p as *mut List<string>) as int {
    return (*p).find[x](x.len() > 1).then { |s| s.len() }.or(0);
}

find_box(p as *mut List<Box>) as int {
    return (*p).find[x](x::xs.len() > 1).then { |s| s::xs.len() }.or(0);
}

find_nested(p as *mut List<List<int>>) as int {
    return (*p)[0].find[x](x > 1).or(0);
}

main() {
    xs as mut List<int> = [1, 2];
    std::io::print("{walk(&mut xs)} {anyq(&mut xs)}");
    b as mut Box = Box { xs = [3] };
    std::io::print("{field(&mut b)}");
    ss as mut List<string> = ["ab"];
    std::io::print("{firstq(&mut ss)}");
    nested as mut List<List<int>> = [[1, 2]];
    std::io::print("{walk_nested(&mut nested)} {find_nested(&mut nested)}");
    m as mut Map<int, List<int>> = Map();
    m.put(1, [4]);
    std::io::print("{walk_map(&mut m)}");
    bs as mut List<Box> = [Box { xs = [5] }];
    std::io::print("{walk_field(&mut bs)} {find_box(&mut bs)}");
    tb as mut TBox = TBox { xs = ["ab"] };
    std::io::print("{field_index(&mut tb)}");
    std::io::print("{any_text(&mut ss)} {find_text(&mut ss)}");
}"#;
    let (ir, dir) = module(src);
    assert!(!ir.contains("@ft.copy"), "hidden copy in IR:\n{ir}");
    assert!(
        !ir.contains("@ft.text_copy"),
        "hidden text copy in IR:\n{ir}"
    );
    let probes = [
        (
            "r1010.ft",
            r#"main() {
    xs as mut List<int> = [1, 2, 3];
    p as *mut List<int> = &mut xs;
    for x in *p {
        (*p).push(9);
        std::io::print("{x}");
    }
}"#,
        ),
        (
            "r1010_index.ft",
            r#"main() {
    xs as mut List<List<int>> = [[1, 2, 3]];
    p as *mut List<List<int>> = &mut xs;
    for x in (*p)[0] {
        (*p)[0].push(9);
        std::io::print("{x}");
    }
}"#,
        ),
    ];
    for (name, source) in probes {
        let probe = write(&dir, name, source);
        let run = native::cli("run", &probe, b"", "");
        assert_eq!(run.status.code(), Some(1), "{name}: {run:?}");
        assert!(String::from_utf8_lossy(&run.stderr).contains("E5020"));
        for level in ["0", "3"] {
            let built = native::cli("native", &probe, b"", level);
            assert_eq!(built.status.code(), run.status.code(), "{name}: {built:?}");
            assert_eq!(built.stdout, run.stdout, "{name}: {built:?}");
            assert_eq!(built.stderr, run.stderr, "{name}: {built:?}");
        }
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn audit_n2_find_no_copy_and_pointer_escape_rejected() {
    let dir = workspace();
    let good = r#"struct Bag { text as string; }
    struct Holder { xs as List<string>; }
    eat(s as string) as ~string (no_alloc) {
        std::io::print("{s}");
        return s;
    }
    find_text(xs as List<string>) as ~string (no_alloc) {
        return xs.find[x](x.len() > 1).then { |s| s };
    }
    find_eat(xs as List<string>) as ~string (no_alloc) {
        return xs.find[x](x.len() > 1).then { |s| eat(s) };
    }
    find_bag(xs as List<Bag>) as ~Bag (no_alloc) {
        return xs.find[x](x::text.len() > 1).then { |s| s };
    }
    find_field(h as Holder) as ~string (no_alloc) {
        return h::xs.find[x](x.len() > 1).then { |v| v };
    }
    main() {
        k as string = find_text(["1", "2{2}"]).or("no");
        std::io::print("{k}");
        e as string = find_eat(["1", "2{2}"]).or("no");
        std::io::print("{e}");
        b as Bag = find_bag([Bag { text = "a" },
            Bag { text = "bb" }]).or(Bag { text = "no" });
        std::io::print("{b::text}");
        h as Holder = Holder { xs = ["1", "2{2}"] };
        v as string = find_field(h).or("no");
        std::io::print("{v}");
    }"#;
    let (ir, module_dir) = module(good);
    std::fs::remove_dir_all(&module_dir).ok();
    assert!(!ir.contains("@ft.copy"), "hidden copy in IR:\n{ir}");
    assert!(
        !ir.contains("@ft.text_copy"),
        "hidden text copy in IR:\n{ir}"
    );
    let probe = write(&dir, "find_no_copy.ft", good);
    let run = native::cli("run", &probe, b"", "");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"22\n22\n22\nbb\n22\n");
    for level in ["0", "3"] {
        let built = native::cli("native", &probe, b"", level);
        assert_eq!(built.status.code(), Some(0), "-O{level}: {built:?}");
        assert_eq!(built.stdout, run.stdout, "-O{level}: {built:?}");
        assert!(built.stderr.is_empty(), "-O{level}: {built:?}");
    }
    let rejected = [
        (
            "ptr_then.ft",
            r#"f(p as *mut List<string>) as ~string (no_alloc) {
                return (*p).find[x](x.len() > 1).then { |s| s };
            }
            main() {
                xs as mut List<string> = ["1", "2{2}"];
                k as string = f(&mut xs).or("no");
                std::io::print("{k}");
            }"#,
        ),
        (
            "ptr_match.ft",
            r#"f(p as *mut List<string>) as string (no_alloc) {
                return match (*p).find[x](x.len() > 1) {
                    s as string => s,
                    ~ => "no",
                };
            }
            main() {
                xs as mut List<string> = ["1", "2{2}"];
                std::io::print("{f(&mut xs)}");
            }"#,
        ),
    ];
    for (name, src) in rejected {
        let path = write(&dir, name, src);
        let out = native::cli("check", &path, b"", "");
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(
            err.contains("E5015") || err.contains("E5028"),
            "{name}: {err}"
        );
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn b6d_empty_next_does_not_allocate_and_does_not_leak() {
    let src = r#"entity N {
    v as int;
    next as ~N;
}

get(n as N) as ~N {
    return n::next;
}

main() {
    n as N = N { v = 1, next~ };
    m as ~N = get(n);
    v as int = m.then { |x| x::v }.or(-1);
    std::io::print("{v}");
}"#;
    let (ir, dir) = module(src);
    let start = ir
        .find("define internal void @ft.f0")
        .expect("get body exists");
    let rest = &ir[start..];
    let end = rest.find("\n}\n").expect("get body ends") + 3;
    let body = &rest[..end];
    assert!(
        !body.contains("@fortis_alloc"),
        "empty return allocates:\n{body}"
    );
    let probe = write(&dir, "empty_next.ft", src);
    let run = native::cli("run", &probe, b"", "");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"-1\n");
    for level in ["0", "3"] {
        let built = native::cli("native", &probe, b"", level);
        assert_eq!(built.status.code(), Some(0), "{built:?}");
        assert_eq!(built.stdout, b"-1\n", "{built:?}");
        assert!(built.stderr.is_empty(), "{built:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn audit_m1_find_part_give_no_copy() {
    let src = r#"struct S { n as string; k as int; xs as List<string>; }
struct I { n as string; }
struct H { i as I; }
eat(s as string) as ~string (no_alloc) {
    std::io::print("{s}");
    return s;
}
g(xs as List<S>) as ~string (no_alloc) {
    return xs.find[x](x::k > 1).then { |s| s::n };
}
gxs(xs as List<S>) as ~List<string> (no_alloc) {
    return xs.find[x](x::k > 1).then { |s| s::xs };
}
gin(hs as List<H>) as ~string (no_alloc) {
    return hs.find[x](x::i::n.len() > 0).then { |s| s::i::n };
}
geat(xs as List<S>) as ~string (no_alloc) {
    return xs.find[x](x::k > 1).then { |s| eat(s::n) };
}
gwhen(a as ~S) as ~string (no_alloc) {
    return a.when { |s| s::k > 1 }.then { |s| s::n };
}
gwhenfind(xs as List<S>) as ~string (no_alloc) {
    return xs.find[x](x::k > 1).when { |s| s::k > 1 }.then { |s| s::n };
}
main() {
    j as string = g([S { n = "a{1}", k = 2, xs = ["x"] }]).or("no");
    std::io::print("{j}");
    ys as List<string> = gxs([S { n = "a", k = 2, xs = ["y"] }]).or([]);
    std::io::print("{ys}");
    k as string = gin([H { i = I { n = "z" } }]).or("no");
    std::io::print("{k}");
    e as string = geat([S { n = "q", k = 2, xs = [] }]).or("no");
    std::io::print("{e}");
    a as ~S = S { n = "w", k = 2, xs = [] };
    w as string = gwhen(a).or("no");
    std::io::print("{w}");
    f as string = gwhenfind([S { n = "r", k = 2, xs = [] }]).or("no");
    std::io::print("{f}");
}"#;
    let (ir, dir) = module(src);
    assert!(!ir.contains("@ft.copy"), "hidden copy in IR:\n{ir}");
    assert!(
        !ir.contains("@ft.text_copy"),
        "hidden copy in IR:\n{ir}"
    );
    let probe = write(&dir, "m1_parts.ft", src);
    let run = native::cli("run", &probe, b"", "");
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"a1\n[\"y\"]\nz\nq\nq\nw\nr\n", "{run:?}");
    for level in ["0", "3"] {
        let built = native::cli("native", &probe, b"", level);
        assert_eq!(built.status.code(), Some(0), "-O{level}: {built:?}");
        assert_eq!(built.stdout, run.stdout, "-O{level}: {built:?}");
        assert!(built.stderr.is_empty(), "-O{level}: {built:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn find_match_on_state_and_pointer_rejected_with_e5015() {
    let dir = workspace();
    let cases = [
        (
            "match_state.ft",
            r#"entity Holder {
    xs as mut List<string>;
    make() as Holder { Holder { xs = ["a", "bb"] } }
    state.escape() as string (no_alloc) {
        return match state::xs.find[x](x.len() > 1) {
            v as string => v,
            ~ => "no",
        };
    }
}
main() {
    h as mut Holder = Holder();
    std::io::print("{h.escape()}");
}"#,
        ),
        (
            "match_ptr.ft",
            r#"f(p as *mut List<string>) as string (no_alloc) {
    return match (*p).find[x](x.len() > 1) {
        s as string => s,
        ~ => "no",
    };
}
main() {
    xs as mut List<string> = ["1", "2{2}"];
    std::io::print("{f(&mut xs)}");
}"#,
        ),
    ];
    for (name, src) in cases {
        let path = write(&dir, name, src);
        let out = native::cli("check", &path, b"", "");
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains("E5015"), "{name}: {err}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn audit_state_find_escape_rejected() {
    let dir = workspace();
    let cases = [
        (
            "state_direct.ft",
            r#"entity Holder {
    xs as mut List<string>;
    make() as Holder { Holder { xs = ["a", "bb"] } }
    state.direct() as ~string (no_alloc) {
        return state::xs.find[x](x.len() > 1);
    }
}
main() {
    h as mut Holder = Holder();
    a as string = h.direct().or("no");
    std::io::print("{a}");
}"#,
        ),
        (
            "state_then.ft",
            r#"entity Holder {
    xs as mut List<string>;
    make() as Holder { Holder { xs = ["a", "bb"] } }
    state.escape() as ~string (no_alloc) {
        return state::xs.find[x](x.len() > 1).then { |v| v };
    }
}
main() {
    h as mut Holder = Holder();
    a as string = h.escape().or("no");
    std::io::print("{a}");
}"#,
        ),
        (
            "state_match.ft",
            r#"entity Holder {
    xs as mut List<string>;
    make() as Holder { Holder { xs = ["a", "bb"] } }
    state.escape() as string (no_alloc) {
        return match state::xs.find[x](x.len() > 1) {
            v as string => v,
            ~ => "no",
        };
    }
}
main() {
    h as mut Holder = Holder();
    std::io::print("{h.escape()}");
}"#,
        ),
    ];
    for (name, src) in cases {
        let path = write(&dir, name, src);
        let out = native::cli("check", &path, b"", "");
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains("E5015"), "{name}: {err}");
    }
    std::fs::remove_dir_all(&dir).ok();
}
