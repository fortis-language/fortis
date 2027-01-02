use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

fn command(source: &str, mode: &str) -> Output {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let path = std::env::temp_dir().join(format!(
        "lang-const-analysis-{}-{}.ft",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .args([mode, path.to_str().unwrap()])
        .output()
        .unwrap();
    std::fs::remove_file(path).unwrap();
    out
}

#[test]
fn named_count_proves_the_same_arena_excess_as_a_literal() {
    let out = command(
        r#"const N as int = 2;
main() { arena(Resource::bytes(8), "s") { |a|
    x as MutSpan<int> = a.alloc_zeroed(N); 0
}~; }"#,
        "check",
    );
    assert!(!out.status.success(), "{:?}", out);
    let report = String::from_utf8(out.stderr).unwrap();
    assert!(report.contains("at least 16 bytes required"), "{report}");
}

#[test]
fn cost_uses_prepared_count_and_excludes_initializers() {
    let out = command(
        r#"const N as int = 2;
const TEXT as string = "static";
const ALIAS as string = TEXT;
main() { arena(Resource::bytes(16), "s") { |a|
    x as MutSpan<int> = a.alloc_zeroed(N); 0
}~; }"#,
        "cost",
    );
    assert!(out.status.success(), "{:?}", out);
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        report
            .contains("placement\n  allocation; i64; size: 16 bytes"),
        "{report}"
    );
    assert!(
        !report.contains(".ft:3:"),
        "initializer in runtime cost: {report}"
    );
}

#[test]
fn named_resource_is_checked_and_used_at_runtime() {
    let out = command(
        r#"const CAP as Resource = Resource::bytes(16);
main() { arena(CAP, "s") { |a|
    x as MutSpan<int> = a.alloc_zeroed(2);
    std::io::print("{x.get(1).or(-1)}"); 0
}~; }"#,
        "run",
    );
    assert!(out.status.success(), "{:?}", out);
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        "0"
    );
}

#[test]
fn a_local_is_not_replaced_by_the_global_constant() {
    let out = command(
        r#"const N as int = 2;
main() {
    n as int = 1;
    arena(Resource::bytes(8), "s") { |a|
        x as MutSpan<int> = a.alloc_zeroed(n);
        std::io::print("{x.get(0).or(-1)}"); 0
    }~;
}"#,
        "run",
    );
    assert!(out.status.success(), "{:?}", out);
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        "0"
    );
}

#[test]
fn an_empty_constant_shows_why_and_where() {
    let out = command(
        "none() as ~int (pure) { return (0).when { |k| k > 0 }; }
const NONE as ~int = none();
main() { }",
        "const",
    );
    assert!(out.status.success(), "{:?}", out);
    let report = String::from_utf8(out.stdout).unwrap();
    let shown = "NONE as ~int = empty (R1012 Rejected";
    assert!(report.contains(shown), "{report}");
    assert!(report.contains(".ft:1"), "{report}");
}

#[test]
fn every_layer_and_every_empty_is_shown() {
    let out = command(
        "struct Pair { a as ~int; b as int; }
half(n as int) as ~int (pure) {
    v as int = n.when { |k| k >= 0 }.or_return();
    return v / 2;
}
outer(n as int) as ~(~int) (pure) { return half(n); }
const PLAIN as int = 5;
const SOME as ~int = 5;
const INNER as ~(~int) = outer(-1);
const BOTH as ~(~int) = outer(4);
const PAIR as Pair = Pair { a = half(-1), b = 3 };
main() { }",
        "const",
    );
    assert!(out.status.success(), "{:?}", out);
    let report = String::from_utf8(out.stdout).unwrap();
    for shown in [
        "PLAIN as int = 5 ",
        "SOME as ~int = 5 ",
        "INNER as ~(~int) = empty as ~int (R1012",
        "BOTH as ~(~int) = 2 ",
        "PAIR as Pair = Pair { a = empty (R1012",
    ] {
        assert!(report.contains(shown), "{shown}: {report}");
    }
}

#[test]
fn const_initializer_checks_requires_false() {
    let out = command(
        "accept(n as int) as ~int (pure) requires n > 0 { return n; }
const BAD as ~int = accept(0);
main() { }",
        "check",
    );
    assert!(!out.status.success(), "{:?}", out);
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("E6018"), "{err}");
}

#[test]
fn const_false_requires_and_nan_clamp_are_e6018() {
    for source in [
        "accept(n as int) as int (pure) requires n > 0 { return n; }\n\
         const BAD as int = accept(0);\nmain() { }",
        "use std::math;\n\
         const BAD as f64 = math::clamp_f64(0.0, math::NAN, 1.0);\nmain() { }",
    ] {
        let out = command(source, "check");
        assert!(!out.status.success(), "{source}: {out:?}");
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains("E6018"), "{source}: {err}");
    }
}
