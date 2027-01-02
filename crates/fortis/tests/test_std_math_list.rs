#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::{Output};

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("часы идут вперёд")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "lang-math-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compiler(command: &str, source: &Path, input: &[u8]) -> Output {
    native::cli(command, source, input, "")
}

/// Run one source through the VM and the linked executable; `run` is the reference output.
fn three_ways(text: &str, input: &[u8]) -> Output {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, text).unwrap();
    let run = compiler("run", &source, input);
    let ran = compiler("native", &source, input);
    assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
    assert_eq!(ran.stdout, run.stdout, "{ran:?}");
    assert_eq!(ran.stderr, run.stderr, "{ran:?}");
    std::fs::remove_dir_all(&dir).ok();
    ran
}

const MATRIX: &str = r#"use std::math;

report(x as f64) {
    std::io::print("x={x}");
    std::io::print("div={math::div_f64(1.0, x)}");
    std::io::print("sqrt={math::sqrt_f64(x)}");
    std::io::print("floor={math::floor_f64(x)}");
    std::io::print("ceil={math::ceil_f64(x)}");
    std::io::print("round={math::round_f64(x)}");
    std::io::print("trunc={math::trunc_f64(x)}");
    std::io::print("abs={math::abs_f64(x)}");
    std::io::print("nan={math::is_nan_f64(x)}");
    std::io::print("finite={math::is_finite_f64(x)}");
}

main() {
    report(-0.0);
    report(0.0);
    report(math::NAN);
    report(math::INF);
    report(-math::INF);
    report(0.5);
    report(-0.5);
    report(0.49999999999999994);
    report(4503599627370495.5);
    report(4503599627370496.0);
}"#;

#[test]
fn the_float_matrix_agrees_three_ways() {
    let ran = three_ways(MATRIX, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines.len(), 100, "{said}");
    assert_eq!(lines[0], "x=-0");
    assert_eq!(lines[1], "div=-inf");
    assert_eq!(lines[2], "sqrt=-0");
    assert_eq!(lines[3], "floor=-0");
    assert_eq!(lines[5], "round=-0");
    assert_eq!(lines[7], "abs=0");
    assert_eq!(lines[11], "div=inf");
    assert_eq!(lines[12], "sqrt=0");
    assert_eq!(lines[20], "x=NaN");
    assert_eq!(lines[28], "nan=true");
    assert_eq!(lines[29], "finite=false");
    assert_eq!(lines[31], "div=0");
    assert_eq!(lines[32], "sqrt=inf");
    assert_eq!(lines[41], "div=-0");
    assert_eq!(lines[42], "sqrt=NaN");
    assert_eq!(lines[55], "round=1");
    assert_eq!(lines[63], "floor=-1");
    assert_eq!(lines[64], "ceil=-0");
    assert_eq!(lines[65], "round=-1");
    assert_eq!(lines[75], "round=0");
    assert_eq!(lines[83], "floor=4503599627370495");
    assert_eq!(lines[84], "ceil=4503599627370496");
    assert_eq!(lines[93], "floor=4503599627370496");
}

const TRAP: &str = "main() {
    a as f64 = 1.0;
    b as f64 = 0.0;
    c as f64 = a / b;
    std::io::print(\"{c}\");
}";

#[test]
fn division_by_zero_stops_the_same_three_ways() {
    let ran = three_ways(TRAP, b"");
    assert_eq!(ran.status.code(), Some(101), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stderr);
    assert!(said.contains("R1002"), "{said}");
    assert!(said.contains("DivisionByZero"), "{said}");
}

const CONSTANTS: &str = r#"use std::math;

main() {
    std::io::print("{math::INF}");
    std::io::print("{math::NAN}");
    std::io::print("{math::is_nan_f64(math::NAN)}");
    std::io::print("{math::is_zero_f64(math::NAN)}");
    std::io::print("{math::div_f64(1.0, math::INF)}");
    std::io::print("{math::sqrt_f64(-0.0)}");
    std::io::print("{math::div_f64(1.0, -0.0)}");
}"#;

#[test]
fn const_infinities_agree_three_ways() {
    let ran = three_ways(CONSTANTS, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "inf\nNaN\ntrue\nfalse\n0\n-0\n-inf\n");
}

const POP: &str = r#"main() {
    xs as mut List<string> = ["one", "two", "three"];
    a as ~string = xs.pop();
    a.then { |v| std::io::print("a={v}"); }~;
    std::io::print("len={xs.len()}");
    b as ~string = xs.pop();
    b.then { |v| std::io::print("b={v}"); }~;
    c as ~string = xs.pop();
    c.then { |v| std::io::print("c={v}"); }~;
    empty as ~string = xs.pop();
    empty.then { |v|
        std::io::print("e={v}");
    }.or_else {
        std::io::print("empty={~}");
    };
    std::io::print("end={xs.len()}");
}"#;

#[test]
fn list_pop_moves_the_element_three_ways() {
    let ran = three_ways(POP, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines[0], "a=three");
    assert_eq!(lines[1], "len=2");
    assert_eq!(lines[2], "b=two");
    assert_eq!(lines[3], "c=one");
    assert!(lines[4].starts_with("empty=R1004 "), "{}", lines[4]);
    assert_eq!(lines[5], "end=0");
}

#[test]
fn list_pop_leaves_no_blocks() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "main() {
            xs as mut List<string> = [\"alpha\", \"beta\"];
            a as ~string = xs.pop();
            a.then { |v| std::io::print(\"{v}\"); }~;
            b as ~string = xs.pop();
            b.then { |v| std::io::print(\"{v}\"); }~;
            empty as ~string = xs.pop();
            empty.then { |v| std::io::print(\"{v}\"); }.or_else {
                std::io::print(\"empty\");
            };
        }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = fortis_diagnostics::Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    native::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(fortis_runtime::outstanding(), 0, "блоки остались");
    std::fs::remove_dir_all(&dir).ok();
}

const PARSE: &str = r#"use std::parse;
use std::math;

main() {
    a as f64 = parse::float("1.5").or(0.0);
    std::io::print("a={a}");
    b as f64 = parse::float("9007199254740993").or(0.0);
    std::io::print("b={b}");
    c as f64 = parse::float("9007199254740995").or(0.0);
    std::io::print("c={c}");
    z as f64 = parse::float("-0").or(1.0);
    std::io::print("z={math::div_f64(1.0, z) < 0.0}");
    u as f64 = parse::float("-1e-400").or(1.0);
    std::io::print("u={u == 0.0}");
    over as ~f64 = parse::float("1e309");
    over.then { |v|
        std::io::print("over=ok {v}");
    }.or_else {
        std::io::print("over={~}");
    };
    bad as ~f64 = parse::float("NaN");
    bad.then { |v|
        std::io::print("bad=ok {v}");
    }.or_else {
        std::io::print("bad={~}");
    };
    d as decimal = parse::decimal("1.2300").or(0.00d);
    std::io::print("d={d}");
    e as decimal = parse::decimal("+001.2300").or(0.00d);
    std::io::print("e={e}");
    f as decimal = parse::decimal("-0.000").or(0.00d);
    std::io::print("f={f}");
    big as ~decimal = parse::decimal(
        "170141183460469231731687303715884105728"
    );
    big.then { |v|
        std::io::print("big=ok {v}");
    }.or_else {
        std::io::print("big={~}");
    };
    sc as ~decimal = parse::decimal(
        "0.00000000000000000000000000001"
    );
    sc.then { |v|
        std::io::print("sc=ok {v}");
    }.or_else {
        std::io::print("sc={~}");
    };
}"#;

#[test]
fn parse_numbers_agree_three_ways() {
    let ran = three_ways(PARSE, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines[0], "a=1.5");
    assert_eq!(lines[1], "b=9007199254740992");
    assert_eq!(lines[2], "c=9007199254740996");
    assert_eq!(lines[3], "z=true");
    assert_eq!(lines[4], "u=true");
    assert!(lines[5].starts_with("over=R1001 "), "{}", lines[5]);
    assert!(lines[6].starts_with("bad=R1012 "), "{}", lines[6]);
    assert_eq!(lines[7], "d=1.2300");
    assert_eq!(lines[8], "e=1.2300");
    assert_eq!(lines[9], "f=0.000");
    assert!(lines[10].starts_with("big=R1001 "), "{}", lines[10]);
    assert!(lines[11].starts_with("sc=R1001 "), "{}", lines[11]);
}
