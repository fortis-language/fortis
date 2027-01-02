//! Exact single-step integer and decimal to float conversions, checked against
//! an integer-arithmetic reference and across the VM and both native levels.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use fortis_diagnostics::{Sink, SourceFile};
use fortis_interp::{
    CONST_BUDGET, ConstValues, Frozen, Output as InterpOutput, lowered, prepare_consts,
    run_prepared,
};
use fortis_lexer::Lexer;
use fortis_llvm::layout::ConstLit;
use fortis_llvm::toolchain::{OptLevel, runtime_archive};
use fortis_llvm::{
    Routine, Target, Unit, compile_to_object, link_executable, lower, verify_ir,
};

#[derive(Default)]
struct Captured(String);

impl InterpOutput for Captured {
    fn line(&mut self, text: &str) {
        self.0.push_str(text);
        self.0.push('\n');
    }
    fn text(&mut self, text: &str) {
        self.0.push_str(text);
    }
    fn err(&mut self, _: &str) {}
}

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "fortis-int-float-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn run(&self, ll: &str, level: OptLevel) -> Output {
        let obj = self.0.join("fortis.obj");
        let exe = self.0.join(format!("fortis{}", std::env::consts::EXE_SUFFIX));
        let stack = compile_to_object(ll, level, &obj, false).unwrap_or_else(|e| panic!("{e}\n{ll}"));
        static ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
        let archive = ARCHIVE.get_or_init(|| {
            let mut cargo = Command::new(env!("CARGO"));
            cargo
                .args(["build", "-p", "fortis-runtime"])
                .current_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."));
            if !cfg!(debug_assertions) {
                cargo.arg("--release");
            }
            let output = cargo.output().unwrap();
            assert!(output.status.success(), "{output:?}");
            runtime_archive().unwrap()
        });
        link_executable(&obj, archive, &exe, stack).unwrap();
        Command::new(exe)
            .env("FORTIS_CHECK_LEAKS", "1")
            .output()
            .unwrap()
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Loaded {
    files: Vec<SourceFile>,
    program: fortis_tree::Program,
    checked: fortis_check::CheckArtifact,
    prepared: ConstValues,
}

impl Loaded {
    fn new(source: &str) -> Self {
        let files = vec![SourceFile::new(0, "native.ft", source)];
        let mut sink = Sink::new();
        let tokens = Lexer::new(&files[0], &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let mut checked = fortis_check::check_artifact(&program, &mut sink);
        assert!(!sink.has_errors(), "{source}\n{:?}", sink.diagnostics());
        checked.sites.locate(&files);
        let prepared =
            prepare_consts(&program, &checked, CONST_BUDGET).expect("prepare constants");
        Self { files, program, checked, prepared }
    }

    fn lower(&self, target: Target) -> String {
        let constants = self
            .prepared
            .entries()
            .iter()
            .map(|(name, value, _)| {
                let literal = match value {
                    Frozen::Int(n, _) => ConstLit::Int(*n),
                    Frozen::Bool(b) => ConstLit::Bool(*b),
                    Frozen::Float(n, _) => ConstLit::Float(*n),
                    Frozen::Char(c) => ConstLit::Char(*c),
                    Frozen::Str(s) => ConstLit::Text(s.clone()),
                    Frozen::Dec(d) => {
                        let (units, scale) = d.parts();
                        ConstLit::Decimal(units, scale)
                    }
                    _ => panic!("unexpected constant {value:?}"),
                };
                (name.clone(), literal)
            })
            .collect::<BTreeMap<_, _>>();
        let unit = lowered(&self.program, &self.checked, &self.prepared).unwrap();
        let routines = unit
            .by_name
            .iter()
            .map(|(name, &id)| {
                let body = &unit.bodies[id];
                (
                    name.clone(),
                    Routine {
                        graph: &body.graph,
                        facts: &body.facts,
                        captures: &body.captures,
                        targets: &body.method_targets,
                    },
                )
            })
            .collect();
        lower(
            &Unit {
                program: &self.program,
                sites: &self.checked.sites,
                resolution: &self.checked.resolution,
                files: &self.files,
                constants: &constants,
                why_spans: &unit.why_spans,
                routines,
                defaults: Default::default(),
            },
            target,
        )
        .unwrap_or_else(|e| panic!("{e}"))
    }

    fn vm(&self) -> String {
        let mut vm = Captured::default();
        run_prepared(&self.program, &self.checked, &self.prepared, &mut vm)
            .expect("VM run");
        vm.0
    }
}

/// Independent exact integer-arithmetic reference for rounding `mag * 2^0`
/// to IEEE-754 nearest-even with `p` significand bits.
fn ref_bits(mag: u128, negative: bool, p: u32, bias: u64, width: u32) -> u64 {
    if mag == 0 {
        return 0;
    }
    let len = 128 - mag.leading_zeros();
    let (q, exp) = if len <= p {
        (mag << (p - len), len - 1)
    } else {
        let shift = len - p;
        let mut q = mag >> shift;
        let rem = mag & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        if rem > half || (rem == half && (q & 1) == 1) {
            q += 1;
        }
        let mut exp = len - 1;
        if q == 1u128 << p {
            q >>= 1;
            exp += 1;
        }
        (q, exp)
    };
    let frac_bits = p - 1;
    let exp_field = u64::from(exp) + bias;
    let frac = q - (1u128 << frac_bits);
    let body = (exp_field << frac_bits) | (frac as u64);
    if negative {
        body | (1u64 << (width - 1))
    } else {
        body
    }
}

fn ref_f64_str(v: i128) -> String {
    let bits = ref_bits(v.unsigned_abs(), v < 0, 53, 1023, 64);
    f64::from_bits(bits).to_string()
}

fn ref_f32_str(v: i128) -> String {
    let bits = ref_bits(v.unsigned_abs(), v < 0, 24, 127, 32) as u32;
    f64::from(f32::from_bits(bits)).to_string()
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

#[test]
fn integer_and_decimal_conversions_match_exact_reference_and_all_backends() {
    let mut source = String::from(
        "emit128(x as i128) {\n    fortis_print(\"{x.to_f64()} {x.to_f32()}\");\n}\n\
         emit64(x as int) {\n    fortis_print(\"{x.to_f32()} {x.to_f64()}\");\n}\n\
         emit_u64(x as u64) {\n    fortis_print(\"{x.to_f32()} {x.to_f64()}\");\n}\n\
         emit_dec(d as decimal) {\n    fortis_print(\"{d.to_f64()} {d.to_f32()}\");\n}\nmain() {\n",
    );
    let mut expected = String::new();

    let mut i128s: Vec<i128> = vec![
        0,
        1,
        -1,
        -(1i128 << 53),
        1i128 << 53,
        (1i128 << 53) + 1,
        (1i128 << 53) + 2,
        (1i128 << 53) + 3,
        9007199791611905,
        (1i128 << 63) - 1,
        1i128 << 63,
        -(1i128 << 63),
        (1i128 << 64) - 1,
        1i128 << 64,
        (1i128 << 64) + 1,
        -((1i128 << 64) - 1),
        -(1i128 << 64),
        -((1i128 << 64) + 1),
        166153499473114502559719956244594689,
        i128::MAX,
        i128::MIN,
    ];
    let mut rng = Rng(0x2545F4914F6CDD1D);
    for _ in 0..1000 {
        let high = rng.next() as u128;
        let low = rng.next() as u128;
        i128s.push(((high << 64) | low) as i128);
    }
    for _ in 0..256 {
        let high = rng.next() as u128;
        let low = rng.next() as u128;
        let v = ((high << 64) | low) as i128;
        i128s.push(v >> (rng.next() % 128));
    }
    for &v in &i128s {
        source.push_str(&format!("    emit128({v});\n"));
        expected.push_str(&format!("{} {}\n", ref_f64_str(v), ref_f32_str(v)));
    }

    let mut i64s: Vec<i64> = vec![
        0,
        1,
        -1,
        -(1i64 << 53),
        1i64 << 53,
        (1i64 << 53) + 1,
        (1i64 << 53) + 2,
        (1i64 << 53) + 3,
        9007199791611905,
        i64::MAX,
        i64::MIN,
    ];
    for _ in 0..1000 {
        i64s.push(rng.next() as i64);
    }
    for &v in &i64s {
        source.push_str(&format!("    emit64({v});\n"));
        let f32_text = ref_bits(v.unsigned_abs() as u128, v < 0, 24, 127, 32) as u32;
        expected.push_str(&format!(
            "{} {}\n",
            f64::from(f32::from_bits(f32_text)),
            ref_f64_str(i128::from(v))
        ));
    }

    let mut u64s: Vec<u64> = vec![
        0,
        1,
        (1u64 << 63) - 1,
        1u64 << 63,
        (1u64 << 63) + 1,
        u64::MAX - 1,
        u64::MAX,
        9007199791611905,
    ];
    for _ in 0..64 {
        u64s.push(rng.next());
    }
    for &v in &u64s {
        source.push_str(&format!("    emit_u64({v});\n"));
        let bits32 = ref_bits(v as u128, false, 24, 127, 32) as u32;
        let bits64 = ref_bits(v as u128, false, 53, 1023, 64);
        expected.push_str(&format!(
            "{} {}\n",
            f64::from(f32::from_bits(bits32)),
            f64::from_bits(bits64)
        ));
    }

    for (literal, exact) in [
        ("0.00d", 0.0f64),
        ("0.10d", 0.1f64),
        ("-0.10d", -0.1f64),
        ("3908098321120.974922d", 3908098321120.975f64),
        ("123456789012345678.99d", 123456789012345678.99f64),
    ] {
        source.push_str(&format!("    emit_dec({literal});\n"));
        expected.push_str(&format!("{} {}\n", exact, f64::from(exact as f32)));
    }
    for (literal, exact_f64, exact_f32) in [
        ("16777217.0000000000001d", "16777217", "16777218"),
        ("16777218.9999999999999d", "16777219", "16777218"),
    ] {
        source.push_str(&format!("    emit_dec({literal});\n"));
        expected.push_str(&format!("{exact_f64} {exact_f32}\n"));
    }
    source.push_str("}\n");

    let loaded = Loaded::new(&source);
    let vm = loaded.vm();
    assert_eq!(vm, expected, "MIR-VM output");
    let ll = loaded.lower(Target::host().unwrap());
    verify_ir(&ll).unwrap_or_else(|e| panic!("{e}\n{ll}"));
    let work = Temp::new();
    for level in [OptLevel::O0, OptLevel::O3] {
        let out = work.run(&ll, level);
        assert_eq!(out.status.code(), Some(0), "{level:?}: {out:?}");
        assert!(out.stderr.is_empty(), "{level:?}: {}", String::from_utf8_lossy(&out.stderr));
        let got = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n");
        for (i, (g, e)) in got.lines().zip(expected.lines()).enumerate() {
            assert_eq!(g, e, "{level:?} line {}", i + 1);
        }
        assert_eq!(got.lines().count(), expected.lines().count(), "{level:?} line count");
    }
}

fn piped(tool: &Path, args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let (out, written) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(input));
        (child.wait_with_output().unwrap(), writer.join().unwrap())
    });
    assert!(out.status.success(), "{}: {}", tool.display(), String::from_utf8_lossy(&out.stderr));
    written.unwrap();
    out
}

#[test]
fn f32_literals_round_once_in_vm_and_native() {
    let source = r#"
const X as f32 = 1.0000000596046448;
main() {
    a as f32 = 1.0000000596046448;
    b as f32 = 16777217.0000000001;
    c as f32 = 1.0000001788139343;
    d as f32 = 0.5000000298023224;
    fortis_print("{a} {X} {b} {c} {d}");
}
"#;
    let lit = |text: &str| f64::from(text.parse::<f32>().unwrap()).to_string();
    let expected = format!(
        "{} {} {} {} {}\n",
        lit("1.0000000596046448"),
        lit("1.0000000596046448"),
        lit("16777217.0000000001"),
        lit("1.0000001788139343"),
        lit("0.5000000298023224"),
    );
    let loaded = Loaded::new(source);
    assert_eq!(loaded.vm(), expected, "MIR-VM output");
    let ll = loaded.lower(Target::host().unwrap());
    verify_ir(&ll).unwrap_or_else(|e| panic!("{e}\n{ll}"));
    let work = Temp::new();
    for level in [OptLevel::O0, OptLevel::O2, OptLevel::O3] {
        let out = work.run(&ll, level);
        assert_eq!(out.status.code(), Some(0), "{level:?}: {out:?}");
        assert!(out.stderr.is_empty(), "{level:?}: {}", String::from_utf8_lossy(&out.stderr));
        let got = String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n");
        assert_eq!(got, expected, "{level:?}");
    }
}

#[test]
fn generated_assembly_has_no_i128_to_float_library_calls() {
    let source = r#"
main() {
    a as i128 = 170141183460469231731687303715884105727;
    b as i128 = -170141183460469231731687303715884105728;
    c as int = 9007199791611905;
    d as u64 = 18446744073709551615;
    e as decimal = 3908098321120.974922d;
    fortis_print("{a.to_f64()} {a.to_f32()} {b.to_f64()} {b.to_f32()}");
    fortis_print("{c.to_f32()} {d.to_f32()} {e.to_f64()}");
}
"#;
    let loaded = Loaded::new(source);
    let opt = fortis_llvm::toolchain::llvm_tool("opt");
    let llc = fortis_llvm::toolchain::llvm_tool("llc");
    for target in [Target::WindowsMsvc, Target::LinuxElf] {
        let ll = loaded.lower(target);
        verify_ir(&ll).unwrap_or_else(|e| panic!("{e}\n{ll}"));
        for (level, scale) in [("0", "-O=0"), ("3", "-O=3")] {
            let pass = format!("-passes=default<O{level}>");
            let bitcode = piped(&opt, &[&pass, "-verify-each", "-o", "-", "-"], ll.as_bytes());
            let asm = piped(&llc, &[scale, "-filetype=asm", "-o", "-", "-"], &bitcode.stdout);
            let text = String::from_utf8_lossy(&asm.stdout);
            for symbol in ["__floattidf", "__floattisf"] {
                assert!(
                    !text.contains(symbol),
                    "{target:?} -O{level}: assembly contains {symbol}\n{text}"
                );
            }
        }
    }
}
