use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::OnceLock;

use fortis_diagnostics::{Sink, SourceFile};
use fortis_interp::{CONST_BUDGET, lowered, Detail, Escape, Frozen, prepare_consts, run_prepared};
use fortis_lexer::Lexer;
use fortis_llvm::layout::{ConstLit, Inner, Kind, Shape, VariantCase, kind_size, offsets, shape_of};
use fortis_llvm::toolchain::runtime_archive;
use fortis_llvm::writer::{Cast, LlvmTy, LlvmWriter, Value};
use fortis_llvm::{OptLevel, Target, compile_to_object, link_executable, Routine, Unit, lower, verify_ir};
use fortis_trap::Reason;

#[derive(Default)]
struct Captured {
    stdout: String,
    stderr: String,
}

impl fortis_interp::Output for Captured {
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

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "fortis-llvm-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn run(&self, ll: &str, level: OptLevel, check_leaks: bool) -> Output {
        let obj = self.0.join("fortis.obj");
        let exe = self.0.join(format!("fortis{}", std::env::consts::EXE_SUFFIX));
        let stack = compile_to_object(ll, level, &obj, false).unwrap_or_else(|e| panic!("{e}\n{ll}"));
        static ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
        let archive = ARCHIVE.get_or_init(|| {
            // Cargo may put dependency archives in hashed build directories.
            // Building the package explicitly publishes its current archive to the profile.
            let mut cargo = Command::new(env!("CARGO"));
            cargo.args(["build", "-p", "fortis-runtime"])
                .current_dir(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."));
            if !cfg!(debug_assertions) {
                cargo.arg("--release");
            }
            let output = cargo.output().unwrap();
            assert!(output.status.success(), "{output:?}");
            runtime_archive().unwrap()
        });
        link_executable(&obj, archive, &exe, stack).unwrap();
        Command::new(exe).env("FORTIS_CHECK_LEAKS", if check_leaks { "1" } else { "0" })
            .output().unwrap()
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn differential(source: &str, reason: Option<Reason>) {
    let files = [SourceFile::new(0, "native.ft", source)];
    let file = &files[0];
    let mut sink = Sink::new();
    let tokens = Lexer::new(file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let mut checked = fortis_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{source}\n{:?}", sink.diagnostics());
    checked.sites.locate(&files);
    let prepared = prepare_consts(&program, &checked, CONST_BUDGET).expect("prepare constants");
    let constants = prepared.entries().iter().map(|(name, value, _)| {
        let literal = match value {
            Frozen::Int(n, _) => ConstLit::Int(*n),
            Frozen::Bool(b) => ConstLit::Bool(*b),
            Frozen::Float(n, _) => ConstLit::Float(*n),
            Frozen::Char(c) => ConstLit::Char(*c),
            Frozen::Str(s) => ConstLit::Text(s.clone()),
            _ => panic!("unexpected constant {value:?}"),
        };
        (name.clone(), literal)
    }).collect::<BTreeMap<_, _>>();
    let mut vm = Captured::default();
    let run = run_prepared(&program, &checked, &prepared, &mut vm);
    let code = match (run, reason) {
        (Ok(_), None) => 0,
        (Err(Escape::Fault(fault)), Some(reason)) => {
            assert_eq!(fault.reason(), Some(reason), "{source}");
            let span = fault.site().unwrap();
            let operation = match fault.detail() {
                Detail::Said(index) => fortis_interp::said(index),
                Detail::Literal(at) => source[at.start as usize..at.end as usize].trim_matches('"').to_string(),
                Detail::Pair(index, length) => fortis_trap::pair_detail(index, length),
                Detail::None => source[span.start as usize..span.end as usize].to_string(),
                detail => panic!("unexpected trap detail {detail:?}"),
            };
            vm.stderr.push_str(&fortis_trap::trap_line(reason, &operation, &file.name, file.line_col(span.start).0));
            vm.stderr.push('\n');
            if let Some(cause) = fault.because_said() {
                vm.stderr.push_str(&format!("  absent because: {cause}\n"));
            }
            101
        }
        (other, _) => panic!("{source}\n{other:?}"),
    };
    let unit = lowered(&program, &checked, &prepared).unwrap();
    let routines = unit.by_name.iter().map(|(name, &id)| {
        let body = &unit.bodies[id];
        (name.clone(), Routine {
            graph: &body.graph, facts: &body.facts, captures: &body.captures,
            targets: &body.method_targets,
        })
    }).collect();
    let ll = lower(&Unit {
        program: &program, sites: &checked.sites, resolution: &checked.resolution,
        files: &files, constants: &constants, why_spans: &unit.why_spans,
        routines, defaults: Default::default(),
    }, Target::host().unwrap())
        .unwrap_or_else(|e| panic!("{source}\n{e}"));
    verify_ir(&ll).unwrap_or_else(|e| panic!("{e}\n{ll}"));
    let work = Temp::new();
    for level in [OptLevel::O0, OptLevel::O3] {
        let out = work.run(&ll, level, true);
        assert_eq!(out.status.code(), Some(code), "{source} {level:?} {out:?}");
        assert_eq!(String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n"), vm.stdout, "{source} {level:?}");
        assert_eq!(String::from_utf8(out.stderr).unwrap().replace("\r\n", "\n"), vm.stderr, "{source} {level:?}");
    }
}

fn llvm_ir(source: &str) -> String {
    let files = [SourceFile::new(0, "native.ft", source)];
    let mut sink = Sink::new();
    let tokens = Lexer::new(&files[0], &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let mut checked = fortis_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{source}\n{:?}", sink.diagnostics());
    checked.sites.locate(&files);
    let prepared = prepare_consts(&program, &checked, CONST_BUDGET).expect("prepare constants");
    let constants = prepared.entries().iter().map(|(name, value, _)| {
        let literal = match value {
            Frozen::Int(n, _) => ConstLit::Int(*n),
            Frozen::Bool(b) => ConstLit::Bool(*b),
            Frozen::Float(n, _) => ConstLit::Float(*n),
            Frozen::Char(c) => ConstLit::Char(*c),
            Frozen::Str(s) => ConstLit::Text(s.clone()),
            _ => panic!("unexpected constant {value:?}"),
        };
        (name.clone(), literal)
    }).collect::<BTreeMap<_, _>>();
    let unit = lowered(&program, &checked, &prepared).unwrap();
    let routines = unit.by_name.iter().map(|(name, &id)| {
        let body = &unit.bodies[id];
        (name.clone(), Routine {
            graph: &body.graph, facts: &body.facts, captures: &body.captures,
            targets: &body.method_targets,
        })
    }).collect();
    let ll = lower(&Unit {
        program: &program, sites: &checked.sites, resolution: &checked.resolution,
        files: &files, constants: &constants, why_spans: &unit.why_spans,
        routines, defaults: Default::default(),
    }, Target::host().unwrap())
        .unwrap_or_else(|e| panic!("{source}\n{e}"));
    verify_ir(&ll).unwrap_or_else(|e| panic!("{e}\n{ll}"));
    ll
}

#[test]
fn passing_on_a_caught_named_fault_needs_no_allocation() {
    let ll = llvm_ir(r#"
        enum Card { expired, declined }
        relay(r as int ~ Card) as int ~ Card {
            return match r {
                v as int => v,
                ~c as Card => { return ~c; },
            };
        }
        main() {
            r as int ~ Card = relay(~Card::expired);
        }
    "#);
    assert!(!ll.contains("call ptr @fortis_alloc("), "{ll}");
}

#[test]
fn literal_view_uses_a_static_cell() {
    let ll = llvm_ir(r#"
        enum Syntax {
            empty,
            not_number(text as Ref<string>),
        }
        port(line as Ref<string>) as int ~ Syntax {
            return ~Syntax::not_number { text = line };
        }
        load() as int ~ Syntax {
            return port("abc")?;
        }
        main() {
            r as int ~ Syntax = load();
            n as int = match r {
                v as int => v,
                ~Syntax::empty => 0,
                ~Syntax::not_number(text) => text.len(),
            };
        }
    "#);
    assert!(ll.contains("@str0.at"), "{ll}");
    assert!(
        ll.lines().any(|line| line.contains("call") && line.contains("@str0.at")),
        "the literal address must be passed directly: {ll}"
    );
    assert!(
        !ll.lines().any(|line| line.contains("store ptr getelementptr (i8, ptr @str0, i64 1)")),
        "the literal must not be spilled to a stack slot: {ll}"
    );
}

#[test]
fn scalar_program_runs_through_the_native_toolchain() {
    differential(r#"
const START as int = 2;
fact(n as int) as int {
    if n <= 1 { return 1; }
    return n * fact(n - 1);
}
depth(n as int) as int {
    if n == 0 { return 0; }
    return depth(n - 1);
}
wide(n as i128, factor as i128, d as i128) as i128 {
    return (n * factor + 1) / d;
}
main() {
    i as mut int = START;
    sum as mut int = 0;
    while i < 6 {
        sum = sum + i;
        i = i + 1;
    }
    small as i8 = -7;
    flag as bool = small < 0;
    c as char = '界';
    f as f32 = 1.25;
    g as float = 4.0;
    u as u64 = 18446744073709551615;
    big as i128 = 1000000000000000000000000;
    fortis_print("sum={sum}, fact={fact(6)}, {flag}, {c}, {f + 2.5}, {g / 2.0}, {u}, {wide(big, 3, 3)}");
    fortis_print("{depth(118)}");
    fortis_print("{depth(118)}");
    fortis_print("quote \" and slash \\");
}"#, None);
}

#[test]
fn arithmetic_and_stack_traps_match_mir_vm() {
    let cases = [
        ("main() { x as i8 = 127; fortis_print(\"{x + 1}\"); }", Some(Reason::ArithmeticOverflow)),
        ("main() { x as int = -9223372036854775808; fortis_print(\"{x / -1}\"); }", Some(Reason::ArithmeticOverflow)),
        ("main() { x as int = -9223372036854775808; fortis_print(\"{x % -1}\"); }", None),
        ("main() { x as i128 = -170141183460469231731687303715884105728; fortis_print(\"{x % -1}\"); }", None),
        ("main() { z as int = 0; fortis_print(\"{1 / z}\"); }", Some(Reason::DivisionByZero)),
        ("main() { z as float = -0.0; fortis_print(\"{1.0 / z}\"); }", Some(Reason::DivisionByZero)),
        ("main() { x as f32 = 100000000000000000000.0; fortis_print(\"{x * x}\"); }", Some(Reason::ArithmeticOverflow)),
        ("main() { x as u8 = 254; fortis_print(\"{x << 1}\"); }", Some(Reason::ArithmeticOverflow)),
        ("recur(n as int) as int { return recur(n + 1); }\nmain() { fortis_print(\"{recur(0)}\"); }", Some(Reason::StackLimitExceeded)),
        (r#"main() { x as mut ~int = 1; x~; fortis_print("{x.or_stop("missing number")}"); }"#, Some(Reason::ExpectationFailed)),
        (r#"missing() as ~int { x as mut ~int = 1; x~; return x; }
            main() { fortis_print("{missing().or_stop("missing number")}"); }"#, Some(Reason::ExpectationFailed)),
    ];
    for (source, reason) in cases {
        differential(source, reason);
    }
}

#[test]
fn out_of_range_indices_print_the_original_value() {
    for source in [
        "main() {\n    xs as List<int> = [1, 2, 3];\n    i as u64 = 18446744073709551615;\n    fortis_print(\"{xs[i]}\");\n}",
        "main() {\n    xs as List<int> = [1, 2, 3];\n    i as i128 = 170141183460469231731687303715884105727;\n    fortis_print(\"{xs[i]}\");\n}",
    ] {
        differential(source, Some(Reason::IndexOutOfBounds));
    }
}

#[test]
fn native_gep_measures_the_packed_layout() {
    use Kind::*;
    let opt = Maybe(Inner::from_kind(Maybe(Inner::from_kind(Bool).unwrap())).unwrap());
    let mut shapes = vec![
        Shape::record("Node", vec![Int { bits: 64, signed: true }, Handle, Bool]),
        Shape::record("Wide", vec![]),
    ];
    shapes[1].variants.resize(257, VariantCase::default());
    shapes[1].payload_bytes = 20;
    shapes.push(Shape::record("Probe", vec![Bool, Decimal, opt, Record(0), Variant(1), Handle]));
    let fields = &shapes[2];
    let expected = offsets(fields, &shapes).unwrap().into_iter()
        .chain([u64::from(kind_size(Record(2), &shapes).unwrap())])
        .map(|v| format!("{v}\n")).collect::<String>();
    let ty = shape_of(Record(2), &shapes).unwrap();
    let mut w = LlvmWriter::module(Target::host().unwrap());
    fortis_llvm::abi::declare(&mut w);
    w.line(format_args!("@newline = private constant <{{ i64, [1 x i8] }}> <{{ i64 1, [1 x i8] c\"\\0A\" }}>, align 8"));
    w.line(format_args!("define i32 @main() {{"));
    let null = Value::new(LlvmTy::Ptr, "null");
    for (i, _) in fields.fields.iter().enumerate() {
        let ptr = w.gep(&ty, &null, &[Value::int(32, 0), Value::int(32, i)]).into();
        let size = w.cast(Cast::Ptrtoint, &ptr, LlvmTy::Int(64)).into();
        w.call(LlvmTy::Void, "@fortis_write_int", &[size]);
        w.call(LlvmTy::Void, "@fortis_write_text", &[Value::new(LlvmTy::Ptr, "@newline")]);
    }
    let ptr = w.gep(&ty, &null, &[Value::int(32, 1)]).into();
    let size = w.cast(Cast::Ptrtoint, &ptr, LlvmTy::Int(64)).into();
    w.call(LlvmTy::Void, "@fortis_write_int", &[size]);
    w.call(LlvmTy::Void, "@fortis_write_text", &[Value::new(LlvmTy::Ptr, "@newline")]);
    w.call(LlvmTy::Void, "@fortis_finish", &[]);
    w.ret(Some(&Value::int(32, 0)));
    w.line(format_args!("}}"));
    let ll = w.finish();
    verify_ir(&ll).unwrap();
    let work = Temp::new();
    for level in [OptLevel::O0, OptLevel::O3] {
        let out = work.run(&ll, level, true);
        assert!(out.status.success(), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n"), expected);
    }
}

#[test]
fn finish_checks_both_counters_when_requested() {
    let work = Temp::new();
    for (body, expected) in [
        ("call ptr @fortis_alloc(i64 8)", "1 blocks unfreed and 0 cells open"),
        ("%mailbox = alloca i64\n  call i64 @fortis_cell_open(ptr %mailbox)", "0 blocks unfreed and 1 cells open"),
    ] {
        let mut w = LlvmWriter::module(Target::host().unwrap());
        fortis_llvm::abi::declare(&mut w);
        w.line(format_args!(
            "define i32 @main() {{\n  {body}\n  call void @fortis_finish()\n  ret i32 0\n}}"
        ));
        let ll = w.finish();
        let disabled = work.run(&ll, OptLevel::O0, false);
        assert!(disabled.status.success(), "{disabled:?}");
        let enabled = work.run(&ll, OptLevel::O3, true);
        assert_eq!(enabled.status.code(), Some(101), "{enabled:?}");
        let stderr = String::from_utf8_lossy(&enabled.stderr);
        assert!(stderr.contains("error[I1004]") && stderr.contains(expected), "{stderr}");
    }
}
