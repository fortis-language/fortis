use std::path::{Path, PathBuf};
use std::process::Command;

use fortis_diagnostics::Sink;

#[cfg(target_os = "linux")]
#[path = "support/native.rs"]
mod native;

/// Minimal program that prints a single computed result.
const SOURCE: &str = "twice(n as int) as int { return n + n; }
     main() { print(\"ответ\"); print(twice(21)); }";

/// Compile a program, run the interpreter, emit `.o`, link with the runtime,
/// and compare stdout.
fn assert_links_and_matches_interp(source_text: &str) -> Vec<String> {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, source_text).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink).unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");
    fortis::run_native("probe", &program, &prepared.checked, &files)
        .expect("jit без утечек");

    let object = dir.join("probe.o");
    fortis::write_object(
        "probe",
        &program,
        &prepared.checked,
        &object,
        &files,
    )
    .expect("объектный файл пишется");

    let program_file = link_object(&object);

    let ran = Command::new(&program_file)
        .output()
        .expect("программа запускается");
    assert!(ran.status.success(), "код {:?}", ran.status.code());
    let printed = String::from_utf8_lossy(&ran.stdout);
    let printed: Vec<&str> = printed.lines().collect();
    assert_eq!(printed, said, "машина напечатала не то же");
    std::fs::remove_dir_all(&dir).ok();
    said
}

#[test]
fn the_object_file_links_into_a_program_that_runs() {
    assert_links_and_matches_interp(SOURCE);
}

#[test]
fn unsigned_indices_and_temporary_within_match_interp() {
    let said = assert_links_and_matches_interp(
        "struct Holder { xs as mut List<int>; }
         mk() as List<int> { return [7, 8]; }
         main() {
             xs as mut List<int> = [];
             for k in 0..260 {
                 xs.push(k);
             }
             i as u8 = 200;
             j as u8 = 255;
             print(xs[i]);
             print(xs[j]);
             if i within xs { print(\"in\"); }
             xs[i] = 999;
             print(xs[i]);
             h as mut Holder = Holder { xs = xs };
             h.xs[j] = 888;
             print(h.xs[j]);
             if 0 within [7, 8] { print(\"lit\"); }
             if 1 within mk() { print(\"call\"); }
         }",
    );
    assert_eq!(said, vec!["200", "255", "in", "999", "888", "lit", "call"]);
}

#[test]
fn empty_optional_string_arena_costs_one_byte_everywhere() {
    let said = assert_links_and_matches_interp(
        "main() {
             xs as List<string> = [];
             e as ~string = xs.first();
             n as int = arena(bytes(1), \"s\") { |a|
                 v as Span<~string> = a.alloc(e);
                 v.len
             };
             print(n);
         }",
    );
    assert_eq!(said, vec!["1"]);
}

/// Constant of a generic record (including inside `~T`): layout must
/// preserve type arguments.
const GENERIC: &str = "struct Box<T> {
     value as T;
 }
 const ITEM as Box<int> = Box { value = 12 };
 const OPT as ~Box<int> = Box { value = 7 };
 main() { print(\"{ITEM.value} {OPT?.value.or(-1)}\"); }";

/// Pattern matching on `decimal`: equal scale, differing scale, and record
/// patterns must match between interpreter and native code.
const DECIMAL_MATCH: &str = "struct P { v as decimal; }
     main() {
         x as decimal = 1.0d;
         y as decimal = 1.00d;
         p as P = P { v = 1.0d };
         n as int = match x { 1.0d => 42, _ => 0 };
         m as int = match y { 1.0d => 7, _ => 0 };
         k as int = match p { P { v = 1.0d } => 5, _ => 0 };
         print(\"{n} {m} {k}\");
     }";

#[test]
fn a_decimal_match_is_read_the_same_by_the_machine() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, DECIMAL_MATCH).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink).unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");

    let object = dir.join("probe.o");
    fortis::write_object(
        "probe",
        &program,
        &prepared.checked,
        &object,
        &files,
    )
    .expect("объектный файл пишется");

    let program_file = link_object(&object);

    let ran = Command::new(&program_file)
        .output()
        .expect("программа запускается");
    assert!(ran.status.success(), "код {:?}", ran.status.code());
    let printed = String::from_utf8_lossy(&ran.stdout);
    let printed: Vec<&str> = printed.lines().collect();
    assert_eq!(printed, said, "машина напечатала не то же");
    std::fs::remove_dir_all(&dir).ok();
}

/// Scale overflow during pattern comparison must raise the same trap with
/// the same source location.
const DECIMAL_MATCH_OVERFLOW: &str = "main() {
     a as decimal = 99999999999999999999999999999999999999d;
     n as int = match a { 1.0d => 42, _ => 0 };
     print(\"{n}\");
 }";

#[test]
fn a_decimal_match_overflow_traps_the_same() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, DECIMAL_MATCH_OVERFLOW).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink).unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let said = fortis_interp::run(&program, &mut Vec::new());
    let said = said.expect_err("сравнение шкал не влезает");
    assert!(
        format!("{said:?}").contains("ArithmeticOverflow"),
        "ожидалось переполнение шкал: {said:?}"
    );

    let object = dir.join("probe.o");
    fortis::write_object(
        "probe",
        &program,
        &prepared.checked,
        &object,
        &files,
    )
    .expect("объектный файл пишется");

    let program_file = link_object(&object);

    let ran = Command::new(&program_file)
        .output()
        .expect("программа запускается");
    assert_eq!(ran.status.code(), Some(101), "код аварии");
    let said = String::from_utf8_lossy(&ran.stderr);
    assert!(
        said.contains("R1001") && said.contains("ArithmeticOverflow"),
        "{said}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_generic_const_is_read_the_same_by_the_machine() {
    assert_links_and_matches_interp(GENERIC);
}

/// Canonical negative zero for float `.neg()` and `decimal` `.rem()` must
/// match between interpreter and native code.
const FLOAT_NEG_AND_DECIMAL_REM: &str = "main() {
     z as f64 = 0.0;
     f3 as f32 = 0.0;
     d as decimal = 10d;
     dz as decimal = 0d;
     print(\"{z.neg().or(-1.0)} {-z}\");
     print(\"{f3.neg().or(-1.0)} {-f3}\");
     print(\"{d.rem(3d).or(-1d)} {d.rem(dz).or(-1d)}\");
 }";

#[test]
fn float_neg_zero_and_decimal_rem_match_the_interpreter() {
    assert_links_and_matches_interp(FLOAT_NEG_AND_DECIMAL_REM);
}

/// Pattern matching through `MutRef` binds fields by address: `~Pair` and
/// generic `Link<string>`, empty and populated.
const MUTREF_SLOT: &str = "struct Pair { a as int; b as int; }
     struct L { next as mut ~Pair; }
     struct Link<T> { next as mut ~T; }
     main() {
         p as Pair = Pair { a = 1, b = 2 };
         l as mut L = L { next = p };
         r as MutRef<L> = l.mut_ref();
         v as int = match r {
             L { next } => next.then { |q| q.a + q.b }.or(0),
             _ => 0,
         };
         empty as mut Link<string> = Link { next~ };
         er as MutRef<Link<string>> = empty.mut_ref();
         z as int = match er {
             Link { next } => next.then { |s| s.len() }.or(0),
             _ => 0,
         };
         full as mut Link<string> = Link { next = \"abc\" };
         fr as MutRef<Link<string>> = full.mut_ref();
         k as int = match fr {
             Link { next } => next.then { |s| s.len() }.or(0),
             _ => 0,
         };
         print(\"{v} {z} {k}\");
     }";

#[test]
fn a_match_binding_through_mutref_reads_its_field_slot() {
    let said = assert_links_and_matches_interp(MUTREF_SLOT);
    assert_eq!(said, ["3 0 3"]);
}

/// String behind `MutRef`: `.then` and `.ref()` on `MutRef<~string>`, enum
/// fields, and record string fields.
const MUTREF_MAYBE_TEXT: &str =
    include_str!("../../../probes/27_mutref_maybe_text_then.ft");

#[test]
fn a_text_behind_a_mutref_is_read_through_its_handle() {
    let said = assert_links_and_matches_interp(MUTREF_MAYBE_TEXT);
    assert_eq!(said, ["3 4 3 3 3 3"]);
}

#[test]
fn a_post_to_a_handler_without_a_body_is_refused() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "struct Box { n as int; len() as int { return state.n; } }
         cell Keep {
             touch() {
                 b as Box = Box { n = 1 };
                 print(b.len());
             }
         }
         main() {
             k as Cell<Keep> = create Keep();
             k.post().touch();
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    let ran = ran.expect_err("тела у `Keep.touch` нет");
    assert_eq!(ran.name, "Keep.touch");
    assert_eq!(ran.kind, fortis_codegen::Refusal::Form);
    assert!(ran.at.is_some(), "{ran:?}");
    let written = fortis::write_object(
        "probe",
        &program,
        &prepared.checked,
        &dir.join("probe.o"),
        &files,
    );
    let written = written.expect_err("тела у `Keep.touch` нет");
    assert_eq!(written.name, "Keep.touch");
    assert_eq!(written.kind, fortis_codegen::Refusal::Form);
    assert_eq!(written.at, ran.at);
    std::fs::remove_dir_all(&dir).ok();
}

/// Unique temporary directory per test run using an atomic counter so
/// parallel tests never collide on coarse system clocks.
fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("часы идут вперёд")
        .as_nanos();
    let dir =
        std::env::temp_dir().join(format!("fortis-exe-{no}-{turn}"));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn link_object(object: &Path) -> PathBuf {
    let suffix = std::env::consts::EXE_EXTENSION;
    let program = object.with_extension(suffix);
    #[cfg(target_os = "linux")]
    native::link_elf(object, &program);
    #[cfg(not(target_os = "linux"))]
    {
        let runtime = library();
        let beside =
            program.with_file_name(runtime.file_name().unwrap());
        std::fs::copy(&runtime, &beside).unwrap();
        let linked = Command::new(linker())
            .arg(object)
            .arg(beside)
            .arg("-o")
            .arg(&program)
            .output()
            .expect("компоновщик запускается");
        assert!(
            linked.status.success(),
            "{}",
            String::from_utf8_lossy(&linked.stderr)
        );
    }
    program
}

/// Linker used for linking test objects with the runtime library.
#[cfg(not(target_os = "linux"))]
fn linker() -> PathBuf {
    for name in ["clang", "gcc"] {
        let out = Command::new(name).arg("--version").output();
        if out.is_ok_and(|o| o.status.success()) {
            return PathBuf::from(name);
        }
    }
    panic!(
        "no linker found: neither `clang` nor `gcc` is available in PATH"
    );
}

/// Dynamic runtime library so non-MSVC linkers avoid resolving MSVC Rust std symbols.
#[cfg(not(target_os = "linux"))]
fn library() -> PathBuf {
    let root = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("..")
                .join("target")
        })
        .join("debug");
    ["fortis_runtime.dll", "libfortis_runtime.so"]
        .iter()
        .map(|name| root.join(name))
        .find(|path| path.exists())
        .unwrap_or_else(|| {
            panic!(
                "рантайма нет: искали {} и {}; рантайм собирается \
                 вместе с крейтами — учтён ли CARGO_TARGET_DIR?",
                root.join("fortis_runtime.dll").display(),
                root.join("libfortis_runtime.so").display(),
            )
        })
}
#[test]
fn a_program_without_memory_passes_the_ledger_check() {
    let source = "main() { print(42); }";
    let dir = workshop();
    let file = dir.join("probe.ft");
    std::fs::write(&file, source).unwrap();
    let shown = file.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors());
    fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("запуск без утечек");
    std::fs::remove_dir_all(&dir).ok();
}
#[test]
fn a_string_with_substitutions_runs_natively() {
    let source = "main() {
        print(\"Привет, мир!\");
        a as int = 7;
        print(\"ответ: {a}\");
    }";
    let dir = workshop();
    let file = dir.join("probe.ft");
    std::fs::write(&file, source).unwrap();
    let shown = file.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors());
    fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("запуск успешен");
    std::fs::remove_dir_all(&dir).ok();
}
#[test]
fn passes_run_before_the_engine_and_the_object_file() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "main() {
             total as mut int = 0;
             for i in 1..1000 {
                 total = total + i;
             }
             print(total);
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    let object = dir.join("probe.o");
    let written = fortis::write_object(
        "probe",
        &program,
        &prepared.checked,
        &object,
        &files,
    );
    assert!(written.is_ok(), "{:?}", written.err());
    assert!(object.is_file(), "объект после проходов записан");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn string_program_agrees_with_interpreter() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "greet(name as string) as string {
             return \"привет, {name}\";
         }
         main() {
             a as string = greet(\"мир\");
             b as string = a.copy();
             print(a);
             print(b.len());
             print(a == b);
             print(a < \"я\");
             c as string = \"{a}!\";
             print(c);
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");

    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn list_and_range_program_agrees_with_interpreter() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "total(xs as Ref<List<int>>) as int {
             sum as mut int = 0;
             for x in xs {
                 sum = sum + x;
             }
             return sum;
         }
         main() {
             xs as mut List<int> = [1, 2, 3];
             xs.push(4);
             xs[0] = 10;
             print(xs.len());
             print(xs[3]);
             view as Ref<List<int>> = xs.ref();
             print(total(view));
             names as mut List<string> = [\"a\"];
             names.push(\"{xs.len()}\");
             for n in names {
                 print(n);
             }
             ys as List<int> = xs.copy();
             print(ys[0]);
             for i in 0..3 {
                 print(i);
             }
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");

    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn struct_program_agrees_with_interpreter() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "struct Point {
             x as mut int;
             y as int;
         }
         struct Box {
             p as mut Point;
             tag as string;
         }
         main() {
             p as Point = Point { x = 1, y = 2 };
             q as mut Point = p.copy();
             q.x = 9;
             print(\"{p.x} {p.y}\");
             print(\"{q.x} {q.y}\");
             b as mut Box = Box { p = q, tag = \"ящик\" };
             print(\"{b.p.x} {b.tag}\");
             b.p = Point { x = 42, y = 0 };
             print(\"{b.p.x}\");
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");

    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn enum_and_maybe_program_agrees_with_interpreter() {
    let dir = workshop();
    let source = dir.join("main.ft");
    std::fs::write(
        &source,
        "enum Answer {
             Yes,
             No,
             Later(days as int, why as string),
         }
         describe(a as Answer) as string {
             return match a {
                 Answer::Yes => \"да\",
                 Answer::No => \"нет\",
                 Answer::Later(days, why) => \"через {days}: {why}\",
             };
         }
         fallback() as int {
             return 0;
         }
         main() {
             print(describe(Answer::Yes));
             later as Answer =
                 Answer::Later { days = 3, why = \"занят\" };
             desc as string = describe(later);
             print(desc);
             found as ~int = 7;
             a as int = found.or_else { fallback() };
             print(\"{a}\");
             none_from as List<int> = []; none as ~int =
             none_from.first();
             b as int = none.or_else { fallback() };
             print(\"{b}\");
         }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let mut said: Vec<String> = Vec::new();
    fortis_interp::run(&program, &mut said).expect("без аварий");

    let ran = fortis::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    std::fs::remove_dir_all(&dir).ok();
}

/// Execute natively: no refusal and clean exit accounting (`I1003` double
/// free, `I1004` leaked block both fail the test).
fn runs_natively(name: &str, text: &str) {
    let dir = workshop();
    let source = dir.join("main.ft");
    std::fs::write(&source, text).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| {
            panic!("{name}: {:?}", sink.diagnostics())
        });
    let ran =
        fortis::run_native(name, &program, &prepared.checked, &files);
    assert!(ran.is_ok(), "{name}: {:?}", ran.err());
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn owned_memory_is_freed_exactly_once() {
    let cases = [
        ("record", r#"struct Named {
    tag as u8;
    name as string;
}
main() {
    xs as mut List<Named> = [];
    xs.push(Named { tag = 1, name = "{1}a" });
    xs[0] = Named { tag = 2, name = "{2}b" };
    view as Ref<List<Named>> = xs.ref();
    for x in view {
        print(x.name);
    }
    y as string = xs[0].name;
    print(y);
}"#),
        ("variant", r#"enum Mark {
    One(f as u8, s as string),
    Two
}
main() {
    m as Mark = Mark::One { f = 1, s = "{2}s" };
    t as string = match m {
        Mark::One(f, s) => s,
        Mark::Two => "",
    };
    print(t);
}"#),
        ("map", r#"main() {
    m as mut Map<string, string> = Map();
    m.put("{1}a", "{2}b");
    m.put("{1}a", "{3}c");
    view as Ref<Map<string, string>> = m.ref();
    spare as string = "-";
    dash as Ref<string> = spare.ref();
    for k in view {
        print("{k} {view.get(k).or(dash)}");
    }
}"#),
        ("chain", r#"entity Node {
    val as int;
    next as mut ~Node;
}
main() {
    a as mut Node = Node { val = 1, next~ };
    a.next = Node { val = 2, next~ };
    rest as ~Node = a.next;
    print(rest.then { |n| n.val }.or(0));
}"#),
        ("ring", r#"enum Chain {
    Link(n as int, next as ~Chain),
    End
}
main() {
    c as Chain = Chain::Link { n = 1, next = Chain::End };
    d as Chain = Chain::Link { n = 2, next = c };
    _e as Chain = Chain::Link { n = 3, next~ };
    k as int = match d {
        Chain::Link(n, next) => next.then { |_r| n + 1 }.or(n),
        Chain::End => 0,
    };
    print(k);
}"#),
        ("mutual_ring", r#"enum ChainA {
    Link(n as int, next as ~ChainB),
    End
}
enum ChainB {
    Step(chain as ChainA)
}
main() {
    a0 as ChainA = ChainA::End;
    b0 as ChainB = ChainB::Step { chain = a0 };
    a1 as ChainA = ChainA::Link { n = 10, next = b0 };
    b1 as ChainB = ChainB::Step { chain = a1 };
    a2 as ChainA = ChainA::Link { n = 20, next = b1 };
    k as int = match a2 {
        ChainA::Link(_, next) => next.then { |b|
            match b {
                ChainB::Step(chain) => match chain {
                    ChainA::Link(n, _) => n,
                    ChainA::End => 0,
                },
            }
        }.or(0),
        ChainA::End => 0,
    };
    print(k);
}"#),
        ("defaults", r#"entity Bag {
    n as int = 7;
    names as mut List<string> = [];
}
main() {
    b as mut Bag = Bag {};
    b.names.push("{1}a");
    print("{b.n} {b.names.len()}");
}"#),
        ("wide", r#"struct Q {
    a as string;
    b as int;
    c as int;
    d as int;
    e as int;
}
pick(n as int) as ~Q {
    k as int = n.when { |v| v > 0 }.or_return();
    return Q { a = "{k}", b = 2, c = 3, d = 4, e = k };
}
main() {
    q as ~Q = pick(5);
    print(q.then { |v| v.e }.or(0));
}"#),
        ("overwrite", r#"pick(xs as Ref<List<string>>) as string {
    best as mut string = "";
    for x in xs {
        best = x.copy();
    }
    return best;
}
main() {
    xs as List<string> = ["{1}a", "{2}b"];
    view as Ref<List<string>> = xs.ref();
    print(pick(view));
}"#),
    ];
    for (name, text) in cases {
        runs_natively(name, text);
    }
}

#[cfg(all(windows, target_env = "msvc"))]
mod static_program {
    use super::*;
    use std::process::Output;

    /// Write source into an isolated directory with no runtime beside it.
    fn written(text: &str) -> (PathBuf, PathBuf) {
        let dir = workshop();
        let source = dir.join("probe.ft");
        std::fs::write(&source, text).unwrap();
        (dir, source)
    }

    fn compiler(command: &str, source: &Path) -> Output {
        Command::new(env!("CARGO_BIN_EXE_fortis"))
            .arg(command)
            .arg(source)
            .output()
            .expect("компилятор запускается")
    }

    fn built(source: &Path) -> PathBuf {
        let said = compiler("build", source);
        assert!(
            said.status.success(),
            "программа не собрана. На этой цели сам cargo компонует \
             через link.exe, так что его нехватка значит неисправную \
             установку Visual Studio или Windows SDK: {}",
            String::from_utf8_lossy(&said.stderr)
        );
        source.with_extension("exe")
    }

    /// Run the executable standalone with empty `PATH` and no adjacent runtime.
    fn alone(exe: &Path) -> Output {
        Command::new(exe)
            .current_dir(exe.parent().unwrap())
            .env("PATH", "")
            .output()
            .expect("программа запускается")
    }

    /// Stdout, stderr, and exit code match `fortis run`.
    fn agrees_with_run(text: &str) -> Output {
        let (dir, source) = written(text);
        let run = compiler("run", &source);
        let ran = alone(&built(&source));
        assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
        assert_eq!(ran.stdout, run.stdout, "{ran:?}");
        assert_eq!(ran.stderr, run.stderr, "{ran:?}");
        std::fs::remove_dir_all(&dir).ok();
        ran
    }

    #[test]
    fn the_program_runs_without_the_runtime_library_beside_it() {
        let (dir, source) = written(SOURCE);
        let shown = source.to_string_lossy().to_string();
        let mut sink = Sink::new();
        let (files, program) = fortis::load(&shown, &mut sink);
        let program = program.expect("читается");
        let prepared = fortis::prepare(&program, &mut sink)
            .unwrap_or_else(|| {
                panic!("собрано: {:?}", sink.diagnostics())
            });
        let mut said: Vec<String> = Vec::new();
        fortis_interp::run(&program, &mut said).expect("без аварий");
        let exe = dir.join("probe.exe");
        fortis::build_executable(
            "probe",
            &program,
            &prepared.checked,
            &files,
            &exe,
        )
        .expect("на цели MSVC без link.exe установка неисправна");

        let mut left: Vec<String> = std::fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        left.sort();
        assert_eq!(left, ["probe.exe", "probe.ft"]);

        let ran = alone(&exe);
        assert!(ran.status.success(), "код {:?}", ran.status.code());
        let printed = String::from_utf8_lossy(&ran.stdout);
        let printed: Vec<&str> = printed.lines().collect();
        assert_eq!(printed, said, "машина напечатала не то же");

        let image = std::fs::read(&exe).unwrap();
        for name in ["fortis_runtime.dll", "VCRUNTIME140", "ucrtbase"] {
            let name = name.as_bytes();
            assert!(
                !image.windows(name.len()).any(|at| at == name),
                "программа зависит от {}",
                String::from_utf8_lossy(name)
            );
        }
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn strings_and_composites_print_as_under_the_interpreter() {
        agrees_with_run(
            "struct Point {
                 x as int;
                 tag as string;
             }
             main() {
                 p as Point = Point { x = 7, tag = \"точка\" };
                 print(\"{p.x} {p.tag}\");
                 xs as mut List<string> = [\"а\"];
                 xs.push(\"{p.x} б\");
                 for x in xs {
                     print(x);
                 }
             }",
        );
    }

    #[test]
    fn quoted_composite_text_has_exact_native_output() {
        let ran = agrees_with_run(
            r#"struct Note { text as string; mark as char; }
               main() {
                   n as Note = Note {
                       text = "a, b", mark = 'ю'
                   };
                   xs as List<string> = [
                       "", "a\"b", "c\\d", "e\nf", "\{g\}", "😀"
                   ];
                   print(n);
                   print(xs);
                   print("{xs}");
                   shown as string = "{xs}";
                   print(shown);
                   print(xs[1]);
               }"#,
        );
        assert!(ran.status.success(), "{ran:?}");
        let list = r#"["", "a\"b", "c\\d", "e\nf", "\{g\}", "😀"]"#;
        let expected = format!(
            "Note {{ text = \"a, b\", mark = 'ю' }}\n\
             {list}\n{list}\n{list}\na\"b\n"
        );
        assert_eq!(ran.stdout, expected.as_bytes());
    }

    #[test]
    fn a_trap_stops_the_program_with_code_101_and_its_place() {
        let ran = agrees_with_run(
            "main() {
                 print(\"до\");
                 xs as List<int> = [];
                 print(xs[0]);
             }",
        );
        assert_eq!(ran.status.code(), Some(101));
        let said = String::from_utf8_lossy(&ran.stderr);
        assert!(said.contains("runtime trap[R1004]"), "{said}");
        assert!(said.contains("probe.ft:4"), "{said}");
    }

    #[test]
    fn deep_recursion_stops_with_the_language_limit() {
        let ran = agrees_with_run(&deep_recursion());
        assert_eq!(ran.status.code(), Some(101));
        let said = String::from_utf8_lossy(&ran.stderr);
        assert!(said.contains("StackLimitExceeded"), "{said}");
    }

    /// Recursion with hundreds of strings per frame up to the language limit.
    fn deep_recursion() -> String {
        let mut wide = String::new();
        for no in 0..300 {
            wide.push_str(&format!("_s{no} as string = \"{{n}}\";\n"));
        }
        format!(
            "deep(n as int) as int {{
                 if n < 0 {{
                     return n;
                 }}
                 {wide}
                 return deep(n + 1);
             }}
             main() {{
                 print(deep(0));
             }}"
        )
    }
}
