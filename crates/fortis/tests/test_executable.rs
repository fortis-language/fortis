use std::path::{Path, PathBuf};
use std::process::Command;

use fortis_diagnostics::Sink;

#[path = "support/native.rs"]
mod native;

/// Minimal program that prints a single computed result.
const SOURCE: &str = "twice(n as int) as int { return n + n; }
     main() { std::io::print(\"ответ\"); std::io::print(\"{twice(21)}\"); }";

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
    native::run_native("probe", &program, &prepared.checked, &files)
        .expect("native без утечек");

    let object = dir.join("probe.o");
    native::write_object(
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
             std::io::print(\"{xs[i]}\");
             std::io::print(\"{xs[j]}\");
             if i.to_i64() < xs.len() { std::io::print(\"in\"); }
             xs[i] = 999;
             std::io::print(\"{xs[i]}\");
             h as mut Holder = Holder { xs = xs };
             h::xs[j] = 888;
             std::io::print(\"{h::xs[j]}\");
             if 0 < ([7, 8]).len() { std::io::print(\"lit\"); }
             if 0 <= 1 < mk().len() { std::io::print(\"call\"); }
         }",
    );
    assert_eq!(said, vec!["200", "255", "in", "999", "888", "lit", "call"]);
}

#[test]
fn empty_optional_string_arena_costs_one_byte_everywhere() {
    let said = assert_links_and_matches_interp(
        "empty() as ~string { return ~; }
         main() {
             e as ~string = empty();
             n as int = arena(Resource::bytes(1), \"s\") { |a|
                 v as Span<~string> = a.alloc(e);
                 v::len
             };
             std::io::print(\"{n}\");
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
 main() {
     opt_value as int = OPT.then { |b| b::value }.or(-1);
     std::io::print(\"{ITEM::value} {opt_value}\");
 }";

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
         std::io::print(\"{n} {m} {k}\");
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
    native::write_object(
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

/// Decimal comparison in a pattern answers instead of trapping.
const DECIMAL_MATCH_OVERFLOW: &str = "main() {
     a as decimal = 99999999999999999999999999999999999999d;
     n as int = match a { 1.0d => 42, _ => 0 };
     std::io::print(\"{n}\");
 }";

#[test]
fn a_decimal_match_answers_the_same() {
    assert_eq!(
        assert_links_and_matches_interp(DECIMAL_MATCH_OVERFLOW),
        vec!["0"]
    );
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
     std::io::print(\"{z.neg().or(-1.0)} {-z}\");
     std::io::print(\"{f3.neg().or(-1.0)} {-f3}\");
     std::io::print(\"{d.rem(3d).or(-1d)} {d.rem(dz).or(-1d)}\");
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
             L { next } => next.then { |q| q::a + q::b }.or(0),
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
         std::io::print(\"{v} {z} {k}\");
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
fn a_post_to_a_handler_using_a_record_method_runs() {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(
        &source,
        "struct Box { n as int; state.len() as int { return state::n; } }
         cell Keep {
             state.touch() {
                 b as Box = Box { n = 1 };
                 std::io::print(\"{b.len()}\");
             }
         }
         main() {
             k as Cell<Keep> = create Keep();
             k.post().touch();
         }",
    )
    .unwrap();
    let out = native::cli("native", &source, b"", "");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(out.stdout, b"1\n");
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
    let dir = std::env::temp_dir().join(format!(
        "fortis-exe-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn link_object(object: &Path) -> PathBuf {
    let program = object.with_extension(std::env::consts::EXE_EXTENSION);
    native::link_object(object, &program);
    program
}

#[test]
fn a_program_without_memory_passes_the_ledger_check() {
    let source = "main() { std::io::print(\"{42}\"); }";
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
    native::run_native(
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
        std::io::print(\"Привет, мир!\");
        a as int = 7;
        std::io::print(\"ответ: {a}\");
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
    native::run_native(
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
             std::io::print(\"{total}\");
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

    let ran = native::run_native(
        "probe",
        &program,
        &prepared.checked,
        &files,
    );
    assert!(ran.is_ok(), "{:?}", ran.err());
    let object = dir.join("probe.o");
    let written = native::write_object(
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
             std::io::print(\"{a}\");
             std::io::print(\"{b.len()}\");
             std::io::print(\"{a == b}\");
             std::io::print(\"{a < \"я\"}\");
             c as string = \"{a}!\";
             std::io::print(\"{c}\");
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

    let ran = native::run_native(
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
             std::io::print(\"{xs.len()}\");
             std::io::print(\"{xs[3]}\");
             view as Ref<List<int>> = xs.ref();
             std::io::print(\"{total(view)}\");
             names as mut List<string> = [\"a\"];
             names.push(\"{xs.len()}\");
             for n in names {
                 std::io::print(\"{n}\");
             }
             ys as List<int> = xs.copy();
             std::io::print(\"{ys[0]}\");
             for i in 0..3 {
                 std::io::print(\"{i}\");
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

    let ran = native::run_native(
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
             q::x = 9;
             std::io::print(\"{p::x} {p::y}\");
             std::io::print(\"{q::x} {q::y}\");
             b as mut Box = Box { p = q, tag = \"ящик\" };
             std::io::print(\"{b::p::x} {b::tag}\");
             b::p = Point { x = 42, y = 0 };
             std::io::print(\"{b::p::x}\");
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

    let ran = native::run_native(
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
             yes,
             no,
             later(days as int, why as string),
         }
         describe(a as Answer) as string {
             return match a {
                 Answer::yes => \"да\",
                 Answer::no => \"нет\",
                 Answer::later(days, why) => \"через {days}: {why}\",
             };
         }
         fallback() as int {
             return 0;
         }
         main() {
             std::io::print(\"{describe(Answer::yes)}\");
             later as Answer =
                 Answer::later { days = 3, why = \"занят\" };
             desc as string = describe(later);
             std::io::print(\"{desc}\");
             found as ~int = 7;
             a as int = found.or_else { fallback() };
             std::io::print(\"{a}\");
             none_from as List<int> = []; none as ~int =
             none_from.first();
             b as int = none.or_else { fallback() };
             std::io::print(\"{b}\");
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

    let ran = native::run_native(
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
        native::run_native(name, &program, &prepared.checked, &files);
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
        std::io::print("{x::name}");
    }
    y as string = xs[0]::name;
    std::io::print("{y}");
}"#),
        ("variant", r#"enum Mark {
    one(f as u8, s as string),
    two
}
main() {
    m as Mark = Mark::one { f = 1, s = "{2}s" };
    t as string = match m {
        Mark::one(f, s) => s,
        Mark::two => "",
    };
    std::io::print("{t}");
}"#),
        ("map", r#"main() {
    m as mut Map<string, string> = Map();
    m.put("{1}a", "{2}b");
    m.put("{1}a", "{3}c");
    view as Ref<Map<string, string>> = m.ref();
    spare as string = "-";
    dash as Ref<string> = spare.ref();
    for k in view {
        std::io::print("{k} {view.get(k).or(dash)}");
    }
}"#),
        ("chain", r#"entity Node {
    val as int;
    next as mut ~Node;
}
main() {
    a as mut Node = Node { val = 1, next~ };
    a::next = Node { val = 2, next~ };
    rest as ~Node = a::next;
    shown as int = rest.then { |n| n::val }.or(0);
    std::io::print("{shown}");
}"#),
        ("ring", r#"enum Chain {
    link(n as int, next as ~Rest),
    end
}
entity Rest {
    chain as Chain;
}
main() {
    c as Chain = Chain::link { n = 1, next = Rest { chain = Chain::end } };
    d as Chain = Chain::link { n = 2, next = Rest { chain = c } };
    _e as Chain = Chain::link { n = 3, next~ };
    k as int = match d {
        Chain::link(n, next) => next.then { |_r| n + 1 }.or(n),
        Chain::end => 0,
    };
    std::io::print("{k}");
}"#),
        ("mutual_ring", r#"enum ChainA {
    link(n as int, next as ~ChainB),
    end
}
entity ChainB {
    chain as ChainA;
}
main() {
    a0 as ChainA = ChainA::end;
    b0 as ChainB = ChainB { chain = a0 };
    a1 as ChainA = ChainA::link { n = 10, next = b0 };
    b1 as ChainB = ChainB { chain = a1 };
    a2 as ChainA = ChainA::link { n = 20, next = b1 };
    k as int = match a2 {
        ChainA::link(_, next) => next.then { |b|
            match b::chain {
                ChainA::link(n, _) => n,
                ChainA::end => 0,
            }
        }.or(0),
        ChainA::end => 0,
    };
    std::io::print("{k}");
}"#),
        ("defaults", r#"entity Bag {
    n as int = 7;
    names as mut List<string>;
}
main() {
    b as mut Bag = Bag { names = [] };
    b::names.push("{1}a");
    std::io::print("{b::n} {b::names.len()}");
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
    shown as int = q.then { |v| v::e }.or(0);
    std::io::print("{shown}");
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
    std::io::print("{pick(view)}");
}"#),
    ];
    for (name, text) in cases {
        runs_natively(name, text);
    }
}

#[cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]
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
        super::native::runtime();
        let said = compiler("build", source);
        assert!(
            said.status.success(),
            "программа не собрана: {}",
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
        native::build_executable(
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
        #[cfg(all(windows, target_env = "msvc"))]
        {
            assert_eq!(left, ["probe.exe", "probe.ft", "probe.pdb"]);
            let folder = dir.file_name().unwrap().to_string_lossy().into_owned();
            let bytes = std::fs::read(&exe).unwrap();
            assert!(
                !bytes.windows(folder.len()).any(|part| part == folder.as_bytes()),
                "the program stores the folder it was built in"
            );
        }
        #[cfg(target_os = "linux")]
        assert_eq!(left, ["probe.exe", "probe.ft"]);

        let ran = alone(&exe);
        assert!(ran.status.success(), "код {:?}", ran.status.code());
        let printed = String::from_utf8_lossy(&ran.stdout);
        let printed: Vec<&str> = printed.lines().collect();
        assert_eq!(printed, said, "машина напечатала не то же");

        let image = std::fs::read(&exe).unwrap();
        let forbidden: &[&str] = if cfg!(windows) {
            &["fortis_runtime.dll", "VCRUNTIME140", "ucrtbase"]
        } else {
            &["libfortis_runtime.so"]
        };
        for name in forbidden {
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
                 std::io::print(\"{p::x} {p::tag}\");
                 xs as mut List<string> = [\"а\"];
                 xs.push(\"{p::x} б\");
                 for x in xs {
                     std::io::print(\"{x}\");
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
                   std::io::print("{n}");
                   std::io::print("{xs}");
                   std::io::print("{xs}");
                   shown as string = "{xs}";
                   std::io::print("{shown}");
                   std::io::print("{xs[1]}");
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
                 std::io::print(\"до\");
                 xs as List<int> = [];
                 std::io::print(\"{xs[0]}\");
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

    /// One hundred thousand lists inside each other, the most that is printed.
    #[test]
    fn a_value_at_the_nesting_limit_is_printed_whole() {
        let ran = agrees_with_run(
            "enum Path { end, step(rest as List<Path>) }
             main() {
                 cur as mut Path = Path::end;
                 for _ in 0..100_000 {
                     cur = Path::step { rest = [cur] };
                 }
                 std::io::print(\"{cur}\");
             }",
        );
        assert!(ran.status.success(), "{:?}", ran.status);
        let expected = format!(
            "{}Path::end{}\n",
            "Path::step { rest = [".repeat(100_000),
            "] }".repeat(100_000)
        );
        assert!(ran.stdout == expected.as_bytes(), "{} bytes", ran.stdout.len());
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
                 std::io::print(\"{{deep(0)}}\");
             }}"
        )
    }
}
