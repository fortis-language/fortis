#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;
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
        "lang-io-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compiler(command: &str, source: &Path, input: &[u8]) -> Output {
    native::cli(command, source, input, "")
}

/// Run one source through the VM and the linked executable; exit code, streams, and output match.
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

const BYTES: &str = "report(v as ~u8) {
    v.then { |b| std::io::print(\"byte: {b}\"); }
     .or_else { std::io::print(\"byte: eof\"); };
}
main() {
    report(std::io::byte());
    report(std::io::byte());
}";

/// `byte` consumes exactly one byte and does not read past EOF.
#[test]
fn a_byte_and_its_end_agree_three_ways() {
    let ran = three_ways(BYTES, b"A");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "byte: 65\nbyte: eof\n");
}

const BAD_CHAR: &str = "main() {
    bad as ~(~char) = std::io::char();
    bad.then { |inner|
        inner.then { |c| std::io::print(\"char: {c}\"); }
             .or_else { std::io::print(\"char: invalid\"); };
    }.or_else { std::io::print(\"char: eof\"); };
    after as ~u8 = std::io::byte();
    after.then { |b| std::io::print(\"after: {b}\"); }
         .or_else { std::io::print(\"after: eof\"); };
}";

/// `C3 41`: only `C3` is consumed, leaving `A` for the next read.
#[test]
fn a_bad_continuation_keeps_the_next_byte_three_ways() {
    let ran = three_ways(BAD_CHAR, &[0xC3, b'A']);
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "char: invalid\nafter: 65\n");
}

const CURSOR: &str = "main() {
    l as ~(~string) = std::io::line(Resource::bytes(5));
    l.then { |inner|
        inner.then { |s| std::io::print(\"line: {s}\"); }
             .or_else { std::io::print(\"line: long\"); };
    }.or_else { std::io::print(\"line: eof\"); };
    b as ~u8 = std::io::byte();
    b.then { |x| std::io::print(\"byte: {x}\"); }
     .or_else { std::io::print(\"byte: eof\"); };
    c as ~(~char) = std::io::char();
    c.then { |inner|
        inner.then { |x| std::io::print(\"char: {x}\"); }
             .or_else { std::io::print(\"char: bad\"); };
    }.or_else { std::io::print(\"char: eof\"); };
    k as ~List<u8> = std::io::chunk(Resource::bytes(2));
    k.then { |xs| std::io::print(\"chunk: {xs.len()}\"); }
     .or_else { std::io::print(\"chunk: eof\"); };
}";

/// `line`, `byte`, `char`, and `chunk` share a single cursor.
#[test]
fn one_cursor_is_shared_by_all_readers_three_ways() {
    let ran = three_ways(CURSOR, b"AB\nA\xD0\x96CD");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "line: AB\nbyte: 65\nchar: Ж\nchunk: 2\n");
}

const LIMITS: &str = "main() {
    chunk as ~List<u8> = std::io::chunk(Resource::bytes(-5));
    chunk.then { |xs| std::io::print(\"chunk-neg: {xs.len()}\"); }
         .or_else { std::io::print(\"chunk-neg: eof\"); };
    exact as ~List<u8> = std::io::exact(Resource::bytes(-5));
    exact.then { |xs| std::io::print(\"exact-neg: {xs.len()}\"); }
         .or_else { std::io::print(\"exact-neg: eof\"); };
    big as ~List<u8> =
        std::io::chunk(Resource::bytes(9223372036854775807));
    big.then { |xs| std::io::print(\"chunk-max: {xs.len()}\"); }
       .or_else { std::io::print(\"chunk-max: eof\"); };
    end as ~List<u8> =
        std::io::bytes_to_end(Resource::bytes(9223372036854775807));
    end.then { |xs| std::io::print(\"end-max: {xs.len()}\"); }
       .or_else { std::io::print(\"end-max: bad\"); };
}";

/// Negative limit yields zero bytes; `i64::MAX` avoids preallocation.
#[test]
fn resource_limits_agree_three_ways() {
    let ran = three_ways(LIMITS, b"AB");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(
        said,
        "chunk-neg: 0\nexact-neg: 0\nchunk-max: 2\nend-max: 0\n"
    );
}

const TO_END_NEG: &str = "main() {
    end as ~List<u8> = std::io::bytes_to_end(Resource::bytes(-5));
    end.then { |xs| std::io::print(\"end-neg: {xs.len()}\"); }
       .or_else { std::io::print(\"end-neg: bad\"); };
}";

/// `bytes_to_end` with a zero limit rejects non-empty input.
#[test]
fn to_end_with_zero_limit_agrees_three_ways() {
    let ran = three_ways(TO_END_NEG, b"AB");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "end-neg: bad\n");
}

const WRITES: &str = "use std::io;
main() {
    std::io::write(\"out1|\");
    std::io::write(\"out2\\n\");
    std::io::write_error(\"err1|\");
    std::io::print_error(\"err2\");
    std::io::print(\"line\");
}";

/// `write`, `write_error`, and `print_error`: exact bytes with no extra `\n`.
#[test]
fn writes_to_both_streams_agree_three_ways() {
    let ran = three_ways(WRITES, b"");
    assert!(ran.status.success(), "{ran:?}");
    let out = String::from_utf8_lossy(&ran.stdout);
    let err = String::from_utf8_lossy(&ran.stderr);
    assert_eq!(out, "out1|out2\nline\n");
    assert_eq!(err, "err1|err2\n");
}

const TO_END_NESTED: &str = "main() {
    result as ~List<u8> = std::io::bytes_to_end(Resource::bytes(3));
    result.then { |data|
        first as ~u8 = data.at(0);
        first.then { |a|
            std::io::print(\"to end: {data.len()} {a}\");
        }~;
    }~;
}";

/// A `.then` parameter discarded by a nested branch is freed.
#[test]
fn to_end_nested_then_agrees_three_ways() {
    let empty = three_ways(TO_END_NESTED, b"");
    assert!(empty.status.success(), "{empty:?}");
    assert!(empty.stdout.is_empty(), "{empty:?}");
    let one = three_ways(TO_END_NESTED, b"A");
    assert!(one.status.success(), "{one:?}");
    assert_eq!(String::from_utf8_lossy(&one.stdout), "to end: 1 65\n");
}

/// `print` writes the pieces of a text and the parts of a value to the stream.
#[test]
fn print_builds_no_string() {
    let source = r#"
show(n as int, f as float, xs as Ref<List<string>>) (no_alloc) {
    std::io::print("n = {n}, f = {f}, xs = {xs}");
    std::io::print("{f}");
    std::io::print("{xs}");
}

main() {
    long as mut string = "\"0123456789\"\\";
    for _i in 0..5 {
        long = "{long}{long}";
    }
    xs as List<string> = ["a", long, ""];
    view as Ref<List<string>> = xs.ref();
    show(1, 0.5, view);
}
"#;
    cells::three_ways(source, 0);
    let llvm = cells::run_compiler("llvm", source);
    let llvm = String::from_utf8(llvm.stdout).unwrap();
    for name in ["@ft.f1(", "@ft.put_quoted(", "@ft.put_float("] {
        let body = llvm
            .split("\ndefine ")
            .find(|part| part.lines().next().unwrap().contains(name))
            .unwrap_or_else(|| panic!("no {name} in\n{llvm}"));
        let body = body.split("\n}").next().unwrap();
        assert!(
            !body.contains("@fortis_alloc") && !body.contains("@ft.text_new"),
            "{body}"
        );
    }
}
