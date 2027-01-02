#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

fn workshop() -> PathBuf {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "fortis-text-{}-{}",
        std::process::id(),
        turn
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_case(src: &str) -> PathBuf {
    let dir = workshop();
    std::fs::write(dir.join("main.ft"), src).unwrap();
    dir
}

fn set_log(cmd: &mut Command, level: Option<&str>) {
    cmd.env_remove("FORTIS_LOG");
    if let Some(level) = level {
        cmd.env("FORTIS_LOG", level);
    }
}

fn run_vm(dir: &Path, log: Option<&str>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
    cmd.current_dir(dir).arg("run").arg("main.ft")
        .args(["--allow", "debug_left"]);
    set_log(&mut cmd, log);
    cmd.output().unwrap()
}

fn build_native(dir: &Path, opt: &str, log: Option<&str>) -> Output {
    native::runtime();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
    cmd.current_dir(dir).arg("build").arg("main.ft")
        .args(["--allow", "debug_left"])
        .env("FORTIS_OPT", opt);
    set_log(&mut cmd, log);
    cmd.output().unwrap()
}

fn run_exe(dir: &Path, log: Option<&str>) -> Output {
    let exe = dir.join("main.exe");
    let mut cmd = Command::new(exe);
    cmd.current_dir(dir).env("FORTIS_CHECK_LEAKS", "1");
    set_log(&mut cmd, log);
    cmd.output().unwrap()
}

fn text(out: &[u8]) -> String {
    String::from_utf8_lossy(out).into_owned()
}

/// Replaces each UTC timestamp of a diagnostic log line with `<time>`.
fn mask_time(stderr: &str) -> String {
    let mut out = Vec::new();
    for line in stderr.lines() {
        let b = line.as_bytes();
        assert!(b.len() >= 25, "short log line: {line:?}");
        for (i, ok) in [
            b[0..4].iter().all(u8::is_ascii_digit),
            b[4] == b'-',
            b[5..7].iter().all(u8::is_ascii_digit),
            b[7] == b'-',
            b[8..10].iter().all(u8::is_ascii_digit),
            b[10] == b'T',
            b[11..13].iter().all(u8::is_ascii_digit),
            b[13] == b':',
            b[14..16].iter().all(u8::is_ascii_digit),
            b[16] == b':',
            b[17..19].iter().all(u8::is_ascii_digit),
            b[19] == b'.',
            b[20..23].iter().all(u8::is_ascii_digit),
            b[23] == b'Z',
            b[24] == b' ',
        ]
        .into_iter()
        .enumerate()
        {
            assert!(ok, "bad timestamp part {i}: {line:?}");
        }
        out.push(format!("<time> {}", &line[25..]));
    }
    let mut joined = out.join("\n");
    if stderr.ends_with('\n') {
        joined.push('\n');
    }
    joined
}

const LOG_PROGRAM: &str = "use std::log;\n\
main() {\n    \
    x as int = 7;\n    \
    log::info(\"hello {x}\");\n    \
    log::warn(\"middle\");\n    \
    log::error(\"last\");\n\
}\n";

#[test]
fn log_lines_mask_the_time_and_agree_across_backends() {
    let dir = write_case(LOG_PROGRAM);
    let cases: [(Option<&str>, &str); 4] = [
        (
            None,
            "<time> INFO  hello 7\n\
             <time> WARN  middle\n\
             <time> ERROR last\n",
        ),
        (
            Some(""),
            "<time> INFO  hello 7\n\
             <time> WARN  middle\n\
             <time> ERROR last\n",
        ),
        (
            Some("warn"),
            "<time> WARN  middle\n\
             <time> ERROR last\n",
        ),
        (Some("error"), "<time> ERROR last\n"),
    ];
    for (level, want) in cases {
        let vm = run_vm(&dir, level);
        assert_eq!(vm.status.code(), Some(0), "{vm:?}");
        assert!(vm.stdout.is_empty(), "{vm:?}");
        let vm_err = mask_time(&text(&vm.stderr));
        assert_eq!(vm_err, want, "level={level:?}");

        let opts = if level.is_none() {
            &["0", "2"][..]
        } else {
            &["2"][..]
        };
        for opt in opts {
            let built = build_native(&dir, opt, None);
            assert!(
                built.status.success(),
                "-O{opt}: {:?}",
                text(&built.stderr)
            );
            assert!(
                built.stderr.is_empty(),
                "-O{opt}: {}",
                text(&built.stderr)
            );
            let ran = run_exe(&dir, level);
            assert_eq!(ran.status.code(), Some(0), "-O{opt}: {ran:?}");
            assert!(ran.stdout.is_empty(), "-O{opt}: {ran:?}");
            assert_eq!(
                mask_time(&text(&ran.stderr)),
                want,
                "-O{opt}, level={level:?}"
            );
        }
    }
    std::fs::remove_dir_all(&dir).ok();
}

const BAD_LOG_PROGRAM: &str = "use std::log;\n\
test smoke {\n    \
    log::warn(\"test-body\");\n\
}\n\
main() {\n    \
    std::io::print(\"main-ran\");\n    \
    log::info(\"main-log\");\n\
}\n";

#[test]
fn a_bad_log_level_stops_before_main_and_before_checks() {
    let dir = write_case(BAD_LOG_PROGRAM);
    let want = "error: FORTIS_LOG=`wran` is not a log level: \
                expected error, warn or info\n";

    let vm = run_vm(&dir, Some("wran"));
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert!(vm.stdout.is_empty(), "{vm:?}");
    assert_eq!(text(&vm.stderr), want);

    let built = build_native(&dir, "0", Some("wran"));
    assert!(built.status.success(), "{built:?}");
    assert!(
        built.stderr.is_empty(),
        "{}",
        text(&built.stderr)
    );
    let ran = run_exe(&dir, Some("wran"));
    assert_eq!(ran.status.code(), Some(101), "{ran:?}");
    assert!(ran.stdout.is_empty(), "{ran:?}");
    assert_eq!(text(&ran.stderr), want);

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
    cmd.current_dir(&dir).arg("test").arg("main.ft")
        .args(["--allow", "debug_left"])
        .env("FORTIS_LOG", "wran");
    let checked = cmd.output().unwrap();
    assert_eq!(checked.status.code(), Some(101), "{checked:?}");
    assert!(checked.stdout.is_empty(), "{checked:?}");
    assert_eq!(text(&checked.stderr), want);

    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn only_a_reachable_log_call_reads_the_environment() {
    let dead = write_case(
        "use std::log;\n\
         public never() (io, time, no_alloc) {\n    \
             log::info(\"never\");\n\
         }\n\
         main() {\n    \
             std::io::print(\"ok\");\n\
         }\n",
    );
    let vm = run_vm(&dead, Some("bad"));
    assert_eq!(vm.status.code(), Some(0), "{vm:?}");
    assert_eq!(text(&vm.stdout), "ok\n");
    let built = build_native(&dead, "0", None);
    assert!(built.status.success(), "{built:?}");
    let ran = run_exe(&dead, Some("bad"));
    assert_eq!(ran.status.code(), Some(0), "{ran:?}");
    assert_eq!(text(&ran.stdout), "ok\n");
    std::fs::remove_dir_all(&dead).ok();

    let method = "use std::log;\n\
         struct L {\n    \
             n as int;\n    \
             state.say() (io, time, no_alloc) {\n        \
                 log::warn(\"method\");\n        \
                 std::io::print(\"{state::n}\");\n    \
             }\n\
         }\n\
         main() {\n    \
             l as L = L { n = 1 };\n    \
             l.say();\n\
         }\n";
    let field_default = "use std::log;\n\
         struct Hook {\n    \
             said as (Text) as () = log::warn;\n\
         }\n\
         main() {\n    \
             h as Hook = Hook {};\n    \
             h::said(\"hook\");\n\
         }\n";
    for source in [method, field_default] {
        let dir = write_case(source);
        let vm = run_vm(&dir, Some("bad"));
        assert_eq!(vm.status.code(), Some(101), "{vm:?}");
        assert!(vm.stdout.is_empty(), "{vm:?}");
        assert!(text(&vm.stderr).contains("is not a log level"));
        let built = build_native(&dir, "0", None);
        assert!(built.status.success(), "{built:?}");
        let ran = run_exe(&dir, Some("bad"));
        assert_eq!(ran.status.code(), Some(101), "{ran:?}");
        assert_eq!(text(&ran.stderr), text(&vm.stderr));
        std::fs::remove_dir_all(&dir).ok();
    }
}

const DEBUG_PROGRAM: &str = "use std::io;\n\
f(t as Text) (io, no_alloc) {\n    \
    io::debug(t);\n\
}\n\
main() {\n    \
    f(\"passed\");\n    \
    io::debug(\"tab\\there\\\\bs\");\n    \
    io::print_error(\"raw line\");\n    \
    io::write_error(\"|end\");\n\
}\n";

#[test]
fn debug_and_error_lines_agree_with_the_machine() {
    let dir = write_case(DEBUG_PROGRAM);
    let want = "main.ft:6: passed\n\
                main.ft:7: tab\\there\\\\bs\n\
                raw line\n|end";
    let vm = run_vm(&dir, None);
    assert_eq!(vm.status.code(), Some(0), "{vm:?}");
    assert!(vm.stdout.is_empty(), "{vm:?}");
    assert_eq!(text(&vm.stderr), want);
    for opt in ["0", "2"] {
        let built = build_native(&dir, opt, None);
        assert!(
            built.status.success(),
            "{opt}: {}",
            text(&built.stderr)
        );
        assert!(built.stderr.is_empty(), "{}", text(&built.stderr));
        let ran = run_exe(&dir, None);
        assert_eq!(ran.status.code(), Some(0), "{opt}: {ran:?}");
        assert!(ran.stdout.is_empty(), "{opt}: {ran:?}");
        assert_eq!(text(&ran.stderr), want, "-O{opt}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

fn check_cli(dir: &Path, file: &str) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
    cmd.current_dir(dir)
        .args(["check", file, "--deny", "debug_left"]);
    cmd.output().unwrap()
}

#[test]
fn debug_left_names_only_the_standard_io_debug() {
    let own = write_case(
        "use io;\n\
         main() {\n    \
             io::debug(1);\n\
         }\n",
    );
    std::fs::write(
        own.join("io.ft"),
        "public debug(_x as int) (pure) {\n}\n",
    )
    .unwrap();
    let out = check_cli(&own, "main.ft");
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert!(!text(&out.stderr).contains("W1005"));
    std::fs::remove_dir_all(&own).ok();

    let nested = workshop();
    std::fs::create_dir_all(nested.join("std")).unwrap();
    std::fs::write(
        nested.join("std").join("main.ft"),
        "use std::io;\n\
         main() {\n    \
             io::debug(\"a\");\n\
         }\n",
    )
    .unwrap();
    let out = check_cli(&nested, "std/main.ft");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(text(&out.stderr).contains("error[W1005]"), "{out:?}");
    std::fs::remove_dir_all(&nested).ok();

    let alias = write_case(
        "use std::io;\n\
         main() {\n    \
             f as (Text) as () = io::debug;\n    \
             f(\"x\");\n\
         }\n",
    );
    let out = check_cli(&alias, "main.ft");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(text(&out.stderr).contains("error[W1005]"), "{out:?}");
    std::fs::remove_dir_all(&alias).ok();
}
