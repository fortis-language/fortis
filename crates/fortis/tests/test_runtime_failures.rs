#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock moves forward")
        .as_nanos();
    let dir = std::env::temp_dir()
        .join(format!("fortis-runtime-{no}-{turn}"));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn source(dir: &Path, text: &str) -> PathBuf {
    let path = dir.join("probe.ft");
    std::fs::write(&path, text).unwrap();
    path
}

fn build(source: &Path) -> PathBuf {
    native::runtime();
    let built = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg("build")
        .arg(source)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    source.with_extension("exe")
}

fn run(
    program: &Path,
    source: &Path,
    stdin: Stdio,
    stdout: Stdio,
) -> Output {
    Command::new(program)
        .arg("run")
        .arg(source)
        .stdin(stdin)
        .stdout(stdout)
        .stderr(Stdio::piped())
        .output()
        .unwrap()
}

fn run_exe(exe: &Path, stdin: Stdio, stdout: Stdio) -> Output {
    Command::new(exe)
        .stdin(stdin)
        .stdout(stdout)
        .stderr(Stdio::piped())
        .output()
        .unwrap()
}

fn check_read_failure(out: &Output) {
    assert_eq!(out.status.code(), Some(101), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "error[I1003]: internal runtime error: read failed\n"
    );
}

#[test]
fn a_read_error_is_not_the_end_of_input() {
    let dir = workshop();
    let text = "main() {
    match std::io::line(Resource::bytes(100)) {
        s as string => { std::io::print(\"line [{s}]\"); },
        bad as ~string => { std::io::print(\"bad: {~}\"); },
        ~ => { std::io::print(\"end: {~}\"); },
    };
}";
    let ft = source(&dir, text);
    let input = dir.join("write-only.txt");
    File::options()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&input)
        .unwrap();
    let open = || File::options().write(true).open(&input).unwrap();
    let vm = run(
        Path::new(env!("CARGO_BIN_EXE_fortis")),
        &ft,
        Stdio::from(open()),
        Stdio::piped(),
    );
    check_read_failure(&vm);
    let exe = build(&ft);
    let native = run_exe(
        &exe,
        Stdio::from(open()),
        Stdio::piped(),
    );
    check_read_failure(&native);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn an_oversized_arena_request_halts_with_out_of_memory() {
    let dir = workshop();
    let text = "capacity() as Resource {
    return Resource::bytes(9223372036854775807);
}

main() {
    arena(capacity(), \"big\") { |a|
        n as int = 1152921504606846975;
        b as MutSpan<int> = a.alloc_zeroed(n);
        std::io::print(\"done {b::len}\");
    };
}";
    let ft = source(&dir, text);
    let check = |out: &Output| {
        assert_eq!(out.status.code(), Some(101), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stderr),
            "error[I1003]: internal runtime error: out of memory\n"
        );
    };
    let vm = run(
        Path::new(env!("CARGO_BIN_EXE_fortis")),
        &ft,
        Stdio::null(),
        Stdio::piped(),
    );
    check(&vm);
    let exe = build(&ft);
    let native = run_exe(&exe, Stdio::null(), Stdio::piped());
    check(&native);
    std::fs::remove_dir_all(&dir).ok();
}

fn broken_pipe(mut child: Child) -> (Vec<u8>, Vec<u8>, Option<i32>) {
    let mut stdout = child.stdout.take().unwrap();
    let mut head = [0u8; 5];
    stdout.read_exact(&mut head).unwrap();
    drop(stdout);
    let mut stderr = Vec::new();
    child.stderr.take().unwrap().read_to_end(&mut stderr).unwrap();
    let status = child.wait().unwrap();
    (head.to_vec(), stderr, status.code())
}

#[test]
fn a_closed_output_pipe_reports_a_write_failure() {
    let dir = workshop();
    let text = "main() {
    s as string = \"line\\n\";
    v as Ref<string> = s.ref();
    for _ in 0..100000 {
        std::io::write(\"{v}\");
    }
}";
    let ft = source(&dir, text);
    let spawn = |mut command: Command| {
        command
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        command.spawn().unwrap()
    };
    let mut vm = Command::new(env!("CARGO_BIN_EXE_fortis"));
    vm.arg("run").arg(&ft);
    let (head, err, code) = broken_pipe(spawn(vm));
    assert_eq!(head, b"line\n");
    assert_eq!(code, Some(101));
    assert_eq!(
        String::from_utf8_lossy(&err),
        "error[I1003]: internal runtime error: print failed, 5 bytes\n"
    );
    let exe = build(&ft);
    let native_run = Command::new(&exe);
    let (head, err, code) = broken_pipe(spawn(native_run));
    assert_eq!(head, b"line\n");
    assert_eq!(code, Some(101));
    assert_eq!(
        String::from_utf8_lossy(&err),
        "error[I1003]: internal runtime error: print failed, 5 bytes\n"
    );
    std::fs::remove_dir_all(&dir).ok();
}

#[cfg(target_os = "linux")]
fn closed_stdout(args: &[&std::ffi::OsStr]) -> Output {
    Command::new("sh")
        .arg("-c")
        .arg("exec \"$@\" >&-")
        .arg("sh")
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .unwrap()
}

#[cfg(target_os = "linux")]
#[test]
fn output_and_stderr_failures_stop_with_i1003() {
    let dir = workshop();
    let fortis = Path::new(env!("CARGO_BIN_EXE_fortis"));
    let full = || {
        File::options()
            .write(true)
            .open("/dev/full")
            .unwrap()
    };

    let write_ft = source(
        &dir,
        "main() {\n    std::io::write(\"saved data\\n\");\n}\n",
    );
    let vm = run(fortis, &write_ft, Stdio::null(), Stdio::from(full()));
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert_eq!(
        String::from_utf8_lossy(&vm.stderr),
        "error[I1003]: internal runtime error: print failed, 11 bytes\n"
    );
    let exe = build(&write_ft);
    let native = run_exe(&exe, Stdio::null(), Stdio::from(full()));
    assert_eq!(native.status.code(), Some(101), "{native:?}");
    assert_eq!(
        String::from_utf8_lossy(&native.stderr),
        "error[I1003]: internal runtime error: print failed, 11 bytes\n"
    );

    let closed_ft = source(
        &dir,
        "main() {\n    std::io::print(\"result\");\n    std::io::write(\"more\\n\");\n    std::io::write_error(\"done\\n\");\n}\n",
    );
    let os_args: Vec<std::ffi::OsString> = vec![
        fortis.as_os_str().to_owned(),
        "run".into(),
        closed_ft.as_os_str().to_owned(),
    ];
    let refs: Vec<&std::ffi::OsStr> =
        os_args.iter().map(|s| s.as_os_str()).collect();
    let vm = closed_stdout(&refs);
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert_eq!(vm.stdout, b"");
    assert_eq!(
        String::from_utf8_lossy(&vm.stderr),
        "error[I1003]: internal runtime error: print failed, 6 bytes\n"
    );
    let exe = build(&closed_ft);
    let refs = [exe.as_os_str()];
    let native = closed_stdout(&refs);
    assert_eq!(native.status.code(), Some(101), "{native:?}");
    assert_eq!(native.stdout, b"");
    assert_eq!(
        String::from_utf8_lossy(&native.stderr),
        "error[I1003]: internal runtime error: print failed, 6 bytes\n"
    );

    let eprint_ft = source(
        &dir,
        "main() {\n    std::io::write_error(\"log line\");\n    std::io::print(\"after\");\n}\n",
    );
    let vm = Command::new(fortis)
        .arg("run")
        .arg(&eprint_ft)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(full()))
        .output()
        .unwrap();
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert!(vm.stdout.is_empty(), "{vm:?}");
    let exe = build(&eprint_ft);
    let native = Command::new(&exe)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(full()))
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(101), "{native:?}");
    assert!(native.stdout.is_empty(), "{native:?}");

    let trap_ft = source(
        &dir,
        "main() {\n    xs as List<int> = [1];\n    std::io::print(\"{xs[4]}\");\n}\n",
    );
    let vm = Command::new(fortis)
        .arg("run")
        .arg(&trap_ft)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(full()))
        .output()
        .unwrap();
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    let exe = build(&trap_ft);
    let native = Command::new(&exe)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(full()))
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(101), "{native:?}");

    let missing = dir.join("missing.ft");
    let check = Command::new(fortis)
        .arg("check")
        .arg(&missing)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(full()))
        .output()
        .unwrap();
    assert_eq!(check.status.code(), Some(2), "{check:?}");

    std::fs::remove_dir_all(&dir).ok();
}

#[cfg(target_os = "linux")]
#[test]
fn out_of_memory_stops_with_i1003() {
    let dir = workshop();
    let text = "main() {
    s as mut string = \"x\";
    std::io::print(\"start\");
    for _ in 0..40 {
        s = \"{s}{s}\";
    }
    std::io::print(\"built {s.len()}\");
}";
    let ft = source(&dir, text);
    let run_limited = |program: &Path, extra: &[&std::ffi::OsStr]| {
        Command::new("sh")
            .arg("-c")
            .arg("ulimit -v 300000; exec \"$@\"")
            .arg("sh")
            .arg(program.as_os_str())
            .args(extra)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .output()
            .unwrap()
    };
    let fortis = Path::new(env!("CARGO_BIN_EXE_fortis"));
    let run_arg = std::ffi::OsStr::new("run");
    let vm = run_limited(fortis, &[run_arg, ft.as_os_str()]);
    assert_eq!(vm.status.code(), Some(101), "{vm:?}");
    assert_eq!(vm.stdout, b"start\n");
    assert_eq!(
        String::from_utf8_lossy(&vm.stderr),
        "error[I1003]: internal runtime error: out of memory\n"
    );
    let exe = build(&ft);
    let native = run_limited(&exe, &[]);
    assert_eq!(native.status.code(), Some(101), "{native:?}");
    assert_eq!(native.stdout, b"start\n");
    assert_eq!(
        String::from_utf8_lossy(&native.stderr),
        "error[I1003]: internal runtime error: out of memory\n"
    );
    std::fs::remove_dir_all(&dir).ok();
}
