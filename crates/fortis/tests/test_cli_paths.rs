#[path = "support/native.rs"]
mod native;

use std::fs;
#[cfg(unix)]
use std::path::Path;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-paths-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        Self(root)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, text).unwrap();
        path
    }

    fn command(&self, command: &str, source: &str) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_fortis"));
        cmd.arg(command).arg(source).current_dir(&self.0);
        cmd
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn listed(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

const HELLO: &str = "main() {\n    std::io::print(\"hello\");\n}\n";

#[test]
fn an_entry_file_under_std_is_read_from_disk() {
    let case = Case::new();
    case.write("std/math.ft", "main() {\n    std::io::print(\"{42}\");\n}\n");
    let run = case.command("run", "std/math.ft").output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"42\n");

    case.write("std/helper.ft", "public seven() as int (pure) {\n    return 7;\n}\n");
    case.write(
        "std/prog.ft",
        "use helper;\n\nmain() {\n    std::io::print(\"{helper::seven()}\");\n}\n",
    );
    let run = case.command("run", "std/prog.ft").output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"7\n");
}

#[test]
fn an_output_path_matching_a_source_is_refused() {
    let case = Case::new();
    for (command, name) in [("build", "notes.exe"), ("object", "notes.o")] {
        let source = case.write(name, HELLO);
        let before = fs::read(&source).unwrap();
        let run = case.command(command, name).output().unwrap();
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0004]"), "{said}");
        assert_eq!(fs::read(&source).unwrap(), before, "{name}");
    }
    #[cfg(unix)]
    {
        let source = case.write("real.ft", HELLO);
        std::os::unix::fs::symlink("real.ft", case.0.join("real.exe"))
            .unwrap();
        let before = fs::read(&source).unwrap();
        let run = case.command("build", "real.ft").output().unwrap();
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0004]"), "{said}");
        assert_eq!(fs::read(&source).unwrap(), before);
    }
}

#[test]
fn an_unknown_optimization_level_is_refused() {
    let case = Case::new();
    case.write("main.ft", HELLO);
    for bad in ["O3", "fast", "4", " 0"] {
        let run = case
            .command("object", "main.ft")
            .env("FORTIS_OPT", bad)
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(2), "{bad}: {run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0004]"), "{bad}: {said}");
        assert!(said.contains("FORTIS_OPT"), "{bad}: {said}");
        assert!(!case.0.join("main.o").exists(), "{bad}");
    }
}

#[test]
fn a_broken_llvm_directory_is_refused() {
    native::runtime();
    let case = Case::new();
    case.write("main.ft", HELLO);

    let missing = case.0.join("missing");
    let run = case
        .command("object", "main.ft")
        .env("FORTIS_LLVM_BIN", &missing)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(1), "{run:?}");
    let said = String::from_utf8_lossy(&run.stderr);
    assert!(said.contains("error[E0006]"), "{said}");
    assert!(said.contains("FORTIS_LLVM_BIN"), "{said}");
    assert!(!case.0.join("main.o").exists());

    for present in ["opt", "llc"] {
        let dir = case.0.join(format!("only-{present}"));
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join(format!("{present}{}", std::env::consts::EXE_SUFFIX));
        fs::write(&file, b"invalid").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&file, fs::Permissions::from_mode(0o755))
                .unwrap();
        }
        let run = case
            .command("object", "main.ft")
            .env("FORTIS_LLVM_BIN", &dir)
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(1), "{present}: {run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0006]"), "{present}: {said}");
        assert!(!case.0.join("main.o").exists(), "{present}");
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir = case.0.join("old-llvm");
        fs::create_dir_all(&dir).unwrap();
        for tool in ["opt", "llc"] {
            let file = dir.join(tool);
            fs::write(
                &file,
                "#!/bin/sh\necho 'LLVM version 23.1.7'\n",
            )
            .unwrap();
            fs::set_permissions(&file, fs::Permissions::from_mode(0o755))
                .unwrap();
        }
        let run = case
            .command("object", "main.ft")
            .env("FORTIS_LLVM_BIN", &dir)
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(1), "{run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0006]"), "{said}");
        assert!(said.contains("23.1.7"), "{said}");
        assert!(!case.0.join("main.o").exists());

        let run = case
            .command("object", "main.ft")
            .env_remove("FORTIS_LLVM_BIN")
            .env_remove("LLVM_SYS_211_PREFIX")
            .env("PATH", &dir)
            .output()
            .unwrap();
        // A standard directory with the right version is used past the wrong one.
        if ["/usr/lib/llvm21/bin", "/usr/lib/llvm-21/bin"]
            .iter()
            .any(|dir| Path::new(dir).join("opt").is_file())
        {
            assert_eq!(run.status.code(), Some(0), "{run:?}");
        } else {
            assert_eq!(run.status.code(), Some(1), "{run:?}");
            let said = String::from_utf8_lossy(&run.stderr);
            assert!(said.contains("error[E0006]"), "{said}");
            assert!(said.contains("23.1.7"), "{said}");
            assert!(!case.0.join("main.o").exists());
        }
    }
}

#[cfg(unix)]
#[test]
fn a_non_executable_tool_in_path_is_skipped() {
    use std::os::unix::fs::PermissionsExt;
    let case = Case::new();
    case.write("main.ft", HELLO);
    let bad = case.0.join("bad");
    fs::create_dir_all(&bad).unwrap();
    let file = bad.join("opt");
    fs::write(&file, b"invalid").unwrap();
    fs::set_permissions(&file, fs::Permissions::from_mode(0o644)).unwrap();
    let real = std::env::var_os("FORTIS_LLVM_BIN")
        .map(PathBuf::from)
        .filter(|dir| dir.join("opt").is_file())
        .or_else(|| {
            ["/usr/lib/llvm21/bin", "/usr/lib/llvm-21/bin"]
                .into_iter()
                .map(PathBuf::from)
                .find(|dir| dir.join("opt").is_file())
        });
    let Some(real) = real else {
        return;
    };
    let path = format!(
        "{}:{}:{}",
        bad.display(),
        real.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let run = case
        .command("object", "main.ft")
        .env_remove("FORTIS_LLVM_BIN")
        .env("PATH", path)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert!(case.0.join("main.o").is_file());
}

#[cfg(unix)]
#[test]
fn optimization_does_not_verify_after_every_pass() {
    use std::os::unix::fs::PermissionsExt;
    let case = Case::new();
    case.write("main.ft", HELLO);
    let Some(opt) = llvm_tool("opt") else {
        return;
    };
    let Some(llc) = llvm_tool("llc") else {
        return;
    };
    let spy = case.0.join("spy");
    fs::create_dir_all(&spy).unwrap();
    let log = case.0.join("log");
    for (name, real) in [("opt", &opt), ("llc", &llc)] {
        let file = spy.join(name);
        let script = format!(
            "#!/bin/sh\nprintf '%s\\n' \"$*\" >> '{}'\nexec '{}' \"$@\"\n",
            log.display(),
            real.display()
        );
        fs::write(&file, script).unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o755))
            .unwrap();
    }
    let run = case
        .command("object", "main.ft")
        .env("FORTIS_LLVM_BIN", &spy)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    let calls = fs::read_to_string(&log).unwrap();
    let opt_calls: Vec<&str> = calls
        .lines()
        .filter(|line| line.contains("-passes=default"))
        .collect();
    assert!(!opt_calls.is_empty(), "{calls}");
    assert!(
        opt_calls.iter().all(|line| !line.contains("-verify-each")),
        "{calls}"
    );
}

#[cfg(unix)]
fn llvm_tool(name: &str) -> Option<PathBuf> {
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    if let Some(dir) = std::env::var_os("FORTIS_LLVM_BIN") {
        let path = PathBuf::from(dir).join(&file);
        if path.is_file() {
            return Some(path);
        }
    }
    let path = fortis_llvm::toolchain::llvm_tool(name);
    if path.is_file() {
        return Some(path);
    }
    for dir in ["/usr/lib/llvm21/bin", "/usr/lib/llvm-21/bin"] {
        let path = Path::new(dir).join(&file);
        if path.is_file() {
            return Some(path);
        }
    }
    None
}

#[cfg(unix)]
#[test]
fn a_backslash_is_an_ordinary_name_character() {
    native::runtime();
    let case = Case::new();
    let source = case.write("back\\slash.ft", HELLO);
    let decoy = case.0.join("back");
    fs::create_dir_all(&decoy).unwrap();
    fs::write(decoy.join("slash.exe"), "precious").unwrap();
    let run = case.command("build", "back\\slash.ft").output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(fs::read(decoy.join("slash.exe")).unwrap(), b"precious");
    assert!(case.0.join("back\\slash.exe").is_file());
    assert!(source.is_file());

    case.write("d\\e/a.ft", HELLO);
    let run = case.command("build", "d\\e/a.ft").output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert!(case.0.join("d\\e").join("a.exe").is_file());
    assert!(!case.0.join("d").exists());
}

#[cfg(unix)]
#[test]
fn rebuilding_replaces_the_file_and_keeps_hard_links() {
    native::runtime();
    let case = Case::new();
    let source = case.write("prog.ft", "main() {\n    std::io::print(\"one\");\n}\n");
    let first = case.command("build", "prog.ft").output().unwrap();
    assert_eq!(first.status.code(), Some(0), "{first:?}");
    let exe = case.0.join("prog.exe");
    let linked = case.0.join("release-1.0");
    fs::hard_link(&exe, &linked).unwrap();
    fs::write(&source, "main() {\n    std::io::print(\"two\");\n}\n").unwrap();
    let second = case.command("build", "prog.ft").output().unwrap();
    assert_eq!(second.status.code(), Some(0), "{second:?}");
    let old = Command::new(&linked).output().unwrap();
    assert_eq!(old.stdout, b"one\n");
    let new = Command::new(&exe).output().unwrap();
    assert_eq!(new.stdout, b"two\n");
    assert!(
        listed(&case.0)
            .iter()
            .all(|name| !name.starts_with('.')),
        "{:?}",
        listed(&case.0)
    );
}

#[cfg(unix)]
#[test]
fn an_interrupted_build_removes_its_temporary_directory() {
    use std::os::unix::fs::PermissionsExt;
    native::runtime();
    let case = Case::new();
    case.write("main.ft", HELLO);
    let slow = case.0.join("slow");
    fs::create_dir_all(&slow).unwrap();
    let cc = slow.join("cc");
    fs::write(&cc, "#!/bin/sh\nsleep 1\nexec /usr/bin/cc \"$@\"\n").unwrap();
    fs::set_permissions(&cc, fs::Permissions::from_mode(0o755)).unwrap();
    let path = format!(
        "{}:{}",
        slow.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut child = case
        .command("build", "main.ft")
        .env("PATH", path)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(std::time::Duration::from_millis(300));
    let _ = Command::new("kill")
        .args(["-TERM", &child.id().to_string()])
        .status();
    let status = child.wait().unwrap();
    assert!(!status.success(), "{status:?}");
    assert_eq!(listed(&case.0), ["main.ft", "slow"]);
}

#[test]
fn a_module_name_with_other_case_is_reported() {
    let case = Case::new();
    case.write("module-case.ft", "use shop::cart;\n\nmain() {\n    std::io::print(\"{cart::n()}\");\n}\n");
    case.write("Shop/cart.ft", "public n() as int (pure) {\n    return 5;\n}\n");
    let run = case.command("check", "module-case.ft").output().unwrap();
    assert_eq!(run.status.code(), Some(1), "{run:?}");
    let said = String::from_utf8_lossy(&run.stderr);
    assert!(said.contains("error[E8001]"), "{said}");
    assert!(said.contains("Shop/cart.ft"), "{said}");
}

#[cfg(unix)]
#[test]
fn a_source_name_outside_utf8_is_accepted() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    native::runtime();
    let case = Case::new();
    let name = OsString::from_vec(b"bad\xff.ft".to_vec());
    let source = case.0.join(&name);
    fs::write(&source, HELLO).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg("run")
        .arg(&source)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert_eq!(run.stdout, b"hello\n");
    let build = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg("build")
        .arg(&source)
        .output()
        .unwrap();
    assert_eq!(build.status.code(), Some(0), "{build:?}");
    let exe = source.with_extension("exe");
    assert!(exe.is_file(), "{exe:?}");
    let ran = Command::new(&exe).output().unwrap();
    assert_eq!(ran.stdout, b"hello\n");

    for bad in [
        OsString::from_vec(b"--unknown\xff".to_vec()),
        OsString::from_vec(b"chec\xff".to_vec()),
    ] {
        let run = Command::new(env!("CARGO_BIN_EXE_fortis"))
            .arg(&bad)
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        let said = String::from_utf8_lossy(&run.stderr);
        assert!(said.contains("error[E0004]"), "{said}");
        assert!(!said.contains("I1004"), "{said}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn the_system_llvm_location_is_searched() {
    if !Path::new("/usr/lib/llvm21/bin/opt").is_file() {
        return;
    }
    let case = Case::new();
    case.write("main.ft", HELLO);
    let empty = case.0.join("empty");
    fs::create_dir_all(&empty).unwrap();
    let run = case
        .command("object", "main.ft")
        .env_remove("FORTIS_LLVM_BIN")
        .env_remove("LLVM_SYS_211_PREFIX")
        .env("PATH", &empty)
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0), "{run:?}");
    assert!(case.0.join("main.o").is_file());
}
