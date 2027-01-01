//! `fortis update` parses strictly and refuses to run outside an installed copy.

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

fn binary() -> &'static str {
    env!("CARGO_BIN_EXE_fortis")
}

struct Home(PathBuf);

impl Home {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-update-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        Self(root)
    }
}

impl Drop for Home {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn command(home: &Home, program: &Path, args: &[&str]) -> Command {
    let mut cmd = Command::new(program);
    cmd.args(args)
        .env("HOME", &home.0)
        .env("USERPROFILE", &home.0)
        .env_remove("FORTIS_RELEASES")
        .env_remove("FORTIS_VERSION");
    cmd
}

fn run(home: &Home, args: &[&str]) -> Output {
    command(home, Path::new(binary()), args).output().unwrap()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn help_lists_update_and_its_optional_version() {
    let home = Home::new("help");
    let out = run(&home, &["--help"]);
    assert!(out.status.success(), "{out:?}");
    let help = text(&out.stdout);
    assert!(help.contains("fortis update [X.Y.Z]"), "{help}");
    let line = help
        .lines()
        .find(|line| line.trim_start().starts_with("update"))
        .unwrap_or_else(|| panic!("no update line in {help}"));
    assert!(line.contains("optional version"), "{line}");
    assert!(help.contains("--version"), "{help}");
    let same = run(&home, &["update", "--help"]);
    assert!(same.status.success(), "{same:?}");
    assert_eq!(same.stdout, out.stdout);
}

#[test]
fn bad_update_arguments_are_usage_errors() {
    let home = Home::new("args");
    let cases: &[&[&str]] = &[
        &["update", "1.2"],
        &["update", "1.2.3.4"],
        &["update", "v0.1.30"],
        &["update", "latest"],
        &["update", "0.1.x"],
        &["update", ""],
        &["update", "0.1.30", "0.1.31"],
        &["update", "file.ft"],
        &["update", "--unknown"],
        &["update", "--version"],
        &["update", "-V"],
        &["update", "--format", "json"],
        &["update", "0.1.30", "--format", "json"],
        &["--format", "json", "update"],
    ];
    for args in cases {
        let out = run(&home, args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        let err = text(&out.stderr);
        assert!(err.contains("E0004"), "{args:?}: {err}");
        assert!(out.stdout.is_empty(), "{args:?}: {:?}", text(&out.stdout));
    }
}

#[test]
fn update_refuses_a_program_outside_the_install_folder() {
    let home = Home::new("outside");
    let out = run(&home, &["update"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let err = text(&out.stderr);
    assert!(err.starts_with("error[E0006]: "), "{err}");
    assert!(err.contains("not installed by the install script"), "{err}");
    let exe = Path::new(binary());
    assert!(err.contains(&*exe.file_name().unwrap().to_string_lossy()), "{err}");
    let parent = exe.parent().unwrap().file_name().unwrap();
    assert!(err.contains(&*parent.to_string_lossy()), "{err}");
    let named = run(&home, &["update", "0.1.31"]);
    assert_eq!(named.status.code(), Some(1), "{named:?}");
    assert!(fs::read_dir(&home.0).unwrap().next().is_none(), "home changed");
}

fn copy_binary(to: &Path) {
    fs::create_dir_all(to.parent().unwrap()).unwrap();
    if fs::hard_link(binary(), to).is_err() {
        fs::copy(binary(), to).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(to, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
}

#[test]
fn an_installed_copy_accepts_the_command_and_checks_the_release_base() {
    let home = Home::new("installed");
    let name = format!("fortis{}", std::env::consts::EXE_SUFFIX);
    let installed = home.0.join(".fortis").join("bin").join(name);
    copy_binary(&installed);
    for base in [
        OsString::from("http://example.org"),
        OsString::from("ftp://127.0.0.1"),
    ] {
        let out = command(&home, &installed, &["update"])
            .env("FORTIS_RELEASES", &base)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{base:?}: {out:?}");
        let err = text(&out.stderr);
        assert!(err.contains("FORTIS_RELEASES"), "{base:?}: {err}");
        assert!(!err.contains("not installed"), "{base:?}: {err}");
    }
}
