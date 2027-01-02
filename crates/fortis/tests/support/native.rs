#![allow(dead_code)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use fortis_check::CheckArtifact;
use fortis_diagnostics::SourceFile;
use fortis_llvm::{Error, OptLevel};
use fortis_tree::Program;

/// Returns the LLVM symbol (`@ft.fN`) of a Fortis routine by its debug name.
pub fn routine_symbol(llvm: &str, name: &str) -> String {
    let scope = llvm
        .lines()
        .find_map(|line| {
            let (id, rest) = line.split_once(" = ")?;
            let head = format!("distinct !DISubprogram(name: \"{name}\",");
            rest.starts_with(&head).then(|| id.to_string())
        })
        .unwrap_or_else(|| panic!("no debug scope for `{name}`:\n{llvm}"));
    let dbg = format!("!dbg {scope} ");
    let body = llvm
        .lines()
        .find(|line| line.starts_with("define internal ") && line.contains(&dbg))
        .unwrap_or_else(|| panic!("no body for `{name}`:\n{llvm}"));
    let start = body.find("@ft.f").expect("routine symbol");
    let end = start + body[start..].find('(').expect("symbol end");
    body[start..end].to_string()
}

pub fn cli(command: &str, source: &Path, input: &[u8], level: &str) -> Output {
    if matches!(command, "build" | "native") {
        runtime();
    }
    let mut compiler = Command::new(env!("CARGO_BIN_EXE_fortis"));
    if command != "native" {
        compiler.arg(command).arg(source);
        return fed(&mut compiler, input);
    }
    let built = compiler.arg("build").arg(source).env("FORTIS_OPT", level)
        .stdin(Stdio::null()).output().unwrap();
    if !built.status.success() {
        return built;
    }
    let exe = source.with_extension("exe");
    let mut ran = fed(Command::new(&exe).env("FORTIS_CHECK_LEAKS", "1"), input);
    std::fs::remove_file(&exe).unwrap();
    let _ = std::fs::remove_file(exe.with_extension("pdb"));
    let mut stderr = built.stderr;
    stderr.append(&mut ran.stderr);
    ran.stderr = stderr;
    ran
}

fn fed(cmd: &mut Command, input: &[u8]) -> Output {
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().unwrap();
    let _ = child.stdin.take().unwrap().write_all(input);
    child.wait_with_output().unwrap()
}

pub fn build_native(source: &Path) -> PathBuf {
    runtime();
    let built = Command::new(env!("CARGO_BIN_EXE_fortis")).arg("build")
        .arg(source).stdin(Stdio::null()).output().unwrap();
    assert!(built.status.success(), "{built:?}");
    source.with_extension("exe")
}

pub fn runtime() -> &'static Path {
    static ARCHIVE: OnceLock<PathBuf> = OnceLock::new();
    ARCHIVE.get_or_init(|| {
        // A single test target builds the runtime only as an rlib, so the archive
        // beside it can be missing or older than the sources.
        let profile = Path::new(env!("CARGO_BIN_EXE_fortis")).parent().unwrap();
        let mut cmd = Command::new(env!("CARGO"));
        cmd.current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .args(["build", "-p", "fortis-runtime", "--target-dir"])
            .arg(profile.parent().unwrap());
        if !cfg!(debug_assertions) {
            cmd.arg("--release");
        }
        let built = cmd.output().unwrap();
        assert!(built.status.success(), "{built:?}");
        fortis_llvm::toolchain::runtime_archive().unwrap()
    })
}

pub fn link_object(object: &Path, exe: &Path) {
    fortis_llvm::link_executable(object, runtime(), exe, 64 << 20).unwrap();
    #[cfg(target_os = "linux")]
    {
        let image = std::fs::read(exe).unwrap();
        assert_eq!(&image[..4], b"\x7fELF");
        assert_eq!(u16::from_le_bytes(image[16..18].try_into().unwrap()), 3, "PIE uses ET_DYN");
    }
}

pub fn module_with_bodies(
    _name: &str, program: &Program, checked: &CheckArtifact, files: &[SourceFile],
) -> Result<String, Error> {
    let constants = fortis_interp::prepare_consts(program, checked, fortis_interp::CONST_BUDGET)
        .map_err(|e| Error::Failed(format!("constants: {e:?}")))?;
    fortis::llvm_bridge::module(program, checked, &constants, files)
}

pub fn write_object(
    name: &str, program: &Program, checked: &CheckArtifact, object: &Path, files: &[SourceFile],
) -> Result<(), Error> {
    let ll = module_with_bodies(name, program, checked, files)?;
    fortis_llvm::compile_to_object(&ll, OptLevel::O2, object, false)?;
    Ok(())
}

pub fn build_executable(
    name: &str, program: &Program, checked: &CheckArtifact, files: &[SourceFile], exe: &Path,
) -> Result<(), Error> {
    let ll = module_with_bodies(name, program, checked, files)?;
    fortis_llvm::build_executable(&ll, OptLevel::O2, runtime(), exe)
}

pub fn run_native(
    name: &str, program: &Program, checked: &CheckArtifact, files: &[SourceFile],
) -> Result<(), Error> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let exe = std::env::temp_dir().join(format!(
        "fortis-test-{}-{}.exe", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
    ));
    build_executable(name, program, checked, files, &exe)?;
    let ran = Command::new(&exe).env("FORTIS_CHECK_LEAKS", "1").output();
    let _ = std::fs::remove_file(&exe);
    let _ = std::fs::remove_file(exe.with_extension("pdb"));
    let ran = ran.map_err(|e| Error::Tool(e.to_string()))?;
    if ran.status.success() {
        Ok(())
    } else {
        Err(Error::Failed(String::from_utf8_lossy(&ran.stderr).into_owned()))
    }
}
