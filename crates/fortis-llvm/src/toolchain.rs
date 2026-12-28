//! Drive the LLVM command-line tools and the platform linker.

use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::{Error, Target};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    O0,
    O1,
    O2,
    O3,
}

impl OptLevel {
    fn level(self) -> &'static str {
        match self {
            Self::O0 => "0",
            Self::O1 => "1",
            Self::O2 => "2",
            Self::O3 => "3",
        }
    }
}

/// Resolves an LLVM executable using the native tool search order.
pub fn llvm_tool(name: &str) -> PathBuf {
    let file = format!("{name}{}", std::env::consts::EXE_SUFFIX);
    let direct = std::env::var_os("FORTIS_LLVM_BIN").map(PathBuf::from);
    let prefix = std::env::var_os("LLVM_SYS_211_PREFIX").map(|p| PathBuf::from(p).join("bin"));
    let path = std::env::var_os("PATH").unwrap_or_default();
    let host = cfg!(windows).then(|| PathBuf::from("C:/llvm21/llvm-21.1.1-windows-amd64-msvc17-msvcrt/bin"));
    direct.into_iter().chain(std::env::split_paths(&path)).chain(prefix).chain(host)
        .map(|dir| dir.join(&file))
        .find(|path| path.is_file()).unwrap_or_else(|| file.into())
}

fn checked(tool: &Path, ran: io::Result<Output>, llvm: bool) -> Result<Output, Error> {
    let display = tool.display();
    let output = ran.map_err(|e| Error::Tool(format!("{display}: {e}")))?;
    if output.status.success() {
        return Ok(output);
    }
    let message = format!(
        "{display} exited with {}\n{}{}",
        output.status, String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    if llvm && Command::new(tool).arg("--version").output().is_ok_and(|v| {
        v.status.success() && String::from_utf8_lossy(&v.stdout).contains("LLVM version 21.")
    }) {
        Err(Error::Failed(message))
    } else {
        Err(Error::Tool(message))
    }
}

fn piped(tool: &Path, cmd: &mut Command, input: &[u8]) -> Result<Output, Error> {
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().map_err(|e| Error::Tool(format!("{}: {e}", tool.display())))?;
    let mut stdin = child.stdin.take().unwrap();
    let (output, written) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(input));
        (child.wait_with_output(), writer.join().unwrap())
    });
    // Prefer the LLVM diagnostic if it rejected the input before reading it all.
    let output = checked(tool, output, true)?;
    written.map_err(|e| Error::new(format!("{} stdin: {e}", tool.display())))?;
    Ok(output)
}

/// Verifies textual IR using LLVM's verifier.
pub fn verify_ir(ll: &str) -> Result<(), Error> {
    let opt = llvm_tool("opt");
    piped(&opt, Command::new(&opt).args(["-passes=verify", "-disable-output", "-"]), ll.as_bytes())?;
    Ok(())
}

/// Optimizes the module, verifies each pass, and writes a native object.
pub fn compile_to_object(ll: &str, opt_level: OptLevel, obj_path: &Path, pic: bool) -> Result<(), Error> {
    let llc = llvm_tool("llc");
    let opt = llvm_tool("opt");
    let level = opt_level.level();
    let bitcode = piped(
        &opt,
        Command::new(&opt).args([&format!("-passes=default<O{level}>"), "-verify-each", "-o", "-", "-"]),
        ll.as_bytes(),
    )?;
    let mut cmd = Command::new(&llc);
    // Tail merging folds identical trap calls and keeps one callsite's debug
    // location, losing the inlined frames of the other callsites.
    cmd.args([&format!("-O={level}"), "-filetype=obj", "-pick-merged-source-locations"]);
    if pic || cfg!(target_os = "linux") {
        cmd.arg("-relocation-model=pic");
    }
    cmd.args(["-o", "-", "-"]);
    let object = piped(&llc, &mut cmd, &bitcode.stdout)?;
    write_output(obj_path, std::fs::write(obj_path, object.stdout))
}

fn write_output<T>(path: &Path, result: io::Result<T>) -> Result<(), Error> {
    result.map(|_| ()).map_err(|e| Error::Output(format!("{}: {e}", path.display())))
}

/// Creates a new temporary build directory. An earlier process with the same
/// id may have left its directory behind, so a taken name is skipped.
fn create_build_dir() -> Result<PathBuf, Error> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    loop {
        let temp = std::env::temp_dir().join(format!(
            "fortis-build-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        match std::fs::create_dir(&temp) {
            Ok(()) => return Ok(temp),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(Error::Tool(format!("{}: {e}", temp.display()))),
        }
    }
}

/// Compiles and links a native executable, then writes it to the requested path.
pub fn build_executable(ll: &str, level: OptLevel, runtime: &Path, exe: &Path) -> Result<(), Error> {
    let temp = create_build_dir()?;
    let object = temp.join("main.o");
    let name = exe.file_name().unwrap_or_else(|| std::ffi::OsStr::new("main.exe"));
    let binary = temp.join(name);
    let result = compile_to_object(ll, level, &object, false)
        .and_then(|()| link_executable(&object, runtime, &binary))
        .and_then(|()| {
            write_output(exe, std::fs::copy(&binary, exe))?;
            let pdb = binary.with_extension("pdb");
            if pdb.is_file() {
                let target = exe.with_extension("pdb");
                write_output(&target, std::fs::copy(&pdb, &target))?;
            }
            Ok(())
        });
    let _ = std::fs::remove_dir_all(temp);
    result
}

/// Finds the runtime archive in the Cargo profile of the running executable.
pub fn runtime_archive() -> Result<PathBuf, Error> {
    let exe = std::env::current_exe().map_err(|e| Error::Tool(e.to_string()))?;
    let name = match Target::host()? {
        Target::WindowsMsvc => "fortis_runtime.lib",
        Target::LinuxElf => "libfortis_runtime.a",
    };
    exe.ancestors().skip(1).flat_map(|dir| [dir.join("deps").join(name), dir.join(name)])
        .find(|path| path.is_file())
        .ok_or_else(|| Error::Tool(format!("{name} not found beside {}. Build the workspace or the fortis-runtime package in the same profile", exe.display())))
}

/// Links a Fortis object with the supplied native runtime archive.
pub fn link_executable(object: &Path, runtime: &Path, exe: &Path) -> Result<(), Error> {
    match Target::host()? {
        Target::WindowsMsvc => link_msvc(object, runtime, exe),
        Target::LinuxElf => {
            let cc = Path::new("cc");
            checked(cc, Command::new(cc).args([object, runtime]).args(["-pie", "-ldl", "-lpthread", "-lm", "-lrt", "-lutil"])
                .arg("-o").arg(exe).output(), false)?;
            Ok(())
        }
    }
}

fn link_msvc(object: &Path, runtime: &Path, exe: &Path) -> Result<(), Error> {
    const LINK: &str = "bin/Hostx64/x64/link.exe";
    const MSVC_LIB: &str = "lib/x64";
    const UCRT: &str = "ucrt/x64";
    const UM: &str = "um/x64";
    let program_files = PathBuf::from(std::env::var_os("ProgramFiles").unwrap_or_else(|| "C:/Program Files".into()));
    let program_files_x86 = PathBuf::from(std::env::var_os("ProgramFiles(x86)").unwrap_or_else(|| "C:/Program Files (x86)".into()));
    let mut libraries = Vec::new();
    let linker = if let Some(linker) = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .map(|dir| dir.join("link.exe")).find(|p| p.is_file()
            && p.ancestors().nth(4).is_some_and(|tools| tools.join(MSVC_LIB).join("libcmt.lib").is_file()))
        .filter(|_| std::env::var_os("LIB").is_some_and(|lib| !lib.is_empty()))
    {
        linker
    } else {
        let studio = program_files.join("Microsoft Visual Studio");
        let editions = directories(&studio).into_iter().flat_map(|year| directories(&year));
        let tools = newest(
            editions.flat_map(|edition| directories(&edition.join("VC/Tools/MSVC"))),
            &[LINK, "lib/x64/libcmt.lib"],
        ).ok_or_else(|| Error::Tool("MSVC x64 link.exe not found; install the Visual Studio C++ tools".into()))?;
        let sdk = newest(
            directories(&program_files_x86.join("Windows Kits/10/Lib")).into_iter(),
            &["um/x64/kernel32.lib", "ucrt/x64/libucrt.lib"],
        ).ok_or_else(|| Error::Tool("Windows SDK x64 libraries not found".into()))?;
        libraries.extend([tools.join(MSVC_LIB), sdk.join(UCRT), sdk.join(UM)]);
        tools.join(LINK)
    };
    let exe = std::path::absolute(exe).unwrap_or_else(|_| exe.to_path_buf());
    let mut out = std::ffi::OsString::from("/OUT:");
    out.push(&exe);
    let mut cmd = Command::new(&linker);
    cmd.args(["/NOLOGO", "/MACHINE:X64", "/SUBSYSTEM:CONSOLE", "/STACK:67108864", "/DEBUG", "/INCREMENTAL:NO"])
        .arg(out).args([object, runtime]).args([
            "libcmt.lib", "libvcruntime.lib", "libucrt.lib", "kernel32.lib",
            "ntdll.lib", "ws2_32.lib", "userenv.lib", "advapi32.lib", "synchronization.lib",
        ]);
    for lib in libraries {
        let mut flag = std::ffi::OsString::from("/LIBPATH:");
        flag.push(lib);
        cmd.arg(flag);
    }
    checked(&linker, cmd.output(), false)?;
    Ok(())
}

fn directories(path: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(path).into_iter().flatten().flatten()
        .map(|entry| entry.path()).filter(|p| p.is_dir()).collect()
}

fn newest(paths: impl Iterator<Item = PathBuf>, needed: &[&str]) -> Option<PathBuf> {
    paths.filter(|p| needed.iter().all(|name| p.join(name).is_file()))
        .filter_map(|p| {
            let version = p.file_name()?.to_str()?.split('.')
                .map(str::parse::<u32>).collect::<Result<Vec<_>, _>>().ok()?;
            Some((version, p))
        }).max().map(|(_, path)| path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_leftover_build_directory_is_skipped() {
        let taken: Vec<_> = (0..3)
            .map(|n| std::env::temp_dir().join(format!("fortis-build-{}-{n}", std::process::id())))
            .collect();
        for dir in &taken {
            std::fs::create_dir_all(dir).unwrap();
        }
        let fresh = create_build_dir();
        for dir in &taken {
            std::fs::remove_dir(dir).unwrap();
        }
        let fresh = fresh.unwrap();
        assert!(!taken.contains(&fresh));
        std::fs::remove_dir(fresh).unwrap();
    }
}
