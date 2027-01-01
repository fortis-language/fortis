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

/// Whether `path` is a regular file the current process may execute.
fn executable(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        path.metadata()
            .is_ok_and(|meta| meta.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn tool_file(name: &str) -> String {
    format!("{name}{}", std::env::consts::EXE_SUFFIX)
}

/// Directory with LLVM tools shipped beside an installed compiler:
/// `<root>/llvm/bin` for a compiler at `<root>/bin/fortis`, reached through
/// the real path so that a symbolic link to the compiler finds its home.
fn installed_llvm_bin(exe: &Path) -> Option<PathBuf> {
    let exe = std::fs::canonicalize(exe).ok()?;
    let root = exe.parent()?.parent()?;
    Some(root.join("llvm").join("bin"))
}

fn search_directories(
    exe: Option<&Path>,
    llvm_sys_prefix: Option<&std::ffi::OsStr>,
    path: Option<&std::ffi::OsStr>,
) -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(dir) = exe.and_then(installed_llvm_bin) {
        dirs.push(dir);
    }
    if let Some(prefix) = llvm_sys_prefix.filter(|value| !value.is_empty()) {
        dirs.push(PathBuf::from(prefix).join("bin"));
    }
    if let Some(path) = path {
        dirs.extend(std::env::split_paths(path));
    }
    if cfg!(windows) {
        dirs.push(PathBuf::from(
            "C:/llvm21/llvm-21.1.1-windows-amd64-msvc17-msvcrt/bin",
        ));
    } else {
        dirs.push(PathBuf::from("/usr/lib/llvm21/bin"));
        dirs.push(PathBuf::from("/usr/lib/llvm-21/bin"));
    }
    dirs
}

/// Directories searched for LLVM tools when `FORTIS_LLVM_BIN` is unset.
fn fallback_directories() -> Vec<PathBuf> {
    let exe = std::env::current_exe().ok();
    search_directories(
        exe.as_deref(),
        std::env::var_os("LLVM_SYS_211_PREFIX").as_deref(),
        std::env::var_os("PATH").as_deref(),
    )
}

/// Resolves an LLVM executable using the native tool search order.
pub fn llvm_tool(name: &str) -> PathBuf {
    let file = tool_file(name);
    let direct = std::env::var_os("FORTIS_LLVM_BIN")
        .filter(|value| !value.is_empty());
    let dirs = match direct {
        Some(dir) => vec![PathBuf::from(dir)],
        None => fallback_directories(),
    };
    dirs.into_iter()
        .map(|dir| dir.join(&file))
        .find(|path| executable(path))
        .unwrap_or_else(|| file.into())
}

/// Checks one tool's reported version; LLVM 21 is required.
fn check_version(tool: &Path) -> Result<(), Error> {
    let output = Command::new(tool).arg("--version").output()
        .map_err(|e| Error::Tool(format!("{}: {e}", tool.display())))?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if !output.status.success() {
        return Err(Error::Tool(format!(
            "{} --version exited with {}",
            tool.display(), output.status
        )));
    }
    let version = text.lines().find_map(|line| {
        line.split_once("LLVM version ").map(|(_, rest)| {
            rest.split_whitespace().next().unwrap_or_default().to_string()
        })
    });
    match version {
        Some(version) if version.starts_with("21.") => Ok(()),
        Some(version) => Err(Error::Tool(format!(
            "{}: LLVM 21.1 is required, found LLVM version {version}",
            tool.display()
        ))),
        None => Err(Error::Tool(format!(
            "{} --version did not report an LLVM version",
            tool.display()
        ))),
    }
}

/// Finds one directory that holds all requested tools of LLVM 21.1.
/// `FORTIS_LLVM_BIN` is the only directory searched when it is set; otherwise a
/// directory with another version is passed over.
fn resolve_tools(names: &[&str]) -> Result<Vec<PathBuf>, Error> {
    let direct = std::env::var_os("FORTIS_LLVM_BIN")
        .filter(|value| !value.is_empty());
    let dirs = match &direct {
        Some(dir) => vec![PathBuf::from(dir)],
        None => fallback_directories(),
    };
    let mut refused = None;
    for dir in dirs {
        let paths: Vec<PathBuf> =
            names.iter().map(|name| dir.join(tool_file(name))).collect();
        if let Some(path) = paths.iter().find(|path| !executable(path)) {
            if direct.is_some() {
                return Err(Error::Tool(format!(
                    "{}: not found or not executable in FORTIS_LLVM_BIN",
                    path.display()
                )));
            }
            continue;
        }
        match paths.iter().try_for_each(|path| check_version(path)) {
            Ok(()) => return Ok(paths),
            Err(why) => refused = refused.or(Some(why)),
        }
    }
    Err(refused.unwrap_or_else(|| Error::Tool(format!(
        "{} not found; install LLVM 21.1 or set FORTIS_LLVM_BIN",
        names.join(" and ")
    ))))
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
    if llvm {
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
    let tools = resolve_tools(&["opt"])?;
    verify_with(&tools[0], ll)
}

fn verify_with(opt: &Path, ll: &str) -> Result<(), Error> {
    piped(opt, Command::new(opt).args(["-passes=verify", "-disable-output", "-"]), ll.as_bytes())?;
    Ok(())
}

/// Optimizes the module and writes a native object.
/// Returns the stack the program needs, in bytes.
pub fn compile_to_object(ll: &str, opt_level: OptLevel, obj_path: &Path, pic: bool) -> Result<u64, Error> {
    let tools = resolve_tools(&["opt", "llc"])?;
    let (opt, llc) = (&tools[0], &tools[1]);
    verify_with(opt, ll)?;
    let level = opt_level.level();
    let bitcode = piped(
        opt,
        Command::new(opt).args([&format!("-passes=default<O{level}>"), "-o", "-", "-"]),
        ll.as_bytes(),
    )?;
    let mut cmd = Command::new(llc);
    // Tail merging folds identical trap calls and keeps one callsite's debug
    // location, losing the inlined frames of the other callsites.
    cmd.args([&format!("-O={level}"), "-filetype=obj", "-pick-merged-source-locations",
        "-pass-remarks-analysis=prologepilog"]);
    if pic || cfg!(target_os = "linux") {
        cmd.arg("-relocation-model=pic");
    }
    cmd.args(["-o", "-", "-"]);
    let object = piped(llc, &mut cmd, &bitcode.stdout)?;
    write_output(obj_path, write_atomic(obj_path, &object.stdout))?;
    Ok(stack_size(&String::from_utf8_lossy(&object.stderr)))
}

/// Room for `CALL_DEPTH` copies of the largest frame, from the frame sizes
/// reported by `llc`, and for the runtime and the generated release and
/// comparison code below the innermost call.
fn stack_size(remarks: &str) -> u64 {
    const RUNTIME: u64 = 64 << 20;
    // Return address and saved registers, which the reported size leaves out.
    const SAVED: u64 = 256;
    let largest = remarks.lines()
        .filter_map(|line| line.split_once(" stack bytes in function ")?.0.rsplit(' ').next()?.parse::<u64>().ok())
        .max().unwrap_or(0);
    let calls = (largest + SAVED).saturating_mul(u64::from(crate::abi::CALL_DEPTH));
    calls.saturating_add(RUNTIME).next_multiple_of(1 << 16)
}

fn write_output<T>(path: &Path, result: io::Result<T>) -> Result<(), Error> {
    result.map(|_| ()).map_err(|e| Error::Output(format!("{}: {e}", path.display())))
}

/// Writes `bytes` to a new file beside `path`, then renames it over `path`.
fn write_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let temp = path.with_file_name(format!(".fortis-object-{}", std::process::id()));
    let done = std::fs::write(&temp, bytes).and_then(|()| std::fs::rename(&temp, path));
    if done.is_err() {
        let _ = std::fs::remove_file(&temp);
    }
    done
}

/// Creates a new temporary build directory beside `exe`, so that the finished
/// files are renamed into place and never written there. An earlier process with
/// the same id may have left its directory behind, so a taken name is skipped.
fn create_build_dir(exe: &Path) -> Result<PathBuf, Error> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    loop {
        let temp = exe.with_file_name(format!(
            ".fortis-build-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        match std::fs::create_dir(&temp) {
            Ok(()) => return Ok(temp),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(Error::Output(format!("{}: {e}", temp.display()))),
        }
    }
}

/// Compiles and links a native executable, then moves it to the requested path.
pub fn build_executable(ll: &str, level: OptLevel, runtime: &Path, exe: &Path) -> Result<(), Error> {
    interrupt::watch();
    let result = build_executable_inner(ll, level, runtime, exe);
    interrupt::finish();
    result
}

fn build_executable_inner(ll: &str, level: OptLevel, runtime: &Path, exe: &Path) -> Result<(), Error> {
    let temp = create_build_dir(exe)?;
    let object = temp.join("main.o");
    // Linked under its final name: the executable records the name of its PDB.
    let binary = temp.join(exe.file_name().unwrap_or_else(|| std::ffi::OsStr::new("main.exe")));
    let result = compile_to_object(ll, level, &object, false)
        .and_then(|stack| link_executable(&object, runtime, &binary, stack))
        .and_then(|()| {
            if interrupt::caught() {
                return Err(Error::Output("interrupted".into()));
            }
            write_output(exe, std::fs::rename(&binary, exe))?;
            let pdb = binary.with_extension("pdb");
            if pdb.is_file() {
                let target = exe.with_extension("pdb");
                write_output(&target, std::fs::rename(&pdb, &target))?;
            }
            Ok(())
        });
    let _ = std::fs::remove_dir_all(temp);
    result
}

/// Turns an interrupt into a flag so that cleanup runs before the process ends.
mod interrupt {
    use std::sync::Once;
    use std::sync::atomic::{AtomicI32, Ordering};

    static ONCE: Once = Once::new();
    static CAUGHT: AtomicI32 = AtomicI32::new(0);

    #[cfg(unix)]
    mod system {
        const SIGINT: i32 = 2;
        const SIGTERM: i32 = 15;
        const SIG_DFL: usize = 0;

        unsafe extern "C" {
            fn signal(sig: i32, handler: usize) -> usize;
            fn raise(sig: i32) -> i32;
        }

        extern "C" fn catch(sig: i32) {
            super::note(sig);
        }

        pub fn listen() {
            let handler = catch as *const () as usize;
            unsafe {
                signal(SIGINT, handler);
                signal(SIGTERM, handler);
            }
        }

        pub fn end(sig: i32) -> ! {
            unsafe {
                signal(sig, SIG_DFL);
                raise(sig);
            }
            std::process::exit(128 + sig)
        }
    }

    #[cfg(windows)]
    mod system {
        type Handler = extern "system" fn(u32) -> i32;

        unsafe extern "system" {
            fn SetConsoleCtrlHandler(handler: Option<Handler>, add: i32) -> i32;
        }

        /// Ctrl+C and Ctrl+Break are events 0 and 1; closing the console is
        /// left to the system.
        extern "system" fn catch(event: u32) -> i32 {
            if event > 1 {
                return 0;
            }
            super::note(0xC000_013A_u32 as i32);
            1
        }

        pub fn listen() {
            unsafe { SetConsoleCtrlHandler(Some(catch), 1) };
        }

        pub fn end(status: i32) -> ! {
            std::process::exit(status)
        }
    }

    fn note(cause: i32) {
        let _ = CAUGHT.compare_exchange(0, cause, Ordering::SeqCst, Ordering::SeqCst);
    }

    pub fn watch() {
        ONCE.call_once(system::listen);
    }

    pub fn caught() -> bool {
        CAUGHT.load(Ordering::SeqCst) != 0
    }

    pub fn finish() {
        let cause = CAUGHT.load(Ordering::SeqCst);
        if cause != 0 {
            system::end(cause);
        }
    }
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

/// Links a Fortis object with the supplied native runtime archive and gives the
/// program `stack` bytes of stack.
pub fn link_executable(object: &Path, runtime: &Path, exe: &Path, stack: u64) -> Result<(), Error> {
    match Target::host()? {
        Target::WindowsMsvc => link_msvc(object, runtime, exe, stack),
        Target::LinuxElf => {
            let cc = Path::new("cc");
            checked(cc, Command::new(cc).args([object, runtime]).args(["-pie", "-ldl", "-lpthread", "-lm", "-lrt", "-lutil"])
                .arg(format!("-Wl,-z,stack-size={stack}")).arg("-o").arg(exe).output(), false)?;
            Ok(())
        }
    }
}

fn link_msvc(object: &Path, runtime: &Path, exe: &Path, stack: u64) -> Result<(), Error> {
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
    cmd.args(["/NOLOGO", "/MACHINE:X64", "/SUBSYSTEM:CONSOLE", "/DEBUG", "/INCREMENTAL:NO",
        // Record the name of the PDB, not the folder the program was built in.
        "/PDBALTPATH:%_PDB%"])
        .arg(format!("/STACK:{stack}")).arg(out).args([object, runtime]).args([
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
    fn the_stack_holds_every_permitted_call() {
        let remarks = "remark: a.ft:3:1: 40 stack bytes in function 'f'\n\
                       remark: <unknown>:0:0: 1000000 stack bytes in function 'g'\n";
        assert!(stack_size(remarks) > 120 * 1_000_000);
        assert!(stack_size("") >= 64 << 20);
    }

    #[test]
    fn a_failed_atomic_replacement_leaves_no_temporary_file() {
        let root = std::env::temp_dir()
            .join(format!("fortis-atomic-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let target = root.join("out");
        std::fs::create_dir(&target).unwrap();
        assert!(write_atomic(&target, b"new").is_err());
        assert!(target.is_dir());
        let names: Vec<std::ffi::OsString> = std::fs::read_dir(&root)
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(names, [std::ffi::OsString::from("out")]);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_leftover_build_directory_is_skipped() {
        let exe = std::env::temp_dir().join("main.exe");
        let taken: Vec<_> = (0..3)
            .map(|n| exe.with_file_name(format!(".fortis-build-{}-{n}", std::process::id())))
            .collect();
        for dir in &taken {
            std::fs::create_dir_all(dir).unwrap();
        }
        let fresh = create_build_dir(&exe);
        for dir in &taken {
            std::fs::remove_dir(dir).unwrap();
        }
        let fresh = fresh.unwrap();
        assert!(!taken.contains(&fresh));
        std::fs::remove_dir(fresh).unwrap();
    }

    fn installed_layout(name: &str) -> PathBuf {
        let root = std::env::temp_dir()
            .join(format!("fortis-llvm-order-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("bin")).unwrap();
        std::fs::create_dir_all(root.join("llvm/bin")).unwrap();
        std::fs::write(root.join("bin").join(tool_file("fortis")), b"").unwrap();
        std::fs::canonicalize(root).unwrap()
    }

    #[test]
    fn the_llvm_beside_the_installed_compiler_is_searched_first() {
        let root = installed_layout("first");
        let exe = root.join("bin").join(tool_file("fortis"));
        let prefix = std::ffi::OsStr::new("/sys/llvm");
        let joined = std::env::join_paths(["/tools", "/usr/bin"]).unwrap();
        let dirs = search_directories(Some(&exe), Some(prefix), Some(&joined));
        assert_eq!(dirs[0], root.join("llvm").join("bin"));
        assert_eq!(dirs[1], PathBuf::from("/sys/llvm").join("bin"));
        assert_eq!(dirs[2], PathBuf::from("/tools"));
        assert_eq!(dirs[3], PathBuf::from("/usr/bin"));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn a_symbolic_link_to_the_compiler_finds_the_llvm_at_its_real_home() {
        let root = installed_layout("link");
        let link = std::env::temp_dir()
            .join(format!("fortis-llvm-link-{}", std::process::id()));
        let _ = std::fs::remove_file(&link);
        std::os::unix::fs::symlink(
            root.join("bin").join(tool_file("fortis")),
            &link,
        )
        .unwrap();
        let dirs = search_directories(Some(&link), None, None);
        assert_eq!(dirs[0], root.join("llvm").join("bin"));
        let _ = std::fs::remove_file(&link);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn without_an_installed_llvm_the_old_order_stays() {
        let dirs = search_directories(None, Some(std::ffi::OsStr::new("")), Some(std::ffi::OsStr::new("/bin")));
        assert_eq!(dirs[0], PathBuf::from("/bin"));
        let dirs = search_directories(None, Some(std::ffi::OsStr::new("/p")), None);
        assert_eq!(dirs[0], PathBuf::from("/p").join("bin"));
    }
}
