use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

#[path = "native.rs"]
mod native;

static NEXT: AtomicU64 = AtomicU64::new(0);

fn compiler(command: &str, source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg(command)
        .arg(source)
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn temp_source(text: &str) -> (PathBuf, PathBuf) {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let serial = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir()
        .join(format!("fortis-cell-{}-{serial:020}-{id:06}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let source = dir.join("probe.ft");
    std::fs::write(&source, text).unwrap();
    (dir, source)
}

#[allow(dead_code)]
pub fn run_compiler(command: &str, text: &str) -> Output {
    let (dir, source) = temp_source(text);
    let out = compiler(command, &source);
    std::fs::remove_dir_all(dir).unwrap();
    out
}

pub fn three_ways(text: &str, code: i32) -> Output {
    let (dir, source) = temp_source(text);
    let run = compiler("run", &source);
    assert_eq!(run.status.code(), Some(code), "{run:?}\n{text}");
    let got = native::cli("native", &source, b"", "");
    assert_eq!(got.status.code(), Some(code), "{got:?}\n{text}");
    assert_eq!(got.stdout, run.stdout, "{got:?}\n{text}");
    assert_eq!(got.stderr, run.stderr, "{got:?}\n{text}");
    std::fs::remove_dir_all(dir).unwrap();
    run
}

/// Counts emitted bodies for each specialization prefix.
#[allow(dead_code)]
pub fn machine_copies(text: &str, prefixes: &[&str]) -> Vec<usize> {
    let (dir, source) = temp_source(text);
    let mut sink = fortis_diagnostics::Sink::new();
    let (_, program) = fortis::load_path(&source, &mut sink);
    let program = program.unwrap();
    let prepared = fortis::prepare(&program, &mut sink).unwrap();
    let unit = fortis_interp::lowered(&program, &prepared.checked, &prepared.constants).unwrap();
    let mut names: Vec<_> = unit.by_name.keys().collect();
    names.sort_unstable();
    let out = compiler("llvm", &source);
    std::fs::remove_dir_all(dir).unwrap();
    assert!(out.status.success(), "{out:?}");
    let ir = String::from_utf8(out.stdout).unwrap();
    prefixes.iter().map(|prefix| names.iter().enumerate().filter(|(id, name)| {
        name.starts_with(prefix) && ir.lines().any(|line| {
            line.starts_with("define internal ") && line.contains(&format!("@ft.f{id}("))
        })
    }).count()).collect()
}
