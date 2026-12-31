//! Runs the native corpus and the programs in `tests/shadow` through the textual
//! LLVM backend and compares every program with the MIR-VM: exit code, stdout, and
//! the whole of stderr. A program that the backend cannot lower is a failure.
//!
//! `FORTIS_SHADOW=<part of a path>,...` limits the run to matching programs.

#[path = "support/native.rs"]
mod native;

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use fortis::llvm_bridge;
use fortis_diagnostics::{Sink, SourceFile, Span};
use fortis_interp::{Detail, Escape, Output};
use fortis_llvm::OptLevel;

/// Programs beyond the corpus: contracts, removed checks, rollbacks, and cells.
const EXTRA: &str = "crates/fortis/tests/shadow";
const STACK: usize = 64 * 1024 * 1024;
const PATIENCE: Duration = Duration::from_secs(60);

#[derive(Default)]
struct Captured {
    stdout: String,
    stderr: String,
}

impl Output for Captured {
    fn line(&mut self, text: &str) {
        self.stdout.push_str(text);
        self.stdout.push('\n');
    }

    fn text(&mut self, text: &str) {
        self.stdout.push_str(text);
    }

    fn err(&mut self, text: &str) {
        self.stderr.push_str(text);
    }
}

#[derive(Debug, PartialEq)]
struct Outcome {
    code: i32,
    stdout: String,
    stderr: String,
}

enum Verdict {
    Matched,
    Skipped(String),
    Invalid(String),
    Differs(String),
}

fn unescape(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(next) = chars.next() {
                match next {
                    '"' => out.push('"'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    '\\' => out.push('\\'),
                    _ => {
                        out.push('\\');
                        out.push(next);
                    }
                }
            } else {
                out.push('\\');
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Text for stdin from the `//@ stdin:` directive.
fn input(source: &str) -> String {
    source.lines().filter_map(|l| l.strip_prefix("//@")?.trim_start().strip_prefix("stdin:"))
        .map(|v| unescape(v.trim().trim_matches('"')))
        .last().unwrap_or_default()
}

#[test]
fn directive_escapes_are_parsed_once() {
    assert_eq!(input(r#"//@ stdin: "\\n\r""#), "\\n\r");
}

fn text_at(files: &[SourceFile], at: Span) -> &str {
    &files[at.file as usize].src[at.start as usize..at.end as usize]
}

/// What `fortis run` prints for a stopped program.
fn said(files: &[SourceFile], stop: &Escape) -> String {
    let line = |reason, subject: &str, at: Span| {
        let file = &files[at.file as usize];
        fortis_trap::trap_line(reason, subject, &file.name, file.line_col(at.start).0)
    };
    match stop {
        Escape::Broken(at) => line(fortis_trap::Reason::AssertionFailed, text_at(files, *at), *at) + "\n",
        Escape::Fault(fault) => {
            let reason = fault.reason().unwrap_or_else(|| panic!("internal fault {fault:?}"));
            let site = fault.site().expect("a fault without a site");
            let subject = match fault.detail() {
                Detail::None => text_at(files, site).to_string(),
                Detail::Pair(index, length) => fortis_trap::pair_detail(index, length),
                Detail::Literal(at) => text_at(files, at).trim_matches('"').to_string(),
                Detail::Said(index) => fortis_interp::said(index),
                Detail::Arena(label) => format!("{} in arena {}", text_at(files, site), text_at(files, label)),
            };
            let mut out = line(reason, &subject, site) + "\n";
            if let Some(why) = fault.because_said() {
                out += &format!("  absent because: {why}\n");
            }
            out
        }
        other => panic!("unexpected stop {other:?}"),
    }
}

fn run_native(exe: &Path, stdin: &str) -> Outcome {
    let mut child = Command::new(exe).env("FORTIS_CHECK_LEAKS", "1")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    // A program that never reads may close the pipe first.
    let _ = child.stdin.take().unwrap().write_all(stdin.as_bytes());
    let (mut out, mut err) = (child.stdout.take().unwrap(), child.stderr.take().unwrap());
    let read = |pipe: &mut dyn Read| {
        let mut bytes = Vec::new();
        pipe.read_to_end(&mut bytes).unwrap();
        String::from_utf8_lossy(&bytes).into_owned()
    };
    std::thread::scope(|s| {
        let out = s.spawn(move || read(&mut out));
        let err = s.spawn(move || read(&mut err));
        let started = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if started.elapsed() > PATIENCE {
                child.kill().unwrap();
            }
            std::thread::sleep(Duration::from_millis(2));
        };
        Outcome { code: status.code().unwrap_or(-1), stdout: out.join().unwrap(), stderr: err.join().unwrap() }
    })
}

fn first_difference(level: OptLevel, want: &Outcome, got: &Outcome) -> String {
    let shorten = |s: &str| s.chars().take(300).collect::<String>();
    if want.code != got.code || want.stderr != got.stderr {
        return format!("{level:?}: exit {} instead of {}\n  want stderr {:?}\n  got stderr  {:?}",
            got.code, want.code, shorten(&want.stderr), shorten(&got.stderr));
    }
    let (n, (a, b)) = want.stdout.lines().map(Some).chain(std::iter::repeat(None))
        .zip(got.stdout.lines().map(Some).chain(std::iter::repeat(None)))
        .enumerate().find(|(_, (a, b))| a != b || a.is_none()).unwrap();
    format!("{level:?}: stdout line {}\n  want {a:?}\n  got  {b:?}", n + 1)
}

fn compare(path: &Path, work: &Path) -> Verdict {
    let source = std::fs::read_to_string(path).unwrap();
    let stdin = input(&source.replace("\r\n", "\n"));
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&path.to_string_lossy(), &mut sink);
    let program = program.unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{}: {:?}", path.display(), sink.diagnostics()));
    let mut checked = prepared.checked;
    checked.sites.locate(&files);
    let ll = match llvm_bridge::module(&program, &checked, &prepared.constants, &files) {
        Ok(ll) => ll,
        Err(e) => return Verdict::Skipped(e.to_string()),
    };
    if let Err(e) = fortis_llvm::verify_ir(&ll) {
        std::fs::write(work.with_extension("ll"), &ll).unwrap();
        return Verdict::Invalid(e.to_string());
    }
    fortis_interp::set_input(&stdin);
    let mut vm = Captured::default();
    let code = match fortis_interp::run_prepared(&program, &checked, &prepared.constants, &mut vm) {
        Ok(_) => 0,
        Err(stop) => {
            vm.stderr += &said(&files, &stop);
            101
        }
    };
    match path.file_name().and_then(|name| name.to_str()) {
        Some("optional_defaults.ft") => assert_eq!((code, vm.stdout.as_str()), (0, "7\n11\n19\n23\n")),
        Some("cell_optional_unset.ft") => {
            assert_eq!(code, 0);
            assert!(vm.stdout.starts_with("R1021 FieldUnset"), "{}", vm.stdout);
            assert!(vm.stdout.ends_with("41\n"), "{}", vm.stdout);
        }
        Some("cell_fatal_discards_mail.ft") => assert_eq!((code, vm.stdout.as_str()), (101, "NOW\n")),
        _ => {}
    }
    let want = Outcome { code, stdout: vm.stdout, stderr: vm.stderr };
    let exe = work.with_extension("exe");
    for level in [OptLevel::O0, OptLevel::O3] {
        if let Err(e) = llvm_bridge::link(&ll, level, &exe) {
            return Verdict::Invalid(format!("{level:?}: {e}"));
        }
        let got = run_native(&exe, &stdin);
        let _ = std::fs::remove_file(&exe);
        if got != want {
            return Verdict::Differs(first_difference(level, &want, &got));
        }
    }
    Verdict::Matched
}

#[test]
fn native_corpus_matches_the_vm() {
    native::runtime();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let list = std::fs::read_to_string(root.join("spec/native.txt")).unwrap();
    let corpus = list.lines().map(str::trim).filter(|l| l.ends_with(".ft")).map(str::to_string);
    let extra = std::fs::read_dir(root.join(EXTRA)).unwrap()
        .map(|file| format!("{EXTRA}/{}", file.unwrap().file_name().to_string_lossy()));
    let programs = corpus.chain(extra).collect::<Vec<_>>();
    let only = std::env::var("FORTIS_SHADOW").unwrap_or_default();
    let chosen = programs.iter()
        .filter(|p| only.split(',').any(|part| p.contains(part))).collect::<Vec<_>>();
    let work = std::env::temp_dir().join(format!("fortis-shadow-{}", std::process::id()));
    std::fs::create_dir_all(&work).unwrap();
    // The working directory gives the sources the paths that the user would see.
    std::env::set_current_dir(&root).unwrap();

    let next = AtomicUsize::new(0);
    let verdicts = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));
        for _ in 0..workers {
            std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(name) = chosen.get(i) else { break };
                let place: PathBuf = work.join(format!("p{i}"));
                let ran = std::panic::catch_unwind(|| compare(Path::new(name), &place));
                let verdict = ran.unwrap_or_else(|payload| {
                    let why = payload.downcast_ref::<&str>().map(|s| (*s).to_string())
                        .or_else(|| payload.downcast_ref::<String>().cloned())
                        .unwrap_or_else(|| "unknown panic".into());
                    Verdict::Differs(format!("the compiler panicked: {why}"))
                });
                verdicts.lock().unwrap().insert(*name, verdict);
            }).unwrap();
        }
    });

    let verdicts = verdicts.into_inner().unwrap();
    let (mut matched, mut added) = (0, 0);
    let (mut skipped, mut invalid, mut differs) = (Vec::new(), Vec::new(), Vec::new());
    for (name, verdict) in &verdicts {
        match verdict {
            Verdict::Matched if name.starts_with(EXTRA) => added += 1,
            Verdict::Matched => matched += 1,
            Verdict::Skipped(why) => skipped.push(format!("{name}: {why}")),
            Verdict::Invalid(why) => invalid.push(format!("{name}: {why}")),
            Verdict::Differs(why) => differs.push(format!("{name}: {why}")),
        }
    }
    println!("shadow: {} programs, {matched} of the corpus and {added} extra matched, {} skipped, {} differ, {} rejected by LLVM",
        verdicts.len(), skipped.len(), differs.len(), invalid.len());
    if invalid.is_empty() {
        let _ = std::fs::remove_dir_all(&work);
    }
    assert!(!verdicts.is_empty(), "no program matches FORTIS_SHADOW={only}");
    assert_eq!(matched + added, verdicts.len(), "skipped:\n{}\nrejected by LLVM:\n{}\ndiffer:\n{}",
        skipped.join("\n"), invalid.join("\n"), differs.join("\n"));
}
