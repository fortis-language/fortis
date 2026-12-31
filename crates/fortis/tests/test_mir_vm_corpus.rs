//! Full corpus verification on the typed MIR-VM (with debug `verify_graph`).

use std::fs;
use std::path::{Path, PathBuf};

use fortis_diagnostics::Sink;
use fortis_interp::{CONST_BUDGET, prepare_consts, run_prepared, run_proofs_prepared, Output};

#[derive(Default)]
struct Discard;

impl Output for Discard {
    fn line(&mut self, _: &str) {}
    fn text(&mut self, _: &str) {}
    fn err(&mut self, _: &str) {}
}

/// Recursively discovers `.ft` programs using the same rules as `tools/probes.py`:
/// 1. directly inside `root`;
/// 2. named `main.ft` (entry point of a multi-file probe/project);
/// 3. in a subdirectory with no `main.ft` in its ancestor chain up to `root`.
fn collect_ft_files(root: &Path, out: &mut Vec<PathBuf>) {
    fn walk(root: &Path, cur: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(cur) else {
            return;
        };
        let mut paths: Vec<PathBuf> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
        paths.sort();
        for path in paths {
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with('.') {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, out);
                continue;
            }
            if path.extension().and_then(|e| e.to_str()) != Some("ft") {
                continue;
            }
            if cur == root || name == "main.ft" {
                out.push(path);
                continue;
            }
            let mut module_of_probe = false;
            let mut d = cur;
            while d != root {
                if d.join("main.ft").is_file() {
                    module_of_probe = true;
                    break;
                }
                let Some(parent) = d.parent() else {
                    break;
                };
                d = parent;
            }
            if !module_of_probe {
                out.push(path);
            }
        }
    }
    walk(root, root, out);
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

fn parse_directives(text: &str) -> (String, bool) {
    let normalized = text.replace("\r\n", "\n").replace('\r', "\n");
    let mut stdin = String::new();
    let mut ignored = false;
    for line in normalized.lines() {
        let Some(rest) = line.strip_prefix("//@") else {
            continue;
        };
        let rest = rest.trim_start();
        let Some((key, value)) = rest.split_once(':') else {
            continue;
        };
        let key = key.trim_end();
        let value = value.trim();
        if key == "stdin" {
            stdin = unescape(value.trim_matches('"'));
        } else if key == "ignore" {
            ignored = true;
        }
    }
    (stdin, ignored)
}

#[test]
fn directive_escapes_are_parsed_once() {
    let (stdin, _) = parse_directives(r#"//@ stdin: "\\n\r""#);
    assert_eq!(stdin, "\\n\r");
}

#[test]
fn corpus_runs_on_mir_vm_with_verify() {
    const ROOM: usize = 64 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(ROOM)
        .spawn(run_corpus)
        .expect("corpus thread")
        .join()
        .expect("corpus panicked");
}

fn run_corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
    let mut files = Vec::new();
    collect_ft_files(&root.join("probes"), &mut files);
    collect_ft_files(&root.join("examples"), &mut files);

    let mut checked_programs = 0usize;
    let mut const_preps = 0usize;
    let mut main_runs = 0usize;
    let mut proofs_run = 0usize;
    let mut verify_failures = Vec::new();

    for path in &files {
        let source = fs::read_to_string(path).unwrap_or_default();
        let (stdin, ignored) = parse_directives(&source);
        if ignored {
            continue;
        }

        let shown = path.to_string_lossy().to_string();
        let mut sink = Sink::new();
        let (_, Ok(program)) = fortis::load(&shown, &mut sink) else {
            continue;
        };
        if sink.has_errors() {
            continue;
        }
        let Some(prepared) = fortis::prepare(&program, &mut sink) else {
            continue;
        };
        if sink.has_errors() {
            continue;
        }
        checked_programs += 1;
        let checked = &prepared.checked;
        let consts = match prepare_consts(&program, checked, CONST_BUDGET) {
            Ok(c) => {
                const_preps += 1;
                c
            }
            Err(fortis_interp::ConstStop::Fell(_, f))
                if f == fortis_interp::Fault::UnresolvedBinding =>
            {
                verify_failures.push(format!("{}: const lowering/verify failed", path.display()));
                continue;
            }
            Err(_) => continue,
        };

        if program.functions.iter().any(|f| f.name == "main") {
            fortis_interp::set_input(&stdin);
            let mut out = Discard;
            let res = run_prepared(&program, checked, &consts, &mut out);
            main_runs += 1;
            if let Err(fortis_interp::Escape::Fault(f)) = res
                && f == fortis_interp::Fault::UnresolvedBinding
            {
                verify_failures.push(format!("{}: main run unresolved binding", path.display()));
            }
        }

        if !program.tests.is_empty() {
            fortis_interp::set_input("");
            let mut out = Discard;
            let proofs = run_proofs_prepared(&program, checked, &consts, &mut out);
            proofs_run += proofs.len();
            for (name, proof) in proofs {
                if let fortis_interp::Proof::Fell(fortis_interp::Escape::Fault(f)) = proof
                    && f == fortis_interp::Fault::UnresolvedBinding
                {
                    verify_failures.push(format!(
                        "{}::{}: proof unresolved binding",
                        path.display(),
                        name
                    ));
                }
            }
        }
    }

    println!(
        "MIR-VM corpus: {checked_programs} checked programs, {const_preps} const preps, \
         {main_runs} main runs, {proofs_run} proofs, {} internal failures",
        verify_failures.len()
    );
    assert!(
        verify_failures.is_empty(),
        "MIR-VM corpus failures ({}):\n{}",
        verify_failures.len(),
        verify_failures.join("\n")
    );
}
