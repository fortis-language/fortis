//! Loading and assembling a program from modules.
//!
//! Kept separate from the CLI entry point because both the compiler binary
//! and example tests must assemble programs identically.

use fortis_diagnostics::{
    Diagnostic, FileId, Sink, SourceFile, Span, codes,
};
use fortis_lexer::Lexer;
use fortis_tree::UseDecl;

mod bodies;
pub use bodies::{checked_graphs, placed_frees};
mod link;
pub mod llvm_bridge;
pub mod owning {
    pub use fortis_check::{owning_params, owning_params_of};
    pub use fortis_graph::owning::*;
}
pub use owning::{
    given_parts, given_reads, looking_names, owning_names,
    owning_params, owning_params_of, ref_bindings,
};
mod prepare;
pub use prepare::{Prepared, prepare};
mod routines;
pub use routines::{Routine, proven, routines};
mod source;
pub use source::{
    ReadError, ReadProblem, read_embedded, read_source, shown_path,
};

/// Failure kind when loading a program fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stopped {
    /// Entry file could not be read (exit code 2).
    Input,
    /// A module referenced by `use` could not be read (exit code 1).
    Module,
}

/// Read the entry file and every module it imports.
///
/// Breadth-first order assigns file IDs in read order (entry file first),
/// matching diagnostics to their sources. Already-read files are returned
/// even on failure so diagnostics from imported modules can display their
/// own source text.
pub fn load(
    entry: &str,
    sink: &mut Sink,
) -> (Vec<SourceFile>, Result<fortis_tree::Program, Stopped>) {
    load_path(std::path::Path::new(entry), sink)
}

/// Read and assemble a program at a filesystem path.
pub fn load_path(
    entry: &std::path::Path,
    sink: &mut Sink,
) -> (Vec<SourceFile>, Result<fortis_tree::Program, Stopped>) {
    let root = entry.parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_default();

    let mut files: Vec<SourceFile> = Vec::new();
    let mut program = fortis_tree::Program::default();
    let mut queue: Vec<(std::path::PathBuf, Option<UseDecl>, bool, bool)> =
        vec![(entry.to_path_buf(), None, true, false)];
    let mut modules = link::Modules {
        paths: Vec::new(),
        links: Vec::new(),
    };
    let mut seen: Vec<std::path::PathBuf> = Vec::new();

    while !queue.is_empty() {
        let (path, named, written, embedded) = queue.remove(0);
        let from = named.as_ref().map(|u| u.span);
        let itself = std::fs::canonicalize(&path)
            .unwrap_or_else(|_| path.clone());
        let target = match seen.iter().position(|s| *s == itself) {
            Some(known) => known,
            None => seen.len(),
        };
        if let Some(u) = &named {
            let name = match written {
                true => u.path.last().cloned().unwrap_or_default(),
                false => String::new(),
            };
            let full = u.path.join("::");
            if target == seen.len() {
                modules.paths.push(Some(full.clone()));
            }
            modules.links.push(link::Link {
                user: u.span.file,
                name,
                path: full,
                target: target as u32,
                span: u.span,
                written,
            });
        } else {
            modules.paths.push(None);
        }
        if target < seen.len() {
            continue;
        }
        seen.push(itself);

        let shown = shown_path(&path);
        if !embedded {
            if let Some(u) = &named {
                if let Some(found) = source::case_mismatch(&root, &u.path) {
                    let found = shown_path(&found);
                    let message = format!(
                        "module file {shown} was not found; \
                         found {found} with different case"
                    );
                    sink.error(codes::E8001, message, from);
                    return (files, Err(Stopped::Module));
                }
            }
        }
        let src = match if embedded {
            read_embedded(&path)
        } else {
            read_source(&path)
        } {
            Ok(src) => src,
            Err(error) => {
                let (code, stopped) = match (&from, error.problem) {
                    (None, ReadProblem::NotUtf8) => {
                        (codes::E0002, Stopped::Input)
                    }
                    (None, _) => (codes::E0001, Stopped::Input),
                    (Some(_), ReadProblem::Missing) => {
                        (codes::E8001, Stopped::Module)
                    }
                    (Some(_), _) => (codes::E8002, Stopped::Module),
                };
                let message = match (&from, error.problem) {
                    (Some(_), ReadProblem::Missing) => {
                        format!("module file {shown} was not found")
                    }
                    _ => error.message,
                };
                sink.error(code, message, from);
                return (files, Err(stopped));
            }
        };
        if src.len() > fortis_diagnostics::LONGEST_FILE {
            let says = format!(
                "file {shown} is longer than the language parses: \
                 limit {} bytes",
                fortis_diagnostics::LONGEST_FILE
            );
            sink.error(fortis_diagnostics::codes::E0003, says, from);
            return (files, Err(Stopped::Input));
        }
        let id = files.len() as u32;
        let file = SourceFile::new(id, shown, src);
        let tokens = Lexer::new(&file, sink).tokenize();
        let called = library_paths(&tokens);
        let mut part = fortis_parser::parse(tokens, sink);
        files.push(file);

        let uses = part.uses.iter().map(|u| (u.clone(), true));
        let calls = called.into_iter().map(|u| (u, false));
        for (u, written) in uses.chain(calls) {
            let embedded =
                u.path.first().is_some_and(|first| first == "std");
            let mut next =
                if embedded { Default::default() } else { root.clone() };
            for step in &u.path {
                next.push(step);
            }
            next.set_extension("ft");
            queue.push((next, Some(u), written, embedded));
        }
        program.functions.append(&mut part.functions);
        program.enums.append(&mut part.enums);
        program.types.append(&mut part.types);
        program.uses.append(&mut part.uses);
        program.tests.append(&mut part.tests);
        program.consts.append(&mut part.consts);
    }
    let Some(order) = module_order(&modules, &files, sink) else {
        return (files, Err(Stopped::Module));
    };
    let mut rank = vec![0; files.len()];
    for (at, id) in order.iter().enumerate() {
        rank[*id as usize] = at;
    }
    program.consts.sort_by_key(|c| rank[c.name_span.file as usize]);
    program.imported_files = modules
        .paths
        .iter()
        .enumerate()
        .filter_map(|(id, path)| path.as_ref().map(|_| id as u32))
        .collect();
    link::link(&mut program, &modules, &files, sink);
    (files, Ok(program))
}

/// Topological file order: dependencies precede files that `use` them.
fn module_order(
    modules: &link::Modules,
    files: &[SourceFile],
    sink: &mut Sink,
) -> Option<Vec<FileId>> {
    fn visit(
        u: FileId,
        mods: &link::Modules,
        files: &[SourceFile],
        col: &mut [u8],
        st: &mut Vec<FileId>,
        ord: &mut Vec<FileId>,
        sink: &mut Sink,
    ) -> bool {
        col[u as usize] = 1;
        st.push(u);
        for l in &mods.links {
            if l.user != u || !(l.written || l.user != l.target) {
                continue;
            }
            if col[l.target as usize] == 1 {
                cycle(l.target, l.span, mods, files, st, sink);
                return false;
            }
            if col[l.target as usize] == 0
                && !visit(l.target, mods, files, col, st, ord, sink)
            {
                return false;
            }
        }
        st.pop();
        col[u as usize] = 2;
        ord.push(u);
        true
    }
    let mut col = vec![0u8; files.len()];
    let mut ord = Vec::with_capacity(files.len());
    let mut st = Vec::new();
    for id in 0..files.len() as FileId {
        if col[id as usize] == 0
            && !visit(
                id, modules, files, &mut col, &mut st, &mut ord, sink,
            )
        {
            return None;
        }
    }
    Some(ord)
}

/// `E8016`: closing `use` edge completes a module cycle.
fn cycle(
    v: FileId,
    at: Span,
    modules: &link::Modules,
    files: &[SourceFile],
    stack: &[FileId],
    sink: &mut Sink,
) {
    let name = |id: FileId| {
        modules.paths[id as usize]
            .clone()
            .unwrap_or_else(|| files[id as usize].name.clone())
    };
    let message = if stack.last() == Some(&v) {
        format!("module `{}` uses itself", name(v))
    } else {
        let start = stack.iter().position(|&id| id == v).unwrap_or(0);
        let mut chain: Vec<String> =
            stack[start..].iter().map(|&id| name(id)).collect();
        chain.push(name(v));
        format!("module cycle: `{}`", chain.join(" -> "))
    };
    sink.push(
        Diagnostic::error(codes::E8016, message, at).with_note(
            "the `use` graph must be acyclic: a module is computed \
             after the modules it uses",
        ),
    );
}

/// Standard library modules referenced by path (e.g. `std::io::line(`
/// implies `std::io` without an explicit `use`).
fn library_paths(tokens: &[fortis_lexer::Token]) -> Vec<UseDecl> {
    use fortis_lexer::TokenKind::{ColonColon, Ident};
    let mut found: Vec<UseDecl> = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let start = at;
        let mut path = Vec::new();
        while let Ident(name) = &tokens[at].kind {
            path.push(name.clone());
            let more = tokens.get(at + 1).map(|t| &t.kind);
            if more != Some(&ColonColon) || at + 2 >= tokens.len() {
                break;
            }
            at += 2;
        }
        if path.len() > 2
            && path[0] == "std"
            && path.as_slice() != ["std", "cell", "Addr"]
            && !after_use(tokens, start)
        {
            path.pop();
            if path.len() > 2 && !source::has_standard_module(&path) {
                let mut shorter = path.clone();
                shorter.pop();
                if source::has_standard_module(&shorter) {
                    path = shorter;
                }
            }
            if !found.iter().any(|u| u.path == path) {
                let span = tokens[start].span.to(tokens[at].span);
                found.push(UseDecl {
                    path,
                    span,
                    word_spans: Vec::new(),
                });
            }
        }
        scan_literal(tokens, start, &mut found);
        at += 1;
    }
    found
}

/// Whether the matched path appears immediately after `use`.
fn after_use(tokens: &[fortis_lexer::Token], start: usize) -> bool {
    start > 0
        && tokens[start - 1].kind
            == fortis_lexer::TokenKind::Keyword(fortis_lexer::Keyword::Use)
}

/// Module paths inside interpolated string literals.
fn scan_literal(
    tokens: &[fortis_lexer::Token],
    start: usize,
    found: &mut Vec<UseDecl>,
) {
    if let fortis_lexer::TokenKind::Str(parts) = &tokens[start].kind {
        scan_str_paths(parts, found);
    }
}

/// `std::...` paths inside an interpolated string fragment.
///
/// Interpolation fragments are lexed separately, so paths such as
/// `{std::text::byte_len(s)}` must be scanned here or their module would not
/// be loaded.
fn scan_str_paths(
    parts: &[fortis_lexer::StrPart],
    found: &mut Vec<UseDecl>,
) {
    for part in parts {
        let fortis_lexer::StrPart::Expr(text, span) = part else {
            continue;
        };
        if !text.contains("std::") {
            continue;
        }
        let file =
            SourceFile::new(span.file, String::new(), text.clone());
        let tokens = Lexer::new(&file, &mut Sink::new()).tokenize();
        for mut call in library_paths(&tokens) {
            call.span = Span::new(
                span.file,
                span.start + call.span.start,
                span.start + call.span.end,
            );
            if !found.iter().any(|u| u.path == call.path) {
                found.push(call);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module path matches the names on disk exactly, including case,
    /// on every system.
    #[test]
    fn a_module_name_with_other_case_is_refused() {
        let root = std::env::temp_dir()
            .join(format!("lang-case-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("Shop")).unwrap();
        std::fs::write(
            root.join("Shop").join("cart.ft"),
            "public n() as int (pure) { return 5; }",
        )
        .unwrap();
        std::fs::write(
            root.join("main.ft"),
            "use shop::cart;\n\nmain() { std::io::print(\"{cart::n()}\"); }\n",
        )
        .unwrap();

        let mut sink = Sink::new();
        let path = root.join("main.ft").display().to_string();
        let (_, program) = load(&path, &mut sink);
        let _ = std::fs::remove_dir_all(&root);

        assert_eq!(program, Err(Stopped::Module));
        assert_eq!(codes(&sink), ["E8001"]);
        let said = &sink.diagnostics()[0].message;
        assert!(said.contains("Shop/cart.ft"), "{said}");
    }

    /// Load a temporary multi-file program rooted at `main`.
    fn loaded(
        name: &str,
        files: &[(&str, &str)],
    ) -> (Vec<SourceFile>, Result<fortis_tree::Program, Stopped>, Sink) {
        let root = std::env::temp_dir()
            .join(format!("lang-dag-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (path, text) in files {
            let file = root.join(path);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        }
        let mut sink = Sink::new();
        let entry = root.join("main.ft").display().to_string();
        let (read, program) = load(&entry, &mut sink);
        let _ = std::fs::remove_dir_all(&root);
        (read, program, sink)
    }

    fn codes(sink: &Sink) -> Vec<String> {
        sink.diagnostics().iter().map(|d| d.code.to_string()).collect()
    }

    #[test]
    fn a_two_module_use_cycle_is_refused() {
        let files = [
            ("a.ft", "use b;"),
            ("b.ft", "use a;"),
            ("main.ft", "use a; main() {}"),
        ];
        let (read, program, sink) = loaded("cycle2", &files);
        assert_eq!(program, Err(Stopped::Module));
        assert_eq!(read.len(), 3);
        assert_eq!(codes(&sink), ["E8016"]);
        let said = &sink.diagnostics()[0];
        assert_eq!(said.message, "module cycle: `a -> b -> a`");
        assert!(said.notes[0].starts_with(
            "the `use` graph must be acyclic: a module is computed"
        ));
    }

    #[test]
    fn a_three_module_use_cycle_names_the_whole_chain() {
        let files = [
            ("a.ft", "use b;"),
            ("b.ft", "use c;"),
            ("c.ft", "use a;"),
            ("main.ft", "use a; main() {}"),
        ];
        let (_, program, sink) = loaded("cycle3", &files);
        assert_eq!(program, Err(Stopped::Module));
        assert_eq!(codes(&sink), ["E8016"]);
        assert_eq!(
            sink.diagnostics()[0].message,
            "module cycle: `a -> b -> c -> a`"
        );
    }

    #[test]
    fn a_module_that_uses_itself_is_refused() {
        let files = [
            ("a.ft", "use a;"),
            ("main.ft", "use a; main() {}"),
        ];
        let (_, program, sink) = loaded("cycle-self", &files);
        assert_eq!(program, Err(Stopped::Module));
        assert_eq!(codes(&sink), ["E8016"]);
        assert_eq!(
            sink.diagnostics()[0].message,
            "module `a` uses itself"
        );
    }

    #[test]
    fn a_cycle_through_the_entry_file_is_refused() {
        let files = [
            ("a.ft", "use main;"),
            ("main.ft", "use a; main() {}"),
        ];
        let (_, program, sink) = loaded("cycle-main", &files);
        assert_eq!(program, Err(Stopped::Module));
        assert_eq!(codes(&sink), ["E8016"]);
        let said = &sink.diagnostics()[0].message;
        assert!(said.starts_with("module cycle: `"), "{said}");
        assert!(said.contains(" -> a -> "), "{said}");
        assert!(said.ends_with("main.ft`"), "{said}");
    }

    #[test]
    fn a_diamond_of_modules_is_not_a_cycle() {
        let base = "public const BASE as int = 1;
            public bump(n as int) as int (pure) {
                return n + BASE;
            }";
        let a = "use base;
            public const A as int = base::bump(1);";
        let b = "use base;
            public const B as int = base::bump(2);";
        let main = "use a; use b;
            main() { std::io::print(\"{a::A + b::B}\"); }";
        let files = [
            ("base.ft", base),
            ("a.ft", a),
            ("b.ft", b),
            ("main.ft", main),
        ];
        let (_, program, mut sink) = loaded("diamond", &files);
        assert_eq!(codes(&sink), Vec::<String>::new());
        let program = program.expect("собирается");
        let names: Vec<&str> =
            program.consts.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["base::BASE", "a::A", "b::B"]);
        assert!(
            crate::prepare(&program, &mut sink).is_some(),
            "{:?}",
            sink.diagnostics()
        );
        let mut lines = Vec::new();
        fortis_interp::run(&program, &mut lines).unwrap();
        assert_eq!(lines, ["5"]);
    }

    fn totals(name: &str, uses: &str) -> Vec<String> {
        let limits = "public const BASE as int = 3;
            public get_base() as int (pure) { return BASE; }";
        let left = "use limits;
            public const RESULT as int = limits::get_base() + 1;";
        let main = format!(
            "{uses} const TOTAL as int = left::RESULT + \
             limits::get_base(); main() {{ std::io::print(\"{{TOTAL}}\"); }}"
        );
        let files = [
            ("limits.ft", limits),
            ("left.ft", left),
            ("main.ft", main.as_str()),
        ];
        let (_, program, mut sink) = loaded(name, &files);
        assert_eq!(codes(&sink), Vec::<String>::new());
        let program = program.expect("собирается");
        let names: Vec<&str> =
            program.consts.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["limits::BASE", "left::RESULT", "TOTAL"]);
        assert!(
            crate::prepare(&program, &mut sink).is_some(),
            "{:?}",
            sink.diagnostics()
        );
        let mut lines = Vec::new();
        fortis_interp::run(&program, &mut lines).unwrap();
        lines
    }

    #[test]
    fn the_use_order_does_not_change_constants() {
        let forward = "use left; use limits;";
        let backward = "use limits; use left;";
        for uses in [forward, backward] {
            assert_eq!(totals("order", uses), ["7"]);
        }
    }

    /// Module paths extracted directly from source tokens.
    fn paths(src: &str) -> Vec<Vec<String>> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        library_paths(&tokens)
            .into_iter()
            .map(|u| u.path)
            .collect()
    }

    #[test]
    fn an_explicit_use_does_not_pull_its_parent() {
        let found = paths("use std::io::stdin; main() { }");
        assert_eq!(found, Vec::<Vec<String>>::new());
    }

    #[test]
    fn a_path_inside_a_substitution_is_found() {
        let found = paths(
            "main() { fortis_print(\"{std::text::byte_len(s)}\"); }",
        );
        assert_eq!(
            found,
            [vec!["std".to_string(), "text".to_string()]]
        );
    }
}
