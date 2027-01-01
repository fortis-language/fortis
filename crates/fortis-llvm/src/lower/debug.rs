//! Debug metadata for native call traces.
//!
//! Every Fortis body gets a `DISubprogram` with its readable name, and calls
//! carry `DILocation`s so LLVM can preserve inlined frames in the `.pdb` or
//! DWARF line tables. Nothing here changes the emitted machine instructions.

use std::collections::HashMap;

use fortis_diagnostics::{FileId, SourceFile};
use fortis_graph::Instr;
use fortis_tree::Program;

use super::Unit;
use crate::Target;

fn quote(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for byte in text.bytes() {
        match byte {
            b'"' => out.push_str("\\22"),
            b'\\' => out.push_str("\\5C"),
            0x20..=0x7E => out.push(byte as char),
            _ => out.push_str(&format!("\\{byte:02X}")),
        }
    }
    out.push('"');
    out
}

fn push(nodes: &mut Vec<String>, node: String) -> u32 {
    let id = nodes.len() as u32;
    nodes.push(node);
    id
}

pub(super) struct DebugInfo {
    nodes: Vec<String>,
    routine_scopes: HashMap<String, u32>,
    locations: HashMap<(u32, u32, u32), u32>,
    module_flags: Vec<u32>,
    ident: u32,
    entry_scope: u32,
    entry_location: u32,
}

impl DebugInfo {
    pub(super) fn new(unit: &Unit<'_>, program: &Program, target: Target) -> Self {
        let mut nodes: Vec<String> = Vec::new();
        let cu = push(&mut nodes, String::new());
        let mut first_file = None;
        let mut files = HashMap::new();
        for file in unit.files {
            let id = push(
                &mut nodes,
                format!("!DIFile(filename: {}, directory: \"\")", quote(&file.name)),
            );
            files.insert(file.id, id);
            if first_file.is_none() {
                first_file = Some(id);
            }
        }
        let fallback = first_file.unwrap_or_else(|| {
            push(&mut nodes, "!DIFile(filename: \"\", directory: \"\")".into())
        });
        let format = match target {
            Target::WindowsMsvc => {
                push(&mut nodes, "!{i32 2, !\"CodeView\", i32 1}".into())
            }
            Target::LinuxElf => {
                push(&mut nodes, "!{i32 7, !\"Dwarf Version\", i32 4}".into())
            }
        };
        let version = push(&mut nodes, "!{i32 2, !\"Debug Info Version\", i32 3}".into());
        let wchar = push(&mut nodes, "!{i32 1, !\"wchar_size\", i32 4}".into());
        let ident = push(&mut nodes, "!{!\"fortis\"}".into());
        let type_list = push(&mut nodes, "!{}".into());
        let subroutine = push(
            &mut nodes,
            format!("!DISubroutineType(types: !{type_list})"),
        );
        nodes[cu as usize] = format!(
            "distinct !DICompileUnit(language: DW_LANG_C11, file: !{fallback}, \
             producer: \"fortis\", isOptimized: false, runtimeVersion: 0, \
             emissionKind: FullDebug, nameTableKind: None)"
        );
        let mut routine_scopes = HashMap::new();
        for (name, routine) in &unit.routines {
            let (file, line) = signature_place(routine.graph, unit.files, program, name, fallback, &files);
            let scope = push(&mut nodes, format!(
                "distinct !DISubprogram(name: {}, linkageName: {}, scope: !{file}, \
                 file: !{file}, line: {line}, type: !{subroutine}, scopeLine: {line}, \
                 spFlags: DISPFlagDefinition, unit: !{cu})",
                quote(name),
                quote(name),
            ));
            routine_scopes.insert(name.clone(), scope);
        }
        // The C entry wrapper's own file has no `.ft` suffix so the runtime
        // filters its frame, while its scope keeps inlining locations inside
        // `@fortis_main` alive at `-O3`.
        let entry_file = push(
            &mut nodes,
            "!DIFile(filename: \"<fortis-entry>\", directory: \"\")".into(),
        );
        let entry_scope = push(&mut nodes, format!(
            "distinct !DISubprogram(name: \"main\", linkageName: \"fortis_program\", scope: !{entry_file}, \
             file: !{entry_file}, line: 1, type: !{subroutine}, scopeLine: 1, \
             spFlags: DISPFlagDefinition, unit: !{cu})"
        ));
        let entry_location = push(&mut nodes, format!(
            "!DILocation(line: 1, column: 1, scope: !{entry_scope})"
        ));
        Self {
            nodes,
            routine_scopes,
            locations: HashMap::new(),
            module_flags: vec![format, version, wchar],
            ident,
            entry_scope,
            entry_location,
        }
    }

    pub(super) fn entry_dbg(&self) -> (u32, u32) {
        (self.entry_scope, self.entry_location)
    }

    pub(super) fn scope(&self, name: &str) -> Option<u32> {
        self.routine_scopes.get(name).copied()
    }

    pub(super) fn location(&mut self, scope: u32, line: u32, column: u32) -> u32 {
        let key = (scope, line, column);
        if let Some(&id) = self.locations.get(&key) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(format!(
            "!DILocation(line: {line}, column: {column}, scope: !{scope})"
        ));
        self.locations.insert(key, id);
        id
    }

    pub(super) fn render(&self) -> String {
        let mut out = String::new();
        out.push_str("!llvm.dbg.cu = !{!0}\n");
        let flags = self
            .module_flags
            .iter()
            .map(|id| format!("!{id}"))
            .collect::<Vec<_>>()
            .join(", ");
        out.push_str(&format!("!llvm.module.flags = !{{{flags}}}\n"));
        out.push_str(&format!("!llvm.ident = !{{!{}}}\n", self.ident));
        for (index, node) in self.nodes.iter().enumerate() {
            if !node.is_empty() {
                out.push_str(&format!("!{index} = {node}\n"));
            }
        }
        out
    }
}

fn signature_place(
    graph: &fortis_graph::Graph,
    files: &[SourceFile],
    program: &Program,
    name: &str,
    fallback: u32,
    file_meta: &HashMap<FileId, u32>,
) -> (u32, u32) {
    let declared = declaration_span(program, name);
    let span = declared.or_else(|| graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
        Instr::Set { span, .. } | Instr::Store { span, .. } | Instr::Drop { span, .. } => Some(*span),
    }));
    if let Some(span) = span
        && let Some(file) = files.iter().find(|f| f.id == span.file)
        && let Some(&meta) = file_meta.get(&file.id)
    {
        return (meta, file.line_col(span.start).0.max(1));
    }
    (fallback, 1)
}

fn declaration_span(program: &Program, name: &str) -> Option<fortis_diagnostics::Span> {
    if let Some(f) = program.functions.iter().find(|f| f.name == name) {
        return Some(f.name_span);
    }
    for d in &program.types {
        if d.name == name
            && let Some(m) = &d.make
        {
            return Some(m.span);
        }
        if let Some((owner, method)) = name.rsplit_once('.')
            && owner == d.name
            && let Some(m) = d.methods.iter().find(|m| m.name == method)
        {
            return Some(m.name_span);
        }
    }
    None
}
