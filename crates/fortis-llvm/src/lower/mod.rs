//! Typed MIR lowering: one module per language domain.
//!
//! The input is the same specialized MIR that the VM executes. A binding slot
//! owns what it holds: moving a value out clears its source, so releasing a
//! slot on overwrite and on exit frees each allocation exactly once.

mod arena;
mod body;
mod cell;
mod collections;
mod convert;
mod data;
mod debug;
mod decimal;
mod deep;
mod fun;
mod glue;
mod ops;
mod owned;
mod prelude;
mod prims;
mod release;
mod scalar;
mod types;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use fortis_diagnostics::{SourceFile, Span};
use fortis_graph::facts::FactResult;
use fortis_graph::{Graph, Instr, Op, SiteTable, Ty};
use fortis_trap::Reason;
use fortis_tree::{BindingId, Program, Resolution};

use crate::layout::ConstLit;
use crate::writer::{LlvmTy, LlvmWriter, Value, byte_literal};
use crate::{Error, Target, abi, sites};
use fun::{Fun, I1, I64, no};
use glue::Glue;
use types::Types;

/// One specialized body with everything its instructions refer to by position.
pub struct Routine<'a> {
    pub graph: &'a Graph,
    pub facts: &'a FactResult,
    pub captures: &'a [BindingId],
    /// Specialized callee or record name per `(block, instruction)`.
    pub targets: &'a HashMap<(u32, usize), String>,
}

/// A checked program after specialization.
pub struct Unit<'a> {
    pub program: &'a Program,
    pub sites: &'a SiteTable,
    pub resolution: &'a Resolution,
    pub files: &'a [SourceFile],
    pub constants: &'a BTreeMap<String, ConstLit>,
    /// Spans of `{~}` pieces, which print the reason instead of `empty`.
    pub why_spans: &'a HashSet<Span>,
    pub routines: BTreeMap<String, Routine<'a>>,
    /// Default bodies by `Type.field` and `Enum.Variant.field`.
    pub defaults: HashMap<String, String>,
}

/// Verifies every reachable body and emits a standalone LLVM module.
pub fn lower(unit: &Unit<'_>, target: Target) -> Result<String, Error> {
    let main = unit.routines.get("main").ok_or_else(|| Error::new("no main graph"))?.graph;
    if !main.params.is_empty() || !matches!(main.result, None | Some(Ty::Unit)) {
        return Err(Error::new("main must take no parameters and return no value"));
    }
    let routines = || {
        unit.routines.iter().map(|(name, routine)| {
            (name.as_str(), routine.graph, Some(routine.targets))
        })
    };
    let has_log = fortis_graph::reaches_primitive(
        routines(),
        &["main"],
        "fortis_log",
    );
    let has_debug = fortis_graph::reaches_primitive(
        routines(),
        &["main"],
        "fortis_debug",
    );
    let mut cx = Cx {
        unit, types: Types::new(unit.program), target, texts: BTreeMap::new(),
        known: Vec::new(), requested: BTreeSet::new(), pending: Vec::new(), out: String::new(),
        queue: vec![(Part::Body, "main".into())], causes: false, has_debug,
        has_log, text_show: 0,
        faults: BTreeMap::new(),
        captured_as: captured_types(unit),
        closures: closure_types(unit),
        rings: release::Rings::default(),
        deep: deep::Deep::default(),
        sites: unit.sites.clone(),
        numbers: unit.routines.keys().enumerate().map(|(i, name)| (name.as_str(), i)).collect(),
        debug: debug::DebugInfo::new(unit, unit.program, target),
    };
    let mut done = BTreeSet::new();
    while let Some(next) = cx.queue.pop() {
        if !done.insert(next.clone()) {
            continue;
        }
        let (part, name) = next;
        match part {
            Part::Body => body::emit(&mut cx, &name),
            Part::Value => cx.closure_helpers(&name),
            Part::Letter => cx.letter_code(&name),
            Part::Deal => cx.deal_code(&name),
        }.map_err(|e| e.within(&name))?;
    }
    cx.generate()?;
    cx.finish()
}

fn captured_types<'a>(unit: &'a Unit<'a>) -> BTreeMap<&'a str, Vec<Ty>> {
    let mut out = BTreeMap::new();
    for graph in unit.routines.values().map(|r| r.graph) {
        for instr in graph.blocks.iter().flat_map(|b| &b.instrs) {
            if let Instr::Set { op: Op::FnValue { name, captured }, .. } = instr
                && let Some(types) = captured.iter()
                    .map(|r| graph.reg_types.get(r.0 as usize).cloned().flatten()).collect()
            {
                out.insert(name.as_str(), types);
            }
        }
    }
    out
}

/// Function types of the closures that capture something.
fn closure_types<'a>(unit: &'a Unit<'a>) -> BTreeMap<&'a str, Ty> {
    let mut out = BTreeMap::new();
    for graph in unit.routines.values().map(|r| r.graph) {
        for instr in graph.blocks.iter().flat_map(|b| &b.instrs) {
            if let Instr::Set { dest, op: Op::FnValue { name, captured }, .. } = instr
                && !captured.is_empty()
                && let Some(Some(ty)) = graph.reg_types.get(dest.0 as usize)
            {
                out.insert(name.as_str(), ty.clone());
            }
        }
    }
    out
}

/// What the module needs of a language function.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Body,
    /// Companions of a function used as a value.
    Value,
    /// The code a letter carries to its handler.
    Letter,
    /// The deal around an `atomic` handler.
    Deal,
}

/// One displayed part of a `Text` literal.
pub(super) enum TextPiece {
    Text(String),
    Value { ty: Ty, why: bool },
}

/// Module state shared by all bodies.
struct Cx<'a> {
    unit: &'a Unit<'a>,
    types: Types<'a>,
    target: Target,
    texts: BTreeMap<String, usize>,
    known: Vec<Ty>,
    requested: BTreeSet<(Glue, usize)>,
    pending: Vec<(Glue, usize)>,
    out: String,
    queue: Vec<(Part, String)>,
    numbers: BTreeMap<&'a str, usize>,
    /// Types of captured values by closure, taken where the closure is created.
    captured_as: BTreeMap<&'a str, Vec<Ty>>,
    closures: BTreeMap<&'a str, Ty>,
    rings: release::Rings,
    deep: deep::Deep,
    /// Places of the checker and those that only the machine code needs.
    sites: SiteTable,
    causes: bool,
    has_debug: bool,
    has_log: bool,
    text_show: usize,
    /// Cause codes of named fault types, starting at `NAMED_FAULT`.
    faults: BTreeMap<String, u16>,
    debug: debug::DebugInfo,
}

impl<'a> Cx<'a> {
    /// Code carried by a named fault of type `ty`; assigned once per type.
    pub(super) fn fault_code(&mut self, ty: &Ty) -> Result<u16, Error> {
        let key = ty.key();
        if let Some(&code) = self.faults.get(&key) {
            return Ok(code);
        }
        let next = u32::try_from(self.faults.len()).ok()
            .and_then(|i| u32::from(fortis_trap::NAMED_FAULT).checked_add(i))
            .and_then(|code| u16::try_from(code).ok())
            .ok_or_else(|| Error::new("the program has too many fault types"))?;
        self.faults.insert(key, next);
        Ok(next)
    }

    /// Handle of a string literal. The set tag bit tells `fortis_free` to skip it.
    fn text(&mut self, text: &str) -> Value {
        let next = self.texts.len();
        let id = *self.texts.entry(text.to_owned()).or_insert(next);
        Value::new(LlvmTy::Ptr, format!("getelementptr (i8, ptr @str{id}, i64 1)"))
    }

    /// Emits one show function and table for a `Text` literal and returns
    /// the table symbol.
    pub(super) fn text_literal(
        &mut self,
        pieces: Vec<TextPiece>,
        span: Span,
    ) -> Result<String, Error> {
        let id = self.text_show;
        self.text_show += 1;
        let mut f = Fun::new(0);
        let record = Value::new(LlvmTy::Ptr, "%record");
        let sink = Value::new(LlvmTy::Ptr, "%sink");
        let mut slot = 0usize;
        for piece in &pieces {
            match piece {
                TextPiece::Text(t) => {
                    self.put(&mut f, &sink, t);
                }
                TextPiece::Value { ty, why } => {
                    let at = f.at(&record, 8 * (slot as u64 + 1));
                    let slot_at = f.load(LlvmTy::Ptr, &at);
                    slot += 1;
                    if *why && matches!(ty, Ty::Optional(..)) {
                        let present = f.load(I1, &slot_at);
                        let absent = f.not(&present);
                        self.causes = true;
                        f.when(&absent, |f| {
                            let cause_at = f.at(&slot_at, 1);
                            let cause = f.load(I64, &cause_at);
                            f.call(
                                LlvmTy::Void,
                                "@ft.put_cause",
                                &[sink.clone(), cause],
                            );
                        });
                        f.when(&present, |f| {
                            self.show_at(f, ty, &sink, &slot_at, &no())
                        })?;
                    } else {
                        self.show_at(&mut f, ty, &sink, &slot_at, &no())?;
                    }
                }
            }
        }
        f.w.ret(None);
        self.out.push_str(&f.finish(&format!(
            "void @ft.s{id}(ptr %record, ptr %sink)"
        )));
        let place = if self.has_debug {
            let file = self.unit.files.iter().find(|f| f.id == span.file);
            let place = format!(
                "{}:{}",
                file.map_or("", |f| f.name.as_str()),
                file.map_or(0, |f| f.line_col(span.start).0)
            );
            self.text(&place).to_string()
        } else {
            "ptr null".to_string()
        };
        let table = format!("@ft.t{id}");
        self.out.push_str(&format!(
            "{table} = private constant {{ ptr, ptr }} {{ ptr @ft.s{id}, {place} }}, align 8\n\n"
        ));
        Ok(table)
    }

    /// Address of a static cell holding the literal's handle, for a view of the literal.
    fn text_at(&mut self, text: &str) -> Value {
        self.text(text);
        let id = self.texts[text];
        Value::new(LlvmTy::Ptr, format!("@str{id}.at"))
    }

    fn routine(&self, name: &str) -> Result<&'a Routine<'a>, Error> {
        self.unit.routines.get(name).ok_or_else(|| Error::new(format!("no MIR body for {name}")))
    }

    fn symbol(&self, name: &str) -> String {
        if name == "main" { "@fortis_main".into() } else { format!("@ft.f{}", self.numbers[name]) }
    }

    fn site(&self, span: Span, reason: Reason) -> Result<u32, Error> {
        self.unit.sites.index_of(span, reason)
            .ok_or_else(|| Error::new(format!("missing {} site at {span:?}", reason.id())))
    }

    fn finish(mut self) -> Result<String, Error> {
        let causes = if self.causes { self.cause_tables()? } else { String::new() };
        let mut writer = LlvmWriter::module(self.target);
        abi::declare(&mut writer);
        sites::emit(&mut writer, &self.sites, self.unit.files)?;
        for (text, i) in &self.texts {
            let n = u32::try_from(text.len()).map_err(|_| Error::new("text literal exceeds LLVM array size"))?;
            writer.line(format_args!(
                "@str{i} = private unnamed_addr constant <{{ i64, [{n} x i8] }}> <{{ i64 {n}, [{n} x i8] {} }}>, align 8",
                byte_literal(text.as_bytes())
            ));
            writer.line(format_args!(
                "@str{i}.at = private unnamed_addr constant ptr getelementptr (i8, ptr @str{i}, i64 1), align 8"
            ));
        }
        writer.line(format_args!("{causes}\n{}", self.out));
        abi::entry(&mut writer, self.debug.entry_dbg(), self.has_log);
        let mut text = prelude::complete(writer.finish());
        if !text.ends_with('\n') {
            text.push('\n');
        }
        text.push_str(&self.debug.render());
        Ok(text)
    }

    /// Resolves a source span to a debug location scoped to `routine`.
    pub(super) fn dbg_location(&mut self, span: Span, routine: &str) -> Option<u32> {
        let scope = self.debug.scope(routine)?;
        let file = self.unit.files.iter().find(|f| f.id == span.file)?;
        let (line, column) = file.line_col(span.start);
        Some(self.debug.location(scope, line, column))
    }

    /// `!dbg` reference attached to a function definition.
    pub(super) fn dbg_scope(&self, routine: &str) -> Option<u32> {
        self.debug.scope(routine)
    }

    /// Printed forms of every reason, indexed the way packed causes are.
    fn cause_tables(&mut self) -> Result<String, Error> {
        let mut lines = Vec::new();
        let mut received = Vec::new();
        for site in self.sites.entries().to_vec() {
            let (id, start, _) = site.at;
            let file = self.unit.files.iter().find(|f| f.id == id);
            let name = file.map_or("", |f| f.name.as_str());
            let line = file.map_or(0, |f| f.line_col(start).0);
            let subject = sites::operation(&site, self.unit.files);
            let shown = match site.reason {
                Some(reason) if name.is_empty() => {
                    format!("{} at an unknown place", reason.label())
                }
                Some(reason) => {
                    fortis_trap::cause_line(reason, &subject, name, line)
                }
                None if name.is_empty() => {
                    "a fault at an unknown place".to_string()
                }
                None => fortis_trap::fault_line(&subject, name, line),
            };
            lines.push(self.text(&shown));
            received.push(self.text(&fortis_trap::received_line(name, line)));
        }
        let top = Reason::ALL.iter().map(|r| r.code()).max().unwrap_or(0);
        let names = (0..=top).map(|code| match Reason::from_code(code) {
            Some(reason) => self.text(&format!("{} at an unknown place", reason.label())),
            None => self.text(&format!("R{code} unknown reason")),
        }).collect::<Vec<_>>();
        let table = |name: &str, rows: Vec<Value>| {
            let rows = rows.iter().map(ToString::to_string).collect::<Vec<_>>();
            format!("@ft.{name} = private constant [{} x ptr] [{}], align 8\n", rows.len(), rows.join(", "))
        };
        Ok(format!(
            "@ft.cause_count = private constant i64 {}, align 8\n{}{}{}",
            lines.len(), table("cause_lines", lines), table("received_lines", received), table("cause_names", names)
        ))
    }
}
