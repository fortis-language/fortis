//! Which bindings own memory and how long temporaries live.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use fortis_graph::{BlockId, End, Graph, Instr, Op, Part, Piece, Reg, Ty};
use fortis_tree::{BindingId, UnOp};

use super::types::{Types, plain};
use super::{Cx, Routine};
use crate::Error;

/// Name the lowering gives to the method receiver, which stays with the caller.
const RECEIVER: &str = "state";

/// Ownership facts for one body.
pub(super) struct Owned {
    /// Bindings that release their value.
    pub bindings: BTreeSet<BindingId>,
    /// Receivers this body changes; the caller keeps its value, so they start
    /// as copies.
    pub kept: BTreeSet<BindingId>,
    /// Stores that carry only the absence of the value they name.
    pub absences: BTreeSet<(BlockId, usize)>,
}

/// Position after which a temporary is dead, or `None` when it leaves its block.
pub(super) type LastUse = BTreeMap<Reg, Option<usize>>;

fn rename(op: &mut Op, alias: &BTreeMap<Reg, Reg>) {
    let one = |r: &mut Reg| {
        while let Some(&to) = alias.get(r) {
            *r = to;
        }
    };
    match op {
        Op::Const(_) | Op::Load { .. } | Op::BeforeRun { .. } | Op::EmptyMaybe { .. } => {}
        Op::Unary { value, .. } | Op::Present(value) | Op::Inside(value)
        | Op::Assert(value) | Op::Require(value)
        | Op::WrapMaybe { value } | Op::Is { value, .. } | Op::Widen { value }
        | Op::IsFault { value, .. } | Op::FaultPart { value, .. } => one(value),
        Op::Fault { value, cause, .. } => {
            one(value);
            if let Some(cause) = cause {
                one(cause);
            }
        }
        Op::Binary { left, right, .. } => {
            one(left);
            one(right);
        }
        Op::Call { args, .. } | Op::Create { args, .. } => args.iter_mut().for_each(one),
        Op::FnValue { captured, .. } => captured.iter_mut().for_each(one),
        Op::CallValue { callee: base, args } | Op::MethodCall { base, args, .. }
        | Op::Message { base, args, .. } => {
            one(base);
            args.iter_mut().for_each(one);
        }
        Op::Index { base, at } => {
            one(base);
            one(at);
        }
        Op::List(items) => items.iter_mut().for_each(one),
        Op::Field { base, .. } => one(base),
        Op::Record { fields, .. } | Op::Variant { fields, .. } => fields.iter_mut().for_each(|(_, r)| one(r)),
        Op::Drain { cell, .. } => one(cell),
        Op::Within { at, list } => {
            one(at);
            one(list);
        }
        Op::Range { start, end } => {
            one(start);
            end.iter_mut().for_each(one);
        }
        Op::More { source, at } | Op::Next { source, at, .. } => {
            one(source);
            one(at);
        }
        Op::SortNext { list, at, before } => {
            one(list);
            one(at);
            one(before);
        }
        Op::Replace { base: root, path, value } | Op::WriteThrough { ptr: root, path, value } => {
            one(root);
            for part in path {
                if let Part::Index(at) = part {
                    one(at);
                }
            }
            one(value);
        }
        Op::Arena { cap, site } => {
            one(cap);
            one(site);
        }
        Op::Join(pieces) => for piece in pieces {
            if let Piece::Value(r) = piece {
                one(r);
            }
        },
    }
}

/// The graph as ownership analysis expects it: wrapping into `~T` and handing an
/// absence outward name the same value. Instruction positions do not change.
fn without_wrapping(graph: &Graph) -> Graph {
    let mut graph = graph.clone();
    let mut alias = BTreeMap::new();
    for instr in graph.blocks.iter_mut().flat_map(|b| &mut b.instrs) {
        let Instr::Set { dest, op, .. } = instr else { continue };
        let inert = match op {
            Op::WrapMaybe { value }
            | Op::Widen { value }
            | Op::Fault { value, .. } => {
                alias.insert(*dest, *value);
                "unit"
            }
            Op::MethodCall { base, name, .. } if name == "leave~" => {
                alias.insert(*dest, *base);
                "unit"
            }
            Op::EmptyMaybe { .. } => "empty",
            _ => continue,
        };
        *op = Op::Const(inert.into());
    }
    let one = |r: &mut Reg| {
        while let Some(&to) = alias.get(r) {
            *r = to;
        }
    };
    for block in &mut graph.blocks {
        for instr in &mut block.instrs {
            match instr {
                Instr::Set { op, .. } => rename(op, &alias),
                Instr::Store { value, .. } => one(value),
                Instr::Drop { .. } => {}
            }
        }
        if let End::Return(Some(value)) = &mut block.end {
            one(value);
        }
    }
    graph.stepped.iter_mut().for_each(|s| one(&mut s.value));
    graph
}

impl Owned {
    pub fn new(cx: &mut Cx<'_>, routine: &Routine<'_>) -> Result<Self, Error> {
        let graph = without_wrapping(routine.graph);
        let mut spans = HashSet::new();
        for instr in graph.blocks.iter().flat_map(|b| &b.instrs) {
            if let Instr::Set { dest, span, .. } = instr
                && let Some(ty) = graph.reg_types.get(dest.0 as usize).and_then(Option::as_ref)
                && !matches!(ty, Ty::Ref(_) | Ty::MutRef(_))
                && cx.types.owns(ty)?
            {
                spans.insert(*span);
            }
        }
        let held = |span| spans.contains(&span);
        let mut params = Vec::new();
        for (id, _, ty) in &graph.params {
            if cx.types.owns(ty)? {
                params.push(*id);
            }
        }
        let looking = fortis_graph::looking_names(&graph, &held, &params, cx.unit.resolution);
        let stored = graph.blocks.iter().flat_map(|b| &b.instrs).filter_map(|i| match i {
            Instr::Store { binding, .. } => Some(*binding),
            _ => None,
        }).collect::<BTreeSet<_>>();
        let mut bindings = BTreeSet::new();
        for (id, ty) in &graph.binding_types {
            let borrowed = looking.contains(id) || routine.captures.contains(id) && !stored.contains(id);
            if !borrowed && cx.types.owns(ty)? {
                bindings.insert(*id);
            }
        }
        let mut kept = BTreeSet::new();
        for (id, name, ty) in &graph.params {
            if !params.contains(id) {
                continue;
            }
            if name != RECEIVER {
                bindings.insert(*id);
            } else if stored.contains(id) && !cx.types.handle(ty) {
                bindings.insert(*id);
                kept.insert(*id);
            } else {
                bindings.remove(id);
            }
        }
        let mut absences = fortis_graph::placeholders(&graph);
        for (b, block) in graph.blocks.iter().enumerate() {
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Instr::Store { binding, value, .. } = instr && carries_absence(&graph, *binding, *value) {
                    absences.insert((BlockId(b as u32), i));
                }
            }
        }
        Ok(Self { bindings, kept, absences })
    }
}

/// A step over a borrowed part fills its answer before branching; only the
/// absence reaches the answer.
fn carries_absence(graph: &Graph, binding: BindingId, value: Reg) -> bool {
    use fortis_graph::Layer;
    let part = graph.blocks.iter().flat_map(|b| &b.instrs).any(|i| matches!(i,
        Instr::Set { dest, op: Op::Field { .. } | Op::Index { .. }, .. } if *dest == value));
    let step = |layer| graph.stepped.iter()
        .any(|s| s.binding == binding && s.layer == layer && (layer == Layer::Produced || s.value == value));
    part && step(Layer::Carried) && step(Layer::Produced)
}

/// Whether the operation creates a value nobody else holds.
pub(super) fn is_fresh(graph: &Graph, op: &Op) -> bool {
    match op {
        Op::Call { callee, .. } => callee != "print",
        Op::CallValue { .. } | Op::FnValue { .. } | Op::Join(_) | Op::Record { .. } | Op::Variant { .. }
        | Op::List(_) | Op::Binary { .. } | Op::Message { .. } => true,
        Op::MethodCall { base, name, .. } => {
            let own = graph.reg_types.get(base.0 as usize).and_then(Option::as_ref)
                .is_some_and(|t| matches!(plain(t), Ty::Data(..)));
            match name.as_str() {
                "ref" | "mut_ref" | "leave~" => false,
                "get" | "first" | "last" | "at" | "or" | "or_stop" => own,
                _ => true,
            }
        }
        _ => false,
    }
}

fn points(ty: &Ty, types: &mut Types<'_>) -> Result<bool, Error> {
    let mut seen = Vec::new();
    points_in(ty, types, &mut seen)
}

fn points_in(ty: &Ty, types: &mut Types<'_>, seen: &mut Vec<String>) -> Result<bool, Error> {
    match ty {
        Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_)
        | Ty::Span(_) | Ty::MutSpan(_) | Ty::Fn(_) => Ok(true),
        Ty::Optional(inner, faults) => {
            if points_in(inner, types, seen)? {
                return Ok(true);
            }
            for atom in faults.types() {
                if points_in(atom, types, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Ty::List(inner) => points_in(inner, types, seen),
        Ty::Data(name, _) => {
            if seen.contains(name) {
                return Ok(false);
            }
            seen.push(name.clone());
            let fields: Vec<Ty> = types.fields(ty)?.into_iter().map(|f| f.ty).collect();
            let mut found = false;
            for field in fields {
                if points_in(&field, types, seen)? {
                    found = true;
                    break;
                }
            }
            seen.pop();
            Ok(found)
        }
        Ty::Enum(name) => {
            if seen.contains(name) {
                return Ok(false);
            }
            seen.push(name.clone());
            let fields: Vec<Ty> = types.cases(ty)?.into_iter()
                .flat_map(|case| case.fields.into_iter().map(|f| f.ty))
                .collect();
            let mut found = false;
            for field in fields {
                if points_in(&field, types, seen)? {
                    found = true;
                    break;
                }
            }
            seen.pop();
            Ok(found)
        }
        _ => Ok(false),
    }
}

/// Whether the result may look into memory owned by an operand.
fn derives(graph: &Graph, op: &Op, ty: Option<&Ty>, types: &mut Types<'_>) -> Result<bool, Error> {
    let flat = ty.is_some_and(|t| matches!(plain(t), Ty::Bool | Ty::Int(_) | Ty::Float(_) | Ty::Decimal | Ty::Char
        | Ty::Resource | Ty::Unit | Ty::Cause) && !matches!(t, Ty::Ref(_) | Ty::MutRef(_)));
    if flat {
        return Ok(false);
    }
    if !is_fresh(graph, op) || matches!(op, Op::Join(_))
        || matches!(op, Op::Unary { op: UnOp::Addr | UnOp::AddrMut | UnOp::Deref, .. })
    {
        return Ok(true);
    }
    match ty {
        Some(t) => points(t, types),
        None => Ok(false),
    }
}

/// Finds the last instruction that can read each temporary in `temps`.
pub(super) fn last_uses(
    graph: &Graph,
    owned: &BTreeSet<BindingId>,
    temps: &BTreeSet<Reg>,
    types: &mut Types<'_>,
) -> Result<LastUse, Error> {
    let ty = |r: Reg| graph.reg_types.get(r.0 as usize).and_then(Option::as_ref);
    let mut out = LastUse::new();
    for (b, block) in graph.blocks.iter().enumerate() {
        for (i, instr) in block.instrs.iter().enumerate() {
            let Instr::Set { dest, .. } = instr else { continue };
            if !temps.contains(dest) {
                continue;
            }
            let mut seen = BTreeSet::from([*dest]);
            let mut last = i;
            let mut leaves = false;
            for (j, next) in block.instrs.iter().enumerate().skip(i + 1) {
                match next {
                    Instr::Set { dest, op, .. } if op.operands().iter().any(|r| seen.contains(r)) => {
                        last = j;
                        if derives(graph, op, ty(*dest).cloned().as_ref(), types)? {
                            seen.insert(*dest);
                        }
                    }
                    Instr::Store { binding, value, .. } if seen.contains(value) => {
                        last = j;
                        let flat = match graph.binding_types.get(binding) {
                            Some(t) => !derives(graph, &Op::Inside(*value), Some(t), types)?,
                            None => false,
                        };
                        leaves |= !owned.contains(binding) && !flat;
                    }
                    _ => {}
                }
            }
            leaves |= matches!(block.end, End::Return(Some(r)) if seen.contains(&r));
            leaves |= graph.blocks.iter().enumerate().filter(|(n, _)| *n != b).any(|(_, other)| {
                matches!(other.end, End::Return(Some(r)) if seen.contains(&r))
                    || other.instrs.iter().any(|x| match x {
                        Instr::Set { op, .. } => op.operands().iter().any(|r| seen.contains(r)),
                        Instr::Store { value, .. } => seen.contains(value),
                        Instr::Drop { .. } => false,
                    })
            });
            out.insert(*dest, (!leaves).then_some(last));
        }
    }
    Ok(out)
}
