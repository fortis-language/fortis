//! Bindings that own heap values: only these are freed.
//!
//! The graph tracks slots and the checker tracks value kinds; this module
//! combines both answers.
use std::collections::{BTreeSet, HashSet};

use fortis_diagnostics::Span;
use crate::{BlockId, End, Graph, Instr, Op, Reg, Ty};
use fortis_tree::{BindingId, BindingKind, Resolution, UnOp};

/// Graph bindings backed by an owning heap value.
///
/// Only these require freeing (scalars do not). Kinds come from the written
/// expression rather than the assignment span. View bindings (`looking_names`)
/// never own memory even when referring to an owning value.
pub fn owning_names(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    params: &[BindingId],
    looking: &BTreeSet<BindingId>,
) -> Vec<BindingId> {
    let mut out = holding_names(graph, held, params);
    out.retain(|b| !looking.contains(b));
    out
}

/// Bindings assigned a heap-backed value, whether owning or viewing.
fn holding_names(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    params: &[BindingId],
) -> Vec<BindingId> {
    let mut out = Vec::new();
    for p in params {
        if !out.contains(p) {
            out.push(*p);
        }
    }
    for block in &graph.blocks {
        for i in &block.instrs {
            let Instr::Store {
                binding,
                value,
                name,
                ..
            } = i
            else {
                continue;
            };
            if graph.is_minted(*binding)
                && matches!(name.as_str(), "place" | "armed" | "index" | "len")
            {
                continue;
            }
            if matches!(op_of(graph, *value), Some(Op::Replace { .. })) {
                continue;
            }
            let Some(at) = made_at(block, *value) else {
                continue;
            };
            if held(at) && !out.contains(binding) {
                out.push(*binding);
            }
        }
    }
    out
}

/// Bindings that view another value without owning it.
///
/// Two cases arise from step lowering: `.when` parameters (which inspect the
/// value stored in the answer binding) and branch/argument/iteration/`.find`
/// bindings that only read an owning binding or its part without moving it.
/// The owner frees the memory; views keep the owner alive via `views_of`.
pub fn looking_names(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    params: &[BindingId],
    resolution: &Resolution,
) -> BTreeSet<BindingId> {
    let empty = crate::placeholders(graph);
    let returned = returned_regs(graph);
    let when = when_params(graph, resolution, &empty);
    let mut out: BTreeSet<BindingId> = when.iter().copied()
        .filter(|b| {
            !reads_give(graph, *b, held, &when, true, &empty, &returned)
        })
        .collect();
    let holding = holding_names(graph, held, params);
    let forks: BTreeSet<BindingId> = graph
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            Instr::Store { binding, name, value, .. }
                if name == crate::SEARCH_VIEW
                    || (graph.is_minted(*binding)
                        && (name == "branch"
                            || name == "walk"
                            || name == crate::PARKED))
                    || found_param(
                        graph, *binding, *value, resolution,
                    ) =>
            {
                Some(*binding)
            }
            _ => None,
        })
        .collect();
    let mut kept = forks.clone();
    let mut borrowed_base: BTreeSet<BindingId> = holding
        .iter()
        .filter(|b| !forks.contains(b))
        .copied()
        .collect();
    for i in graph.blocks.iter().flat_map(|b| b.instrs.iter()) {
        if let Instr::Set {
            op: Op::Load { binding, .. },
            ..
        } = i
            && !forks.contains(binding)
        {
            borrowed_base.insert(*binding);
        }
    }
    loop {
        let sources: BTreeSet<BindingId> = borrowed_base
            .iter()
            .chain(kept.iter())
            .copied()
            .collect();
        let mut seen = out.clone();
        seen.extend(kept.iter().copied());
        let gone = kept.iter().copied().find(|f| {
            !borrowed_only(graph, *f, &sources, &empty)
                || reads_give(
                    graph, *f, held, &seen, false, &empty, &returned,
                )
        });
        match gone {
            Some(f) => {
                kept.remove(&f);
            }
            None => break,
        }
    }
    out.extend(kept);
    out
}

/// Reference bindings (`Ref`/`MutRef`) taken from a record or enum field:
/// they own no memory themselves but keep their owner alive.
pub fn ref_bindings(
    graph: &Graph,
    is_ref: &dyn Fn(Span) -> bool,
) -> BTreeSet<BindingId> {
    let mut out = BTreeSet::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            let Instr::Store { binding, value, .. } = instr else {
                continue;
            };
            if !matches!(op_of(graph, *value), Some(Op::Field { .. })) {
                continue;
            }
            let Some(at) = made_at(block, *value) else {
                continue;
            };
            if is_ref(at) {
                out.insert(*binding);
            }
        }
    }
    out
}

/// Inline block parameters that borrow the payload of a checked optional
/// receiver rather than owning a copy of it.
fn when_params(
    graph: &Graph,
    resolution: &Resolution,
    empty: &BTreeSet<(BlockId, usize)>,
) -> BTreeSet<BindingId> {
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let End::Branch { cond, .. } = &block.end else {
            continue;
        };
        let Some(asked) = has_value_of(block, *cond) else {
            continue;
        };
        let kept = block.instrs.iter().enumerate().any(|(at, i)| {
            matches!(i, Instr::Store { value, .. } if *value == asked)
                && !empty.contains(&(BlockId(no as u32), at))
        });
        let minted = block.instrs.iter().any(|i| matches!(
            i,
            Instr::Set { dest, op: Op::Load { binding, .. }, .. }
                if *dest == asked && graph.is_minted(*binding)
        ));
        if !kept && !minted {
            continue;
        }
        for i in &block.instrs {
            let Instr::Store { binding, value, .. } = i else {
                continue;
            };
            let inside = block.instrs.iter().any(|j| {
                matches!(j, Instr::Set {
                    dest,
                    op: Op::Inside(of) | Op::FaultPart { value: of, .. },
                    ..
                } if dest == value && *of == asked)
            });
            let param = resolution
                .binding(*binding)
                .is_some_and(|b| b.kind == BindingKind::BlockParam);
            if inside && param {
                out.insert(*binding);
            }
        }
    }
    out
}

/// `.find` block parameter receiving the matched element. (In `for` loops
/// the element binding is not a block parameter and iteration transfers
/// ownership.)
fn found_param(
    graph: &Graph,
    binding: BindingId,
    value: Reg,
    resolution: &Resolution,
) -> bool {
    let param = resolution
        .binding(binding)
        .is_some_and(|b| b.kind == BindingKind::BlockParam);
    param && matches!(op_of(graph, value), Some(Op::Next { .. }))
}

/// Slot tested by a branch condition (`has_value r`).
fn has_value_of(block: &crate::Block, cond: Reg) -> Option<Reg> {
    block.instrs.iter().find_map(|i| match i {
        Instr::Set {
            dest,
            op: Op::Present(of),
            ..
        } if *dest == cond => Some(*of),
        _ => None,
    })
}

/// Whether every write to a binding comes from an owning binding (read,
/// field, element, or unwrapped `~T`) or from `empty`.
fn borrowed_only(
    graph: &Graph,
    binding: BindingId,
    sources: &BTreeSet<BindingId>,
    empty: &BTreeSet<(BlockId, usize)>,
) -> bool {
    graph.blocks.iter().enumerate().all(|(no, block)| {
        block.instrs.iter().enumerate().all(|(at, i)| match i {
            Instr::Store {
                binding: to, value, ..
            } if *to == binding => {
                empty.contains(&(BlockId(no as u32), at))
                    || taken_from(graph, *value, sources)
                    || matches!(
                        op_of(graph, *value),
                        Some(Op::Const(c)) if c == "empty"
                    )
            }
            _ => true,
        })
    })
}

/// Whether a slot comes from reading one of the given bindings or its part.
fn taken_from(
    graph: &Graph,
    reg: Reg,
    sources: &BTreeSet<BindingId>,
) -> bool {
    match op_of(graph, reg) {
        Some(Op::Load { binding, .. }) => sources.contains(binding),
        Some(
            Op::Inside(base)
            | Op::FaultPart { value: base, .. }
            | Op::Widen { value: base }
            | Op::Field { base, .. }
            | Op::Index { base, .. }
            | Op::Next { source: base, .. },
        ) => taken_from(graph, *base, sources),
        Some(Op::Unary { op: UnOp::Deref, value }) => taken_from(graph, *value, sources),
        _ => false,
    }
}

/// Whether any read of a binding transfers ownership onward.
///
/// Reads that flow directly into `return` also transfer ownership to the
/// caller, ensuring the owner is not kept alive until exit or leaked.
fn reads_give(
    graph: &Graph,
    binding: BindingId,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
    follow_parts: bool,
    empty: &BTreeSet<(BlockId, usize)>,
    returned: &BTreeSet<Reg>,
) -> bool {
    let to = Taker {
        held,
        returned,
        looking,
        empty,
    };
    let mut parts: BTreeSet<Reg> = graph
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            Instr::Set {
                dest,
                op: Op::Load { binding: read, .. },
                ..
            } if *read == binding => Some(*dest),
            _ => None,
        })
        .collect();
    if follow_parts {
        loop {
            let before = parts.len();
            for i in graph.blocks.iter().flat_map(|b| b.instrs.iter()) {
                if let Instr::Set {
                    dest,
                    op: Op::Field { base, .. } | Op::Index { base, .. },
                    span,
                } = i
                    && parts.contains(base)
                    && held(*span)
                {
                    parts.insert(*dest);
                }
            }
            if parts.len() == before {
                break;
            }
        }
    }
    parts.iter().any(|reg| {
        returned.contains(reg) || is_given_reg(graph, *reg, binding, &to)
    })
}

/// Instruction that computed a slot.
fn op_of(graph: &Graph, reg: Reg) -> Option<&Op> {
    graph.blocks.iter().flat_map(|b| b.instrs.iter()).find_map(
        |i| match i {
            Instr::Set { dest, op, .. } if *dest == reg => Some(op),
            _ => None,
        },
    )
}

/// Binding reads that transfer ownership onward.
///
/// Transferred reads are not freed at the read site; writes to viewing
/// bindings never transfer ownership.
pub fn given_reads(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    let returned = returned_regs(graph);
    let empty = crate::placeholders(graph);
    let to = Taker {
        held,
        returned: &returned,
        looking,
        empty: &empty,
    };
    let replaced: BTreeSet<Reg> = graph
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            Instr::Set {
                op: Op::Replace { base, .. },
                ..
            } => Some(*base),
            _ => None,
        })
        .collect();
    let holding = holding_names(graph, held, &[]);

    for (no, block) in graph.blocks.iter().enumerate() {
        let block_id = BlockId(no as u32);
        for (idx, instr) in block.instrs.iter().enumerate() {
            let Instr::Set {
                dest,
                op: Op::Load { binding, .. },
                span,
            } = instr
            else {
                continue;
            };

            if replaced.contains(dest) {
                out.insert((block_id, idx));
                continue;
            }
            // A `requires` argument is reread at an empty span that has no
            // type; its minted slot owns whatever was stored there.
            let minted_owner = graph.is_minted(*binding)
                && holding.contains(binding)
                && !looking.contains(binding);
            if !held(*span) && !minted_owner {
                continue;
            }

            if is_given_reg(graph, *dest, *binding, &to) {
                out.insert((block_id, idx));
            }
        }
    }
    out.extend(given_step_answers(graph, held, looking));
    out
}

/// `.or` with a fallback takes ownership of the step's own answer even when
/// read-only afterward; the branch binding remains a view until that handoff.
fn given_step_answers(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        for (at, instr) in block.instrs.iter().enumerate() {
            let Instr::Set {
                dest,
                op: Op::Load { binding, .. },
                ..
            } = instr
            else {
                continue;
            };
            let mut seen = BTreeSet::new();
            if !step_answer_owned(
                graph, *binding, held, looking, &mut seen,
            ) {
                continue;
            }
            let taken = graph
                .blocks
                .iter()
                .flat_map(|b| &b.instrs)
                .any(|i| match i {
                    Instr::Set {
                        op:
                            Op::MethodCall {
                                base,
                                name,
                                args,
                            },
                        ..
                    } if *base == *dest && name == "or" => args
                        .first()
                        .is_some_and(|r| new_value(graph, *r)),
                    _ => false,
                },
            );
            if taken {
                out.insert((BlockId(no as u32), at));
            }
        }
    }
    out
}

/// Whether a step owns its receiver value, tracing through chained viewing
/// branch bindings to the real origin.
fn step_answer_owned(
    graph: &Graph,
    binding: BindingId,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
    seen: &mut BTreeSet<BindingId>,
) -> bool {
    if !seen.insert(binding) {
        return false;
    }
    graph.stepped.iter().any(|s| {
        s.binding == binding
            && s.layer == crate::Layer::Carried
            && source_owned(graph, s.value, held, looking, seen)
    })
}

/// A step receiver is owned when it is an owning binding or freshly created
/// value; field reads, indexing, and presence queries remain views.
fn source_owned(
    graph: &Graph,
    reg: Reg,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
    seen: &mut BTreeSet<BindingId>,
) -> bool {
    let Some((op, span)) = placed_op(graph, reg) else {
        return false;
    };
    match op {
        Op::Load { binding, .. } => {
            if !held(span) {
                return false;
            }
            if looking.contains(binding) {
                step_answer_owned(graph, *binding, held, looking, seen)
            } else {
                true
            }
        }
        _ => new_value(graph, reg),
    }
}

/// Whether a slot holds a freshly constructed value rather than a borrow.
fn new_value(graph: &Graph, reg: Reg) -> bool {
    match op_of(graph, reg) {
        Some(Op::Call { .. }) => true,
        Some(Op::CallValue { .. } | Op::FnValue { .. }) => true,
        Some(Op::Join(_))
            if graph.reg_types.get(reg.0 as usize)
                .and_then(Option::as_ref) == Some(&Ty::Text) =>
        {
            false
        }
        Some(
            Op::Join(_) | Op::Record { .. } | Op::Variant { .. }
            | Op::List(_) | Op::Fault { .. },
        ) => true,
        Some(Op::Widen { value }) => new_value(graph, *value),
        Some(Op::MethodCall { name, .. }) => !matches!(
            name.as_str(),
            "ref"
                | "mut_ref"
                | "get"
                | "first"
                | "last"
                | "at"
                | "len"
                | "is_empty"
                | "has"
                | "push"
                | "put"
                | "find~"
                | "cut~"
                | "back~"
        ),
        _ => false,
    }
}

/// Operation that computed a slot together with its span.
fn placed_op(graph: &Graph, reg: Reg) -> Option<(&Op, Span)> {
    graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
        Instr::Set { dest, op, span }
            if *dest == reg =>
        {
            Some((op, *span))
        }
        _ => None,
    })
}

/// Slots of extracted parts (elements, fields, map entries) moved out of
/// their enclosing value. Codegen zeroes the source slot so the owner's
/// cleanup skips it.
pub fn given_parts(
    graph: &Graph,
    held: &dyn Fn(Span) -> bool,
    looking: &BTreeSet<BindingId>,
) -> HashSet<u32> {
    let mut out = HashSet::new();
    let returned = returned_regs(graph);
    let empty = crate::placeholders(graph);
    let to = Taker {
        held,
        returned: &returned,
        looking,
        empty: &empty,
    };
    for block in &graph.blocks {
        for instr in &block.instrs {
            let Instr::Set { dest, op, .. } = instr else {
                continue;
            };
            let part = match op {
                Op::Field { .. }
                | Op::Index { .. }
                | Op::Next { .. } => true,
                Op::MethodCall { name, .. } => matches!(
                    name.as_str(),
                    "get" | "first" | "last" | "at"
                ),
                _ => false,
            };
            if part && flows_out(graph, *dest, &to) {
                out.insert(dest.0);
            }
        }
    }
    out
}

/// Slots returned from the function.
fn returned_regs(graph: &Graph) -> BTreeSet<Reg> {
    graph
        .blocks
        .iter()
        .filter_map(|b| match b.end {
            crate::End::Return(Some(r)) => Some(r),
            _ => None,
        })
        .collect()
}

/// Whether a slot's value escapes into a binding, argument, or return.
///
/// `.or` itself does not cause an escape (e.g. `seen.at(x).or([]).at(y)`
/// only reads); it escapes only if the `.or` result escapes.
fn flows_out(graph: &Graph, reg: Reg, to: &Taker<'_>) -> bool {
    if to.returned.contains(&reg) {
        return true;
    }
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let Instr::Set {
                dest,
                op: Op::MethodCall { base, name, .. },
                ..
            } = instr
            {
                let asks = matches!(name.as_str(), "or" | "or_stop");
                if *base == reg && asks {
                    return flows_out(graph, *dest, to);
                }
            }
        }
    }
    let nobody = BindingId(u32::MAX);
    is_given_reg(graph, reg, nobody, to)
}

/// Context for deciding ownership transfer: value kinds, return slots,
/// and viewing bindings.
struct Taker<'a> {
    held: &'a dyn Fn(Span) -> bool,
    returned: &'a BTreeSet<Reg>,
    looking: &'a BTreeSet<BindingId>,
    empty: &'a BTreeSet<(BlockId, usize)>,
}

/// Whether a step's write to its binding carries only the absence of a
/// borrowed part.
///
/// Steps with an answer (`.then`, `.find`, `.with`) pre-fill their
/// binding before branching. When the receiver is a borrowed part
/// (`head::next`), only its absence reaches the binding and the part stays
/// owned by its host. `.when` never writes a separate answer.
fn carries_only_absence(graph: &Graph, binding: BindingId, reg: Reg) -> bool {
    let part = matches!(
        op_of(graph, reg),
        Some(Op::Field { .. } | Op::Index { .. })
    );
    if !part {
        return false;
    }
    let carried = graph.stepped.iter().any(|s| {
        s.binding == binding
            && s.value == reg
            && s.layer == crate::Layer::Carried
    });
    carried
        && graph.stepped.iter().any(|s| {
            s.binding == binding && s.layer == crate::Layer::Produced
        })
}

fn is_given_reg(
    graph: &Graph,
    reg: Reg,
    src_binding: BindingId,
    to: &Taker<'_>,
) -> bool {
    for (no, b) in graph.blocks.iter().enumerate() {
        for (at, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Store { binding, value, .. }
                    if *value == reg
                        && *binding != src_binding
                        && !to.looking.contains(binding)
                        && !to.empty.contains(&(BlockId(no as u32), at))
                        && !carries_only_absence(graph, *binding, reg) =>
                {
                    return true;
                }
                Instr::Set { dest, op, span } => match op {
                    Op::Call { callee, args }
                        if args.iter().enumerate().any(|(i, r)| {
                            *r == reg
                                && !crate::builtin_reads(callee, i)
                        }) =>
                    {
                        return true;
                    }
                    Op::CallValue { args, .. } if args.contains(&reg) => return true,
                    Op::MethodCall { base, name, args } => {
                        if (*base == reg || args.contains(&reg))
                            && matches!(
                                name.as_str(),
                                "or" | "or_stop"
                            )
                        {
                            return flows_out(graph, *dest, to);
                        }
                        if args.contains(&reg) {
                            if !matches!(
                                name.as_str(),
                                "len"
                                    | "is_empty"
                                    | "get"
                                    | "keys"
                                    | "copy"
                                    | "copy~"
                                    | "ref"
                                    | "mut_ref"
                                    | "find~"
                                    | "cut~"
                                    | "take~"
                            ) {
                                return true;
                            }
                        }
                    }
                    Op::List(elements) if elements.contains(&reg) => {
                        return true;
                    }
                    Op::Create { args, .. } | Op::Message { args, .. }
                        if args.contains(&reg) =>
                    {
                        return true;
                    }
                    Op::FnValue { captured, .. }
                        if captured.contains(&reg) =>
                    {
                        return true;
                    }
                    Op::Record { fields, .. }
                    | Op::Variant { fields, .. }
                        if fields.iter().any(|(_, r)| *r == reg) =>
                    {
                        return true;
                    }
                    Op::Replace { value, path, inserts, .. }
                        if *value == reg
                            || (*inserts
                                && path.last()
                                    == Some(&crate::Part::Index(reg))) =>
                    {
                        return true;
                    }
                    Op::Inside(base)
                    | Op::FaultPart { value: base, .. }
                        if *base == reg
                            && (to.held)(*span)
                            && flows_out(graph, *dest, to) =>
                    {
                        return true;
                    }
                    Op::Widen { value: base }
                        if *base == reg && flows_out(graph, *dest, to) =>
                    {
                        return true;
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    false
}

/// Span of the expression that wrote a value into this slot.
fn made_at(block: &crate::Block, place: Reg) -> Option<Span> {
    block.instrs.iter().find_map(|i| match i {
        Instr::Set { dest, span, .. } if *dest == place => Some(*span),
        _ => None,
    })
}
