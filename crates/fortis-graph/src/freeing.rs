use std::collections::BTreeSet;

use fortis_tree::{BindingId, UnOp};

use crate::ir::{Block, BlockId, End, Graph, Instr, Op, Reg};
use crate::Ty;
use crate::lifetimes::{
    ends_on_edge, last_needed, touches_name, writes,
};
use crate::liveness::{Reach, RegViews, reg_views};

/// Program point where a free is placed.
///
/// Three forms are needed: bindings end either after an instruction, along a
/// control-flow edge (lowered via a trampoline block), or at function entry for
/// unused parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Where {
    /// At function entry, after parameters are placed in their slots.
    Entry,
    /// Immediately after the instruction at `(block, index)`.
    After(BlockId, usize),
    /// On the control-flow edge `(from, to)`.
    OnEdge(BlockId, BlockId),
}

/// One planned free: which binding is freed and where.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Freed {
    pub binding: BindingId,
    pub at: Where,
}

/// Finds bindings that alias or view the value held by `binding`.
///
/// Two kinds: references created by `ref()` or `mut_ref()`, and non-owning views
/// listed in `looking` that received the value or a sub-part (field, element,
/// iteration element, or payload of `~T`). Only non-moved loads carry the value;
/// moved loads transfer ownership away.
pub fn views_of(
    graph: &Graph,
    binding: BindingId,
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> BTreeSet<BindingId> {
    let mut views = BTreeSet::new();
    let mut watched = BTreeSet::from([binding]);
    let mut carrying: BTreeSet<Reg> = BTreeSet::new();
    let cell_owner = is_cell_owner_binding(graph, binding);
    let mut refs: BTreeSet<BindingId> = BTreeSet::new();
    let mut through: BTreeSet<Reg> = BTreeSet::new();
    loop {
        let mut added = false;
        for (no, block) in graph.blocks.iter().enumerate() {
            for (at, instr) in block.instrs.iter().enumerate() {
                let here = (BlockId(no as u32), at);
                let carried = match instr {
                    Instr::Set { dest, op, .. } => match op {
                        Op::Load { binding: src, .. } => {
                            if *src != binding && watched.contains(src) {
                                through.insert(*dest);
                            }
                            watched.contains(src)
                                && !given.contains(&here)
                                && carrying.insert(*dest)
                        }
                        Op::Inside(base)
                        | Op::FaultPart { value: base, .. }
                        | Op::Widen { value: base }
                        | Op::Fault { value: base, .. }
                        | Op::Field { base, .. }
                        | Op::Index { base, .. }
                        | Op::Next { source: base, .. } => {
                            if through.contains(base) {
                                through.insert(*dest);
                            }
                            carrying.contains(base)
                                && carrying.insert(*dest)
                        }
                        Op::Record { .. } | Op::Variant { .. } | Op::Call { .. } => {
                            carries_through(graph, op, *dest, |r| carrying.contains(&r))
                                && carrying.insert(*dest)
                        }
                        Op::Unary {
                            op: UnOp::Deref,
                            value: base,
                        } if !cell_owner => {
                            if through.contains(base) {
                                through.insert(*dest);
                            }
                            carrying.contains(base)
                                && carrying.insert(*dest)
                        }
                        Op::MethodCall { base, name, args }
                            if matches!(
                                name.as_str(),
                                "get" | "at" | "first" | "last" | "or" | "or_stop"
                            ) =>
                        {
                            let from = through.contains(base)
                                || (name == "or"
                                    && args.iter().any(|a| through.contains(a)));
                            if from {
                                through.insert(*dest);
                            }
                            from && carrying.insert(*dest)
                        }
                        _ => false,
                    },
                    Instr::Store { binding: to, value, .. } => {
                        watched.contains(to)
                            && !given.contains(&here)
                            && carrying.insert(*value)
                    }
                    Instr::Drop { .. } => false,
                };
                added |= carried;
                let Instr::Store {
                    binding: target,
                    value,
                    ..
                } = instr
                else {
                    continue;
                };
                if watched.contains(target) || given.contains(&here) {
                    continue;
                }
                let looks = (looking.contains(target)
                    || query_answer(graph, *value)
                        && through.contains(value))
                    && carrying.contains(value);
                let ptr_view = !cell_owner
                    && is_ptr_of(graph, *value, &carrying);
                let reffed = !cell_owner
                    && is_ref_of(graph, *value, &carrying);
                let copied = matches!(
                    defining_op(graph, *value),
                    Some(Op::Load { binding: src, .. })
                        if refs.contains(src)
                );
                let inside_ref = !cell_owner
                    && carrying.contains(value)
                    && matches!(
                        defining_op(graph, *value),
                        Some(Op::Inside(src) | Op::FaultPart { value: src, .. })
                            if matches!(
                                defining_op(graph, *src),
                                Some(Op::Load { binding, .. })
                                    if refs.contains(binding)
                            )
                    );
                let unpacked = !cell_owner
                    && carrying.contains(value)
                    && matches!(
                        defining_op(graph, *value),
                        Some(Op::Inside(src) | Op::FaultPart { value: src, .. })
                            if carrying.contains(src)
                    )
                    && written_once(graph, *target);
                let reffed = reffed || inside_ref || unpacked;
                if looks || ptr_view || reffed || copied {
                    views.insert(*target);
                    watched.insert(*target);
                    if reffed || copied {
                        refs.insert(*target);
                    }
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }
    views
}

/// Reports whether `binding` is assigned exactly once in `graph`.
///
/// Step parameters are written once before the branch, whereas reassigned
/// bindings act as merge slots.
fn written_once(graph: &Graph, binding: BindingId) -> bool {
    graph
        .blocks
        .iter()
        .flat_map(|b| &b.instrs)
        .filter(|i| writes(i, binding))
        .take(2)
        .count()
        == 1
}

/// Reports whether an operation carries a view from an operand into its result:
/// a nominal or optional result built with a reference operand.
pub(crate) fn carries_through(
    graph: &Graph,
    op: &Op,
    dest: Reg,
    carrying: impl Fn(Reg) -> bool,
) -> bool {
    let result = graph
        .reg_types
        .get(dest.0 as usize)
        .and_then(Option::as_ref)
        .is_some_and(|t| matches!(t, Ty::Optional(..) | Ty::Data(..) | Ty::Enum(_)));
    if !result {
        return false;
    }
    let reference = |r: &Reg| {
        carrying(*r)
            && graph
                .reg_types
                .get(r.0 as usize)
                .and_then(Option::as_ref)
                .is_some_and(|t| matches!(t, Ty::Ref(_) | Ty::MutRef(_)))
    };
    match op {
        Op::Record { fields, .. } | Op::Variant { fields, .. } => {
            fields.iter().any(|(_, r)| reference(r))
        }
        Op::Call { args, .. } => args.iter().any(reference),
        _ => false,
    }
}

/// Reports whether `value` comes from a collection query (or `.or`/`.or_stop`
/// over one); views derived from it still alias the collection.
fn query_answer(graph: &Graph, value: Reg) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::MethodCall { name, .. })
            if matches!(name.as_str(), "get" | "at" | "first" | "last" | "or" | "or_stop")
    )
}

/// Reports whether an operation creates a reference to one of the tracked bindings.
fn is_ref_of(
    graph: &Graph,
    value: Reg,
    carrying: &BTreeSet<Reg>,
) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::MethodCall { base, name, args })
            if args.is_empty()
                && matches!(name.as_str(), "ref" | "mut_ref")
                && carrying.contains(base)
    )
}

/// Reports whether `binding` owns a `Cell<C>` closed via `Op::Drain` at scope
/// exit. Taking `&c` on a `Cell<C>` yields a non-owning `Addr<C>` and does not
/// extend the owner's lifetime.
fn is_cell_owner_binding(graph: &Graph, binding: BindingId) -> bool {
    graph.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| match i {
            Instr::Set {
                op:
                    Op::Drain {
                        cell: reg,
                        ..
                    },
                ..
            } => matches!(
                defining_op(graph, *reg),
                Some(Op::Load { binding: src, .. }) if *src == binding
            ),
            Instr::Store {
                binding: to, value, ..
            } if *to == binding => {
                matches!(defining_op(graph, *value), Some(Op::Create { .. }))
            }
            _ => false,
        })
    })
}

/// Reports whether an operation takes a raw pointer to one of the tracked
/// bindings: `&x`, `&mut x`, `&pt.f`, `&xs[i]`, `&*p`, or `&mut *p`.
fn is_ptr_of(
    graph: &Graph,
    value: Reg,
    carrying: &BTreeSet<Reg>,
) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::Unary {
            op: UnOp::Addr | UnOp::AddrMut,
            value: src,
        }) if carrying.contains(src)
    )
}

fn defining_op(graph: &Graph, reg: Reg) -> Option<&Op> {
    for b in &graph.blocks {
        for i in &b.instrs {
            if let Instr::Set { dest, op, .. } = i {
                if *dest == reg {
                    return Some(op);
                }
            }
        }
    }
    None
}

/// Computes free insertion points for a single binding.
///
/// Returns placement locations only. Whether freeing is allowed depends on
/// ownership, and whether freeing is needed depends on value type (e.g. numbers
/// allocate nothing).
pub fn freeing(
    graph: &Graph,
    reach: &Reach,
    binding: BindingId,
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let views = views_of(graph, binding, looking, given);
    let mut all_bindings = views;
    all_bindings.insert(binding);
    let carried = &reach.views;

    let untouched = graph.blocks.iter().all(|block| {
        block.instrs.iter().all(|i| {
            !all_bindings
                .iter()
                .any(|b| touches_name(i, *b, carried))
        })
    });
    if untouched {
        return vec![Freed {
            binding,
            at: Where::Entry,
        }];
    }

    let mut out =
        overwritten(graph, reach, binding, &all_bindings, given);
    for (block_id, at) in last_needed(graph, reach, &all_bindings) {
        let block = &graph.blocks[block_id.0 as usize];
        if gives_binding(block, block_id, at, binding, given) {
            continue;
        }
        let end = block.instrs.len();
        let after = needed_until(
            graph,
            reach,
            block,
            at,
            end,
            binding,
            &all_bindings,
        );
        out.push(Freed {
            binding,
            at: Where::After(block_id, after),
        });
    }

    for no in 0..graph.blocks.len() {
        let from = BlockId(no as u32);
        let block = &graph.blocks[no];
        let last = block.instrs.iter().rposition(|i| {
            all_bindings
                .iter()
                .any(|b| touches_name(i, *b, carried))
        });
        if last.is_some_and(|at| {
            gives_binding(block, from, at, binding, given)
        }) {
            continue;
        }
        for (to, gone) in ends_on_edge(graph, reach, from) {
            if gone.iter().any(|b| all_bindings.contains(b))
                && !all_bindings
                    .iter()
                    .any(|b| reach.into[to.0 as usize].contains(b))
            {
                out.push(Freed {
                    binding,
                    at: Where::OnEdge(from, to),
                });
            }
        }
    }
    out.sort();
    out
}

/// Reports whether the instruction transfers ownership of `binding`.
///
/// Placeholder stores (`Instr::Store`) appear in `given` from [`placeholders`],
/// but transfer ownership only for their own target `to == binding`, not for an
/// outer owner viewing `to`.
fn gives_binding(
    block: &Block,
    id: BlockId,
    at: usize,
    binding: BindingId,
    given: &BTreeSet<(BlockId, usize)>,
) -> bool {
    given.contains(&(id, at))
        && !matches!(
            block.instrs[at],
            Instr::Store { binding: to, .. } if to != binding
        )
}

/// Finds values overwritten by a later store to the same binding in the same block.
///
/// Stores split a block into segments. Each segment ends at its last use (of the
/// binding or any view into it) and is freed afterward unless ownership was moved
/// out. An untouched segment holds a value dead on entry that was already freed by
/// a predecessor or edge. The final segment is handled separately.
fn overwritten(
    graph: &Graph,
    reach: &Reach,
    binding: BindingId,
    all_bindings: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let views = &reach.views;
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let block_id = BlockId(no as u32);
        let mut owned = all_bindings
            .iter()
            .any(|b| reach.into[no].contains(b));
        let mut seen: Option<usize> = None;
        for (at, instr) in block.instrs.iter().enumerate() {
            if writes(instr, binding) {
                if owned
                    && let Some(last) = seen
                    && !gives_binding(block, block_id, last, binding, given)
                {
                    out.push(Freed {
                        binding,
                        at: Where::After(
                            block_id,
                            needed_until(
                                graph,
                                reach,
                                block,
                                last,
                                at,
                                binding,
                                all_bindings,
                            ),
                        ),
                    });
                }
                owned = true;
                seen = Some(at);
            } else if all_bindings
                .iter()
                .any(|b| touches_name(instr, *b, views))
            {
                if owned {
                    seen = Some(at);
                    if gives_binding(block, block_id, at, binding, given) {
                        owned = false;
                    }
                }
            }
        }
    }
    out
}

/// Returns the last instruction index before `end` that needs the binding's value.
///
/// Checking the last direct touch is not enough — e.g. `"{g} {g.len()}"` reads
/// `g` twice and concatenates afterward — so this scans all loads since the
/// segment's store and takes the farthest use of those registers or their views.
fn needed_until(
    graph: &Graph,
    reach: &Reach,
    block: &Block,
    last: usize,
    end: usize,
    binding: BindingId,
    bindings: &BTreeSet<BindingId>,
) -> usize {
    let views = &reach.views;
    let from = block.instrs[..last]
        .iter()
        .rposition(|i| writes(i, binding))
        .unwrap_or(0);
    (from..=last)
        .filter(|&at| {
            let instr = &block.instrs[at];
            bindings
                .iter()
                .any(|b| touches_name(instr, *b, views))
        })
        .map(|at| match &block.instrs[at] {
            Instr::Set {
                op: Op::Load { .. },
                ..
            } => used_until(graph, block, at, end),
            _ => at,
        })
        .max()
        .unwrap_or(last)
}

/// Returns the last instruction index before `end` that uses register `at`.
///
/// Loading a binding only moves it into a register; freeing must wait until that
/// register and any derived views (field, element, `~T` payload, or `.or`, `.when`,
/// `get`, `first`, `last`, `at` results) finish being read.
fn used_until(graph: &Graph, block: &Block, at: usize, end: usize) -> usize {
    let Instr::Set { dest, .. } = &block.instrs[at] else {
        return at;
    };
    let mut seen = vec![*dest];
    let mut until = at;
    for (idx, instr) in
        block.instrs.iter().enumerate().take(end).skip(at + 1)
    {
        let reads = match instr {
            Instr::Set { op, .. } => {
                op.operands().iter().any(|r| seen.contains(r))
            }
            Instr::Store { value, .. } => seen.contains(value),
            Instr::Drop { .. } => false,
        };
        if !reads {
            continue;
        }
        until = idx;
        if let Instr::Set { dest, op, .. } = instr {
            let view = match op {
                Op::Field { base, .. } | Op::Index { base, .. } => {
                    seen.contains(base)
                }
                Op::Inside(base)
                | Op::FaultPart { value: base, .. }
                | Op::Widen { value: base }
                | Op::Fault { value: base, .. } => seen.contains(base),
                Op::Unary {
                    op: fortis_tree::UnOp::Addr
                        | fortis_tree::UnOp::AddrMut
                        | fortis_tree::UnOp::Deref,
                    value,
                } => seen.contains(value),
                Op::MethodCall { base, name, args } => {
                    seen.contains(base) && looks_inside(name)
                        || name == "or" && args.iter().any(|a| seen.contains(a))
                }
                Op::Record { .. } | Op::Variant { .. } | Op::Call { .. } => {
                    carries_through(graph, op, *dest, |r| seen.contains(&r))
                }
                _ => false,
            };
            if view {
                seen.push(*dest);
            }
        }
    }
    until
}

/// Reports whether a method returns a view into its receiver.
pub(crate) fn looks_inside(name: &str) -> bool {
    matches!(
        name,
        "or" | "or_stop" | "when" | "get" | "first" | "last" | "at"
    )
}

/// Finds loads whose values escape via `return`.
///
/// Returned values transfer ownership to the caller, so a load under `return`
/// counts as a move with nothing to free afterward. Earlier values overwritten in
/// the same binding before returning are still freed normally.
pub fn returned_reads(graph: &Graph) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for block in &graph.blocks {
        let End::Return(Some(answer)) = &block.end else {
            continue;
        };
        for (no, other) in graph.blocks.iter().enumerate() {
            for (at, i) in other.instrs.iter().enumerate() {
                let crate::ir::Instr::Set {
                    dest,
                    op: crate::ir::Op::Load { .. },
                    ..
                } = i
                else {
                    continue;
                };
                if dest == answer {
                    out.insert((BlockId(no as u32), at));
                }
            }
        }
    }
    out
}

/// Finds placeholder stores emitted before a chain-step branch.
///
/// A step writes the receiver into its result binding before testing presence so
/// the empty path carries the receiver's emptiness and reason across blocks. On
/// the present path, the binding is overwritten before being read (`.then` writes
/// its block result), so the earlier value belongs to the step parameter or
/// receiver owner and must not be freed there. `.when` is excluded because its
/// true path keeps the value in place.
pub fn placeholders(graph: &Graph) -> BTreeSet<(BlockId, usize)> {
    let views = reg_views(graph);
    placeholders_with(graph, &views)
}

fn placeholders_with(
    graph: &Graph,
    views: &RegViews,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let End::Branch { cond, then, other } = &block.end else {
            continue;
        };
        let asked = block.instrs.iter().find_map(|i| match i {
            Instr::Set {
                dest,
                op: Op::Present(held),
                ..
            } if dest == cond => Some(*held),
            _ => None,
        });
        let Some(asked) = asked else {
            continue;
        };
        for (at, instr) in block.instrs.iter().enumerate() {
            let Instr::Store { binding, value, .. } = instr else {
                continue;
            };
            if *value == asked
                && rewritten(graph, views, *then, *other, *binding)
            {
                out.insert((BlockId(no as u32), at));
            }
        }
    }
    out
}

/// Reports whether `binding` is overwritten before being read on every path from
/// the block.
///
/// Paths returning without overwriting do not corrupt the step result; paths
/// reaching the merge block `stop` without overwriting do (as in `.when`).
fn rewritten(
    graph: &Graph,
    views: &RegViews,
    from: BlockId,
    stop: BlockId,
    binding: BindingId,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut ahead = vec![from];
    while let Some(at) = ahead.pop() {
        if !seen.insert(at) {
            continue;
        }
        if at == stop {
            return false;
        }
        let block = &graph.blocks[at.0 as usize];
        let first = block
            .instrs
            .iter()
            .find(|i| touches_name(i, binding, views));
        match first {
            Some(i) if writes(i, binding) => continue,
            Some(_) => return false,
            None => {}
        }
        if matches!(block.end, End::Return(_) | End::Stop) {
            continue;
        }
        ahead.extend(graph.after(at));
    }
    true
}

/// Computes all free points in `graph` for the given owned and viewing bindings.
///
/// The binding lists come from the caller because the graph does not track types
/// or ownership. Returned loads and step placeholders are added to `given` here
/// automatically.
pub fn freeing_all(
    graph: &Graph,
    reach: &Reach,
    owning: &[BindingId],
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let mut given = given.clone();
    given.extend(returned_reads(graph));
    given.extend(placeholders_with(graph, &reach.views));
    let mut out = Vec::new();
    for b in owning {
        out.extend(freeing(graph, reach, *b, looking, &given));
    }
    out.sort();
    out
}

/// Materializes planned [`Freed`] entries as explicit [`Instr::Drop`] instructions.
///
/// Must run *after* [`freeing_all`] so the pre-drop graph seen by liveness,
/// `freeing_all`, and Lean differential checks stays unchanged.
///
/// - [`Where::Entry`] inserts drops at index 0 of block `0`.
/// - [`Where::After`] inserts drops immediately after `(block, index)`.
/// - [`Where::OnEdge`] creates one trampoline block per `(from, to)` edge
///   carrying the edge drops and redirects `from`'s edge(s) through it.
///
/// Remaps `graph.site_ids` and `graph.condition_calls` to follow shifted
/// instruction indices inside each block.
pub fn materialize_drops(graph: &mut Graph, freed: &[Freed]) {
    if freed.is_empty() || graph.blocks.is_empty() {
        return;
    }
    let mut binding_spans: std::collections::BTreeMap<BindingId, fortis_diagnostics::Span> =
        std::collections::BTreeMap::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            match instr {
                Instr::Store { binding, span, .. } => {
                    binding_spans.entry(*binding).or_insert(*span);
                }
                Instr::Set { op: Op::Load { binding, .. }, span, .. } => {
                    binding_spans.entry(*binding).or_insert(*span);
                }
                _ => {}
            }
        }
    }
    let span_of = |b: BindingId| {
        binding_spans
            .get(&b)
            .copied()
            .unwrap_or_else(|| fortis_diagnostics::Span::new(0, 0, 0))
    };

    let mut entry_drops: Vec<BindingId> = Vec::new();
    let mut after_drops: std::collections::BTreeMap<(BlockId, usize), Vec<BindingId>> =
        std::collections::BTreeMap::new();
    let mut edge_drops: std::collections::BTreeMap<(BlockId, BlockId), Vec<BindingId>> =
        std::collections::BTreeMap::new();

    for f in freed {
        match f.at {
            Where::Entry => {
                if !entry_drops.contains(&f.binding) {
                    entry_drops.push(f.binding);
                }
            }
            Where::After(block, idx) => {
                let list = after_drops.entry((block, idx)).or_default();
                if !list.contains(&f.binding) {
                    list.push(f.binding);
                }
            }
            Where::OnEdge(from, to) => {
                let list = edge_drops.entry((from, to)).or_default();
                if !list.contains(&f.binding) {
                    list.push(f.binding);
                }
            }
        }
    }

    let mut new_site_ids = std::collections::BTreeMap::new();
    let mut new_cond_calls = std::collections::HashMap::new();

    for (b_idx, block) in graph.blocks.iter_mut().enumerate() {
        let block_id = BlockId(b_idx as u32);
        let has_entry = b_idx == 0 && !entry_drops.is_empty();
        let has_after = after_drops
            .range((block_id, 0)..=(block_id, usize::MAX))
            .next()
            .is_some();
        if !has_entry && !has_after {
            for (&(sb, si), &site) in &graph.site_ids {
                if sb == b_idx as u32 {
                    new_site_ids.insert((sb, si), site);
                }
            }
            for (&(cb, ci), calls) in &graph.condition_calls {
                if cb == b_idx as u32 {
                    new_cond_calls.insert((cb, ci), calls.clone());
                }
            }
            continue;
        }
        let old_instrs = std::mem::take(&mut block.instrs);
        let mut rebuilt = Vec::with_capacity(old_instrs.len() + entry_drops.len());
        if has_entry {
            for &b in &entry_drops {
                rebuilt.push(Instr::Drop { binding: b, span: span_of(b) });
            }
        }
        for (old_idx, instr) in old_instrs.into_iter().enumerate() {
            let new_idx = rebuilt.len();
            if let Some(&site) = graph.site_ids.get(&(b_idx as u32, old_idx)) {
                new_site_ids.insert((b_idx as u32, new_idx), site);
            }
            if let Some(calls) = graph.condition_calls.get(&(b_idx as u32, old_idx)) {
                new_cond_calls.insert((b_idx as u32, new_idx), calls.clone());
            }
            rebuilt.push(instr);
            if let Some(drops) = after_drops.get(&(block_id, old_idx)) {
                for &b in drops {
                    rebuilt.push(Instr::Drop { binding: b, span: span_of(b) });
                }
            }
        }
        block.instrs = rebuilt;
    }

    graph.site_ids = new_site_ids;
    graph.condition_calls = new_cond_calls;

    for ((from, to), drops) in edge_drops {
        let Some(from_blk) = graph.blocks.get(from.0 as usize) else {
            continue;
        };
        let region = from_blk.region;
        let tramp_id = BlockId(graph.blocks.len() as u32);
        let instrs = drops
            .into_iter()
            .map(|b| Instr::Drop { binding: b, span: span_of(b) })
            .collect();
        graph.blocks.push(Block {
            instrs,
            end: End::Goto(to),
            region,
        });
        let from_blk = &mut graph.blocks[from.0 as usize];
        match &mut from_blk.end {
            End::Goto(target) if *target == to => *target = tramp_id,
            End::Branch { then, other, .. } => {
                if *then == to {
                    *then = tramp_id;
                }
                if *other == to {
                    *other = tramp_id;
                }
            }
            _ => {}
        }
    }
}

/// Formats planned frees, one per line.
pub fn print_freeing(
    graph: &Graph,
    reach: &Reach,
    owning: &[BindingId],
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> String {
    let freed = freeing_all(graph, reach, owning, looking, given);
    print_freed(graph, &freed)
}

/// Formats an already-computed slice of [`Freed`] entries.
pub fn print_freed(graph: &Graph, freed: &[Freed]) -> String {
    let mut out = String::new();
    for f in freed {
        let name = shown(graph, f.binding);
        match f.at {
            Where::Entry => out.push_str(&format!(
                "  free {name}: at entry\n"
            )),
            Where::After(BlockId(block), at) => {
                out.push_str(&format!(
                    "  free {name}: block {block}, \
                 after instruction {at}\n"
                ))
            }
            Where::OnEdge(BlockId(from), BlockId(to)) => {
                out.push_str(&format!(
                    "  free {name}: on edge {from} -> {to}\n"
                ))
            }
        }
    }
    out
}

/// Formats a binding as shown in the graph (e.g. `x#2`), searching both stores
/// and loads so read-only parameters are included.
fn shown(graph: &Graph, binding: BindingId) -> String {
    for block in &graph.blocks {
        for i in &block.instrs {
            let found = match i {
                crate::ir::Instr::Store {
                    binding: id, name, ..
                } if *id == binding => Some(name),
                crate::ir::Instr::Set {
                    op: crate::ir::Op::Load { binding: id, name },
                    ..
                } if *id == binding => Some(name),
                _ => None,
            };
            if let Some(name) = found {
                return format!("{name}#{}", binding.0);
            }
        }
    }
    format!("#{}", binding.0)
}
