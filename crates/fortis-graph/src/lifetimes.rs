use std::collections::BTreeSet;

use fortis_tree::BindingId;

use crate::ir::{BlockId, Graph, Instr, Op};
use crate::liveness::{Reach, RegViews};

/// Finds the last `(block, instr_index)` that reads each binding.
///
/// This identifies where a binding stops being needed, not whether freeing it is
/// legal: ownership and value kind are checked separately. Values are sets of
/// bindings because a single read site may anchor both a binding and references
/// derived from it.
///
/// Blocks are resolved via backward liveness (global fixed point); within each
/// block, a reverse linear scan finds the last textual use.
pub fn last_needed(
    graph: &Graph,
    reach: &Reach,
    bindings: &BTreeSet<BindingId>,
) -> Vec<(BlockId, usize)> {
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        if bindings.iter().any(|b| reach.out[no].contains(b)) {
            continue;
        }
        let touches = bindings.iter().any(|b| {
            reach.into[no].contains(b)
                || block.instrs.iter().any(|i| writes(i, *b))
        });
        if !touches {
            continue;
        }
        let last = block
            .instrs
            .iter()
            .enumerate()
            .filter(|(_, i)| {
                bindings
                    .iter()
                    .any(|b| touches_direct(i, *b))
            })
            .map(|(at, _)| at)
            .next_back();
        if let Some(at) = last {
            out.push((BlockId(no as u32), at));
        }
    }
    out
}

/// Reports whether `instr` stores into `binding`.
pub(crate) fn writes(instr: &Instr, binding: BindingId) -> bool {
    matches!(instr, Instr::Store { binding: to, .. } if *to == binding)
}

/// Reports whether `instr` directly loads or stores `binding`.
fn touches_direct(instr: &Instr, binding: BindingId) -> bool {
    match instr {
        Instr::Set { op, .. } => {
            matches!(op,
                Op::Load { binding: read, .. } if *read == binding)
        }
        Instr::Store { binding: to, .. } => *to == binding,
        Instr::Drop { .. } => false,
    }
}

/// Reports whether `instr` reads or writes `binding`, including through
/// registers derived from a load of the binding.
pub(crate) fn touches_name(
    instr: &Instr,
    binding: BindingId,
    views: &RegViews,
) -> bool {
    match instr {
        Instr::Set { op, .. } => {
            matches!(op,
                Op::Load { binding: read, .. } if *read == binding)
                || op
                    .operands()
                    .iter()
                    .any(|r| views.carries(*r, binding))
        }
        Instr::Store {
            binding: to, value, ..
        } => *to == binding || views.carries(*value, binding),
        Instr::Drop { .. } => false,
    }
}

/// Finds bindings that become dead along a specific edge `(from, to)`.
///
/// For example, a loop condition reads `bound` on every iteration: it remains
/// live on the edge into the loop body but is dead on the exit edge. No single
/// instruction in the header block can hold the free, so the edge itself is the
/// drop point.
pub fn ends_on_edge(
    graph: &Graph,
    reach: &Reach,
    from: BlockId,
) -> Vec<(BlockId, BTreeSet<BindingId>)> {
    let mut out = Vec::new();
    for to in graph.after(from) {
        let gone: BTreeSet<BindingId> = reach.out[from.0 as usize]
            .difference(&reach.into[to.0 as usize])
            .cloned()
            .collect();
        if !gone.is_empty() {
            out.push((to, gone));
        }
    }
    out
}
