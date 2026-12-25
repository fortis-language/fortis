use fortis_diagnostics::Span;
use fortis_tree::BindingId;

use crate::ir::{BlockId, Graph, Instr, RegionId};
use crate::liveness::Reach;

/// Record of a store whose value stays needed outside its own region.
///
/// This is a raw CFG fact, not an error: the graph carries no types, so only the
/// type checker knows whether the escaped value is a view into expiring memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Leaves {
    pub binding: BindingId,
    /// Region in which the store occurs.
    pub from: RegionId,
    /// Outermost region from which the stored value is still reachable.
    pub to: RegionId,
    /// Source span of the store, used by diagnostics.
    pub at: Span,
}

/// Returns all stores whose value remains live beyond its enclosing region.
///
/// For every store, the store's region must outlive (contain directly or
/// indirectly) every region from which the binding can still be read according to
/// liveness analysis.
pub fn leaves(graph: &Graph, reach: &Reach) -> Vec<Leaves> {
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let from = block.region;
        for (at, i) in block.instrs.iter().enumerate() {
            let Instr::Store { binding, span, .. } = i else {
                continue;
            };
            let outside =
                needed_outside(graph, reach, no, at, *binding, from);
            if let Some(to) = outside {
                out.push(Leaves {
                    binding: *binding,
                    from,
                    to,
                    at: *span,
                });
            }
        }
    }
    out
}

/// Finds the outermost region that reads `(store_block, store_at)` and is not
/// outlived by the store's region.
///
/// Walks reachable blocks while the binding stays live on entry and has not been
/// overwritten. Dominance is checked via the region tree, not region IDs.
fn needed_outside(
    graph: &Graph,
    reach: &Reach,
    store_block: usize,
    store_at: usize,
    binding: BindingId,
    from: RegionId,
) -> Option<RegionId> {
    if graph.blocks[store_block].instrs[store_at + 1..]
        .iter()
        .any(|i| writes(i, binding))
    {
        return None;
    }
    if !reach.out[store_block].contains(&binding) {
        return None;
    }
    let mut reached = vec![false; graph.blocks.len()];
    let mut stack = graph.after(BlockId(store_block as u32));
    while let Some(id) = stack.pop() {
        let no = id.0 as usize;
        if reached[no] || !reach.into[no].contains(&binding) {
            continue;
        }
        reached[no] = true;
        if !graph.blocks[no].instrs.iter().any(|i| writes(i, binding)) {
            stack.extend(graph.after(id));
        }
    }
    let mut worst: Option<RegionId> = None;
    for (no, block) in graph.blocks.iter().enumerate() {
        if !reached[no] || graph.outlives(from, block.region) {
            continue;
        }
        let wider = match worst {
            None => true,
            Some(w) => graph.outlives(block.region, w),
        };
        if wider {
            worst = Some(block.region);
        }
    }
    worst
}

/// Reports whether `instr` overwrites `binding`.
fn writes(instr: &Instr, binding: BindingId) -> bool {
    matches!(instr, Instr::Store { binding: written, .. } if *written == binding)
}

/// Formats escaping stores, one per line.
///
/// Only stores that leave their region are printed.
pub fn print_leaves(graph: &Graph, reach: &Reach) -> String {
    let mut out = String::new();
    for l in leaves(graph, reach) {
        let name = name_of(graph, l.binding);
        out.push_str(&format!(
            "  {name} leaves region {} into region {}\n",
            l.from.0, l.to.0
        ));
    }
    out
}

/// Formats a binding as it appears in the graph, e.g. `x#2`.
fn name_of(graph: &Graph, binding: BindingId) -> String {
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Store {
                binding: id, name, ..
            } = i
            {
                if *id == binding {
                    return format!("{name}#{}", binding.0);
                }
            }
        }
    }
    format!("#{}", binding.0)
}

/// Returns the memory region containing block `at`.
pub fn region_at(graph: &Graph, at: BlockId) -> Option<RegionId> {
    graph.blocks.get(at.0 as usize).map(|b| b.region)
}
