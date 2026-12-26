use std::collections::BTreeSet;

use fortis_tree::BindingId;

use crate::ir::{Block, BlockId, Graph, Instr, Op};

/// Liveness sets for every block in a [`Graph`].
///
/// A binding is live at a point if some path from that point reads it before
/// overwriting it. Because the answer at a block entry depends on all reachable
/// successors, it is computed globally.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reach {
    /// Bindings live on entry to each block.
    pub into: Vec<BTreeSet<BindingId>>,
    /// Bindings live on exit from each block.
    pub out: Vec<BTreeSet<BindingId>>,
    /// Number of fixed-point iterations required until all sets stabilized.
    pub rounds: u32,
}

/// Pair `(used_before_def, written)` summarizing one block.
///
/// Only reads that occur before a write to the same binding within the block are
/// counted in `used_before_def`.
type Touched = (BTreeSet<BindingId>, BTreeSet<BindingId>);

fn reads_and_writes(block: &Block) -> Touched {
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    for i in &block.instrs {
        match i {
            Instr::Set { op, .. } => {
                if let Op::Load { binding, .. } = op {
                    if !writes.contains(binding) {
                        reads.insert(*binding);
                    }
                }
            }
            Instr::Store { binding, .. } => {
                writes.insert(*binding);
            }
            Instr::Drop { .. } => {}
        }
    }
    (reads, writes)
}

/// Computes backward liveness for all bindings in `graph`.
///
/// A block's live-out set is the union of its successors' live-in sets. Walking
/// backward answers whether a binding's value is still needed in the future.
pub fn reachable(graph: &Graph) -> Reach {
    reachable_on(graph, |block| graph.after(block))
}

/// Computes binding liveness with the successor edges selected by an analysis.
pub fn reachable_on(
    graph: &Graph,
    successors: impl Fn(BlockId) -> Vec<BlockId>,
) -> Reach {
    let facts: Vec<Touched> =
        graph.blocks.iter().map(reads_and_writes).collect();
    let n = graph.blocks.len();
    let mut into: Vec<BTreeSet<BindingId>> = vec![BTreeSet::new(); n];
    let mut out: Vec<BTreeSet<BindingId>> = vec![BTreeSet::new(); n];
    let mut rounds = 0;

    loop {
        rounds += 1;
        let mut changed = false;
        for no in (0..n).rev() {
            let mut after = BTreeSet::new();
            for to in successors(BlockId(no as u32)) {
                after.extend(into[to.0 as usize].iter().cloned());
            }
            let (reads, writes) = &facts[no];
            let mut before = reads.clone();
            before.extend(
                after.iter().filter(|x| !writes.contains(*x)).cloned(),
            );
            if after != out[no] || before != into[no] {
                changed = true;
                out[no] = after;
                into[no] = before;
            }
        }
        if !changed {
            return Reach { into, out, rounds };
        }
    }
}
