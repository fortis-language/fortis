use std::collections::{BTreeMap, BTreeSet};

use fortis_tree::{BindingId, UnOp};

use crate::freeing::{carries_through, looks_inside};
use crate::ir::{Block, BlockId, End, Graph, Instr, Op, Reg};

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
    /// Registers carrying values read from bindings, including derived views.
    pub(crate) views: RegViews,
}

/// Registers carrying values read from bindings, including derived views.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct RegViews {
    by_reg: BTreeMap<Reg, BTreeSet<BindingId>>,
}

impl RegViews {
    pub(crate) fn carries(&self, reg: Reg, binding: BindingId) -> bool {
        self.by_reg
            .get(&reg)
            .is_some_and(|set| set.contains(&binding))
    }

    fn bindings(&self, reg: Reg) -> Option<&BTreeSet<BindingId>> {
        self.by_reg.get(&reg)
    }

    fn add(&mut self, reg: Reg, binding: BindingId) -> bool {
        self.by_reg.entry(reg).or_default().insert(binding)
    }
}

/// Reports whether `op` carries the value of register `reg` into `dest`.
fn carries_reg(graph: &Graph, op: &Op, dest: Reg, reg: Reg) -> bool {
    match op {
        Op::Field { base, .. } | Op::Index { base, .. } => *base == reg,
        Op::Inside(base)
        | Op::FaultPart { value: base, .. }
        | Op::Widen { value: base }
        | Op::Fault { value: base, .. } => *base == reg,
        Op::Unary {
            op: UnOp::Addr | UnOp::AddrMut | UnOp::Deref,
            value,
        } => *value == reg,
        Op::MethodCall { base, name, args } => {
            *base == reg && looks_inside(name)
                || name == "or" && args.contains(&reg)
        }
        Op::Record { .. } | Op::Variant { .. } | Op::Call { .. } => {
            carries_through(graph, op, dest, |r| r == reg)
        }
        _ => false,
    }
}

/// Finds every register that carries a binding's value or a derived view.
pub(crate) fn reg_views(graph: &Graph) -> RegViews {
    let mut views = RegViews::default();
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Set {
                dest,
                op: Op::Load { binding, .. },
                ..
            } = i
            {
                views.add(*dest, *binding);
            }
        }
    }
    loop {
        let mut changed = false;
        for block in &graph.blocks {
            for i in &block.instrs {
                let Instr::Set { dest, op, .. } = i else {
                    continue;
                };
                for reg in op.operands() {
                    if !carries_reg(graph, op, *dest, reg) {
                        continue;
                    }
                    let Some(sources) = views.bindings(reg).cloned() else {
                        continue;
                    };
                    for binding in sources {
                        changed |= views.add(*dest, binding);
                    }
                }
            }
        }
        if !changed {
            return views;
        }
    }
}

/// Pair `(used_before_def, written)` summarizing one block.
///
/// Only reads that occur before a write to the same binding within the block are
/// counted in `used_before_def`.
type Touched = (BTreeSet<BindingId>, BTreeSet<BindingId>);

fn reads_and_writes(block: &Block, views: &RegViews) -> Touched {
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    let read_reg = |reads: &mut BTreeSet<BindingId>,
                    writes: &BTreeSet<BindingId>,
                    reg: Reg| {
        if let Some(sources) = views.bindings(reg) {
            for binding in sources {
                if !writes.contains(binding) {
                    reads.insert(*binding);
                }
            }
        }
    };
    for i in &block.instrs {
        match i {
            Instr::Set { op, .. } => {
                if let Op::Load { binding, .. } = op {
                    if !writes.contains(binding) {
                        reads.insert(*binding);
                    }
                }
                for reg in op.operands() {
                    read_reg(&mut reads, &writes, reg);
                }
            }
            Instr::Store { binding, value, .. } => {
                read_reg(&mut reads, &writes, *value);
                writes.insert(*binding);
            }
            Instr::Drop { .. } => {}
        }
    }
    let end_reg = match &block.end {
        End::Branch { cond, .. } => Some(*cond),
        End::Return(Some(value)) => Some(*value),
        _ => None,
    };
    if let Some(reg) = end_reg
        && let Some(sources) = views.bindings(reg)
    {
        reads.extend(sources.iter().copied());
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

/// Registers read before being defined on some path from each block entry.
pub fn reachable_regs(graph: &Graph) -> Vec<BTreeSet<Reg>> {
    let facts: Vec<(BTreeSet<Reg>, BTreeSet<Reg>)> = graph
        .blocks
        .iter()
        .map(|block| {
            let mut reads = BTreeSet::new();
            let mut writes = BTreeSet::new();
            for i in &block.instrs {
                match i {
                    Instr::Set { dest, op, .. } => {
                        for reg in op.operands() {
                            if !writes.contains(&reg) {
                                reads.insert(reg);
                            }
                        }
                        writes.insert(*dest);
                    }
                    Instr::Store { value, .. } => {
                        if !writes.contains(value) {
                            reads.insert(*value);
                        }
                    }
                    Instr::Drop { .. } => {}
                }
            }
            let end_reg = match &block.end {
                End::Branch { cond, .. } => Some(*cond),
                End::Return(Some(value)) => Some(*value),
                _ => None,
            };
            if let Some(reg) = end_reg
                && !writes.contains(&reg)
            {
                reads.insert(reg);
            }
            (reads, writes)
        })
        .collect();
    let n = graph.blocks.len();
    let mut into: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); n];
    let mut out: Vec<BTreeSet<Reg>> = vec![BTreeSet::new(); n];
    loop {
        let mut changed = false;
        for no in (0..n).rev() {
            let mut after = BTreeSet::new();
            for to in graph.after(BlockId(no as u32)) {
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
            return into;
        }
    }
}

/// Computes binding liveness with the successor edges selected by an analysis.
pub fn reachable_on(
    graph: &Graph,
    successors: impl Fn(BlockId) -> Vec<BlockId>,
) -> Reach {
    let views = reg_views(graph);
    let facts: Vec<Touched> =
        graph.blocks.iter().map(|b| reads_and_writes(b, &views)).collect();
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
            return Reach {
                into,
                out,
                rounds,
                views,
            };
        }
    }
}
