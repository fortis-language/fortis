//! Structural verifier for [`Graph`] IR and graph-level reachability.
//!
//! Validates CFG shape, register SSA/domination, optional type annotations,
//! erasure of generic/effect parameters, `SiteTable` bounds, and post-drop
//! ownership uniqueness.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::contracts::CONTRACT_WORDS;
use crate::{SiteTable, Ty};
use fortis_tree::BindingId;

use crate::ir::{BlockId, End, Graph, Instr, Op, Reg, UNPLACED};

/// Error reported by [`verify_graph`] when a structural invariant fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
    pub block: Option<BlockId>,
    pub instr: Option<usize>,
    pub message: String,
}

impl VerifyError {
    fn at(block: BlockId, instr: Option<usize>, message: impl Into<String>) -> Self {
        Self {
            block: Some(block),
            instr,
            message: message.into(),
        }
    }

    fn global(message: impl Into<String>) -> Self {
        Self {
            block: None,
            instr: None,
            message: message.into(),
        }
    }
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.block, self.instr) {
            (Some(b), Some(i)) => write!(f, "block {}, instr {}: {}", b.0, i, self.message),
            (Some(b), None) => write!(f, "block {}: {}", b.0, self.message),
            _ => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for VerifyError {}

/// A graph that passed backend verification with its site table.
pub struct VerifiedMir<'a> {
    graph: &'a Graph,
    sites: &'a SiteTable,
}

impl<'a> VerifiedMir<'a> {
    pub fn new(graph: &'a Graph, sites: &'a SiteTable) -> Result<Self, VerifyError> {
        verify_graph(graph, None, Some(sites), false)?;
        if graph.reg_types.is_empty() && graph.binding_types.is_empty() {
            check_types_and_erasure(graph, &reachable_blocks(graph))?;
        }
        Ok(Self { graph, sites })
    }

    pub fn graph(&self) -> &'a Graph {
        self.graph
    }

    pub fn sites(&self) -> &'a SiteTable {
        self.sites
    }
}

/// Verifies structural invariants for pre-monomorphization analysis MIR.
/// Always checks CFG, SSA/domination, and site bounds; runs full type/erasure
/// checks when the graph contains no generic type variables.
pub fn verify_graph_analysis(
    graph: &Graph,
    sites: Option<&SiteTable>,
) -> Result<(), VerifyError> {
    if !graph_has_type_vars(graph) {
        return verify_graph(graph, None, sites, false);
    }
    check_cfg(graph)?;
    check_no_proof_names(graph)?;
    let reachable = reachable_blocks(graph);
    check_ssa_and_dom(graph, &reachable)?;
    if let Some(table) = sites {
        check_sites(graph, table)?;
    }
    Ok(())
}

fn graph_has_type_vars(graph: &Graph) -> bool {
    graph.params.iter().any(|(_, _, t)| t.mentions_var(None))
        || graph.result.as_ref().is_some_and(|t| t.mentions_var(None))
        || graph.reg_types.iter().flatten().any(|t| t.mentions_var(None))
        || graph.binding_types.values().any(|t| t.mentions_var(None))
}

/// Verifies structural invariants on `graph`.
///
/// Always checks CFG well-formedness, register SSA/domination, and erasure of
/// `<T>` / `(E)` parameters on function signatures.
/// Also rejects names that exist only in postconditions, which are proved and
/// never executed.
/// When `reg_types` or `binding_types` is non-empty, also checks typing and
/// erasure across registers and bindings.
/// When `sites` is `Some`, checks all site indices in `Op::EmptyMaybe` and
/// `graph.site_ids`.
/// When `post_drop` is `true` and `owning` is `Some`, runs forward ownership
/// dataflow over `{Uninitialized, Live, Dead, Conflict}`.
pub fn verify_graph(
    graph: &Graph,
    owning: Option<&BTreeSet<BindingId>>,
    sites: Option<&SiteTable>,
    post_drop: bool,
) -> Result<(), VerifyError> {
    check_cfg(graph)?;
    check_no_proof_names(graph)?;
    let reachable = reachable_blocks(graph);
    check_ssa_and_dom(graph, &reachable)?;
    check_sig_erasure(graph)?;
    if !graph.reg_types.is_empty() || !graph.binding_types.is_empty() {
        check_types_and_erasure(graph, &reachable)?;
    }
    if let Some(table) = sites {
        check_sites(graph, table)?;
    }
    if post_drop {
        if let Some(owning) = owning {
            check_ownership(graph, &reachable, owning)?;
        }
    }
    Ok(())
}

/// Postconditions leave nothing in MIR: no slot for the result name and no
/// binding of their patterns.
fn check_no_proof_names(graph: &Graph) -> Result<(), VerifyError> {
    let named = graph.blocks.iter().flat_map(|b| &b.instrs).filter_map(
        |instr| match instr {
            Instr::Set { op: Op::Load { binding, .. }, .. }
            | Instr::Store { binding, .. }
            | Instr::Drop { binding, .. } => Some(*binding),
            _ => None,
        },
    );
    let found = named
        .chain(graph.params.iter().map(|(b, _, _)| *b))
        .chain(graph.binding_types.keys().copied())
        .chain(graph.stepped.iter().map(|s| s.binding))
        .find(|b| b.is_proof());
    match found {
        Some(b) => Err(VerifyError::global(format!(
            "binding #{} exists only in `ensures`",
            b.0
        ))),
        None => Ok(()),
    }
}

fn check_cfg(graph: &Graph) -> Result<(), VerifyError> {
    if graph.blocks.is_empty() {
        return Err(VerifyError::global("graph has no blocks"));
    }
    if graph.regions.is_empty() {
        return Err(VerifyError::global("graph has no regions"));
    }
    if graph.regions[0].is_some() {
        return Err(VerifyError::global("root region 0 must have parent None"));
    }
    for (r, parent) in graph.regions.iter().enumerate().skip(1) {
        match parent {
            Some(p) if (p.0 as usize) < r => {}
            Some(p) => {
                return Err(VerifyError::global(format!(
                    "region {r} parent {} must be < {r}",
                    p.0
                )));
            }
            None => {
                return Err(VerifyError::global(format!(
                    "region {r} must have a parent"
                )));
            }
        }
    }
    let block_count = graph.blocks.len();
    let region_count = graph.regions.len();
    for (idx, block) in graph.blocks.iter().enumerate() {
        let bid = BlockId(idx as u32);
        if (block.region.0 as usize) >= region_count {
            return Err(VerifyError::at(
                bid,
                None,
                format!("region {} out of bounds", block.region.0),
            ));
        }
        match &block.end {
            End::Goto(to) => {
                if (to.0 as usize) >= block_count {
                    return Err(VerifyError::at(
                        bid,
                        None,
                        format!("goto target block {} out of bounds", to.0),
                    ));
                }
            }
            End::Branch { then, other, .. } => {
                if (then.0 as usize) >= block_count {
                    return Err(VerifyError::at(
                        bid,
                        None,
                        format!("branch then target block {} out of bounds", then.0),
                    ));
                }
                if (other.0 as usize) >= block_count {
                    return Err(VerifyError::at(
                        bid,
                        None,
                        format!("branch else target block {} out of bounds", other.0),
                    ));
                }
            }
            End::Return(_) | End::Stop => {}
        }
    }
    Ok(())
}

/// Marks blocks reachable from the entry, ignoring targets outside the graph.
pub fn reachable_blocks(graph: &Graph) -> Vec<bool> {
    let mut seen = vec![false; graph.blocks.len()];
    if seen.is_empty() {
        return seen;
    }
    let mut queue = VecDeque::new();
    seen[0] = true;
    queue.push_back(0usize);
    while let Some(b) = queue.pop_front() {
        for succ in graph.after(BlockId(b as u32)) {
            let s = succ.0 as usize;
            if s < seen.len() && !seen[s] {
                seen[s] = true;
                queue.push_back(s);
            }
        }
    }
    seen
}

/// Computes dominator bitsets over reachable blocks (`dom[b]` contains every
/// block that dominates `b`).
fn dominators(graph: &Graph, reachable: &[bool]) -> Vec<Vec<bool>> {
    let n = graph.blocks.len();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (from, block) in graph.blocks.iter().enumerate() {
        if !reachable[from] {
            continue;
        }
        for succ in match &block.end {
            End::Goto(to) => vec![to.0 as usize],
            End::Branch { then, other, .. } => vec![then.0 as usize, other.0 as usize],
            End::Return(_) | End::Stop => Vec::new(),
        } {
            if succ < n && reachable[succ] {
                preds[succ].push(from);
            }
        }
    }
    let mut dom: Vec<Vec<bool>> = (0..n)
        .map(|b| {
            if b == 0 {
                let mut only = vec![false; n];
                only[0] = true;
                only
            } else if reachable[b] {
                reachable.to_vec()
            } else {
                vec![false; n]
            }
        })
        .collect();
    let order = graph.reverse_postorder();
    loop {
        let mut changed = false;
        for b in order.iter().skip(1).map(|b| b.0 as usize) {
            let mut next = reachable.to_vec();
            for &p in &preds[b] {
                for i in 0..n {
                    next[i] &= dom[p][i];
                }
            }
            next[b] = true;
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
        }
        if !changed {
            return dom;
        }
    }
}

fn check_ssa_and_dom(graph: &Graph, reachable: &[bool]) -> Result<(), VerifyError> {
    let mut defs: BTreeMap<Reg, (usize, usize)> = BTreeMap::new();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            if let Instr::Set { dest, .. } = instr {
                if let Some((prev_b, prev_i)) = defs.insert(*dest, (b_idx, i_idx)) {
                    return Err(VerifyError::at(
                        BlockId(b_idx as u32),
                        Some(i_idx),
                        format!(
                            "register r{} defined more than once (previously at block {prev_b}, instr {prev_i})",
                            dest.0
                        ),
                    ));
                }
            }
        }
    }
    let dom = dominators(graph, reachable);
    let check_use = |reg: Reg, b_idx: usize, i_idx: Option<usize>| -> Result<(), VerifyError> {
        let Some(&(def_b, def_i)) = defs.get(&reg) else {
            return Err(VerifyError::at(
                BlockId(b_idx as u32),
                i_idx,
                format!("register r{} used without definition", reg.0),
            ));
        };
        if !reachable[def_b] {
            return Err(VerifyError::at(
                BlockId(b_idx as u32),
                i_idx,
                format!(
                    "register r{} defined in unreachable block {def_b}",
                    reg.0
                ),
            ));
        }
        let ok = if def_b == b_idx {
            i_idx.is_none_or(|cur| def_i < cur)
        } else {
            dom[b_idx][def_b]
        };
        if !ok {
            return Err(VerifyError::at(
                BlockId(b_idx as u32),
                i_idx,
                format!(
                    "definition of r{} (block {def_b}, instr {def_i}) does not dominate use",
                    reg.0
                ),
            ));
        }
        Ok(())
    };

    for (b_idx, block) in graph.blocks.iter().enumerate() {
        if !reachable[b_idx] {
            continue;
        }
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            match instr {
                Instr::Set { op, .. } => {
                    for r in op.operands() {
                        check_use(r, b_idx, Some(i_idx))?;
                    }
                }
                Instr::Store { value, .. } => {
                    check_use(*value, b_idx, Some(i_idx))?;
                }
                Instr::Drop { .. } => {}
            }
        }
        match &block.end {
            End::Branch { cond, .. } => check_use(*cond, b_idx, None)?,
            End::Return(Some(r)) => check_use(*r, b_idx, None)?,
            End::Goto(_) | End::Return(None) | End::Stop => {}
        }
    }
    Ok(())
}

fn has_trace_vars(ty: &Ty) -> bool {
    match ty {
        Ty::Fn(sig) => {
            sig.has_trace_vars()
                || sig.params.iter().any(has_trace_vars)
                || sig.result.as_deref().is_some_and(has_trace_vars)
        }
        Ty::Optional(t, faults) => {
            has_trace_vars(t) || faults.types().any(has_trace_vars)
        }
        Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t) => has_trace_vars(t),
        Ty::Map(k, v, _) => has_trace_vars(k) || has_trace_vars(v),
        Ty::Data(_, args) => args.iter().any(has_trace_vars),
        _ => false,
    }
}

fn check_erased(ty: &Ty, where_desc: &str) -> Result<(), VerifyError> {
    if ty.mentions_var(None) || has_trace_vars(ty) {
        return Err(VerifyError::global(format!(
            "unerased type/effect parameter in {where_desc}: {}",
            ty.name()
        )));
    }
    Ok(())
}

fn check_sig_erasure(graph: &Graph) -> Result<(), VerifyError> {
    for (_, name, ty) in &graph.params {
        check_erased(ty, &format!("param `{name}`"))?;
    }
    if let Some(res) = &graph.result {
        check_erased(res, "return type")?;
    }
    Ok(())
}

fn ty_compat(actual: &Ty, expected: &Ty) -> bool {
    if actual == expected {
        return true;
    }
    match (actual, expected) {
        // A place for a function without captured state never frees one.
        (Ty::Fn(a), Ty::Fn(b)) => {
            a.params == b.params
                && a.result == b.result
                && (b.may_capture() || !a.may_capture())
        }
        (Ty::Str, Ty::Ref(inner)) if matches!(inner.as_ref(), Ty::Str) => true,
        _ => false,
    }
}

/// Whether the types differ only in the contract of a function, or of the function
/// inside an optional, and `actual` has every contract word `expected` asks for.
/// Both have the same machine form.
pub(crate) fn recontracts(actual: &Ty, expected: &Ty) -> bool {
    actual != expected
        && match (actual, expected) {
            (Ty::Fn(a), Ty::Fn(b)) => {
                a.params == b.params
                    && a.result == b.result
                    && CONTRACT_WORDS.iter().all(|(word, _)| !b.has(word) || a.has(word))
                    && (b.may_capture() || !a.may_capture())
            }
            (Ty::Optional(a, from), Ty::Optional(b, to)) => from == to && recontracts(a, b),
            _ => false,
        }
}

fn check_types_and_erasure(graph: &Graph, reachable: &[bool]) -> Result<(), VerifyError> {
    for (idx, ty) in graph.reg_types.iter().enumerate() {
        if let Some(ty) = ty {
            check_erased(ty, &format!("register r{idx}"))?;
        }
    }
    for (b, ty) in &graph.binding_types {
        check_erased(ty, &format!("binding #{}", b.0))?;
    }

    let reg_ty = |r: Reg| -> Option<&Ty> {
        graph.reg_types.get(r.0 as usize).and_then(Option::as_ref)
    };

    for (b_idx, block) in graph.blocks.iter().enumerate() {
        if !reachable[b_idx] {
            continue;
        }
        let bid = BlockId(b_idx as u32);
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            match instr {
                Instr::Set { dest, op, .. } => {
                    let Some(dt) = reg_ty(*dest) else {
                        return Err(VerifyError::at(
                            bid,
                            Some(i_idx),
                            format!("register r{} has no type", dest.0),
                        ));
                    };
                    match op {
                        Op::Assert(v) => {
                            if reg_ty(*v) != Some(&Ty::Bool) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("assert operand r{} must be bool", v.0),
                                ));
                            }
                        }
                        Op::Require(v) => {
                            if reg_ty(*v) != Some(&Ty::Bool) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("require operand r{} must be bool", v.0),
                                ));
                            }
                        }
                        Op::Present(v) => {
                            let is_opt = matches!(
                                reg_ty(*v),
                                Some(Ty::Optional(..))
                            ) || matches!(
                                reg_ty(*v),
                                Some(Ty::Ref(inner) | Ty::MutRef(inner))
                                    if matches!(inner.as_ref(), Ty::Optional(..))
                            );
                            if !is_opt {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("present operand r{} must be optional", v.0),
                                ));
                            }
                            if dt != &Ty::Bool {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("present result r{} must be bool", dest.0),
                                ));
                            }
                        }
                        Op::Inside(v) => {
                            let (expected, copy) = match reg_ty(*v) {
                                Some(Ty::Optional(inner, _)) => (inner.as_ref().clone(), None),
                                Some(Ty::Ref(r)) => match r.as_ref() {
                                    Ty::Optional(inner, _) => (
                                        Ty::Ref(inner.clone()),
                                        Some(inner.as_ref().clone()),
                                    ),
                                    _ => {
                                        return Err(VerifyError::at(
                                            bid,
                                            Some(i_idx),
                                            format!("inside operand r{} must be optional", v.0),
                                        ));
                                    }
                                },
                                Some(Ty::MutRef(r)) => match r.as_ref() {
                                    Ty::Optional(inner, _) => (
                                        Ty::MutRef(inner.clone()),
                                        Some(inner.as_ref().clone()),
                                    ),
                                    _ => {
                                        return Err(VerifyError::at(
                                            bid,
                                            Some(i_idx),
                                            format!("inside operand r{} must be optional", v.0),
                                        ));
                                    }
                                },
                                _ => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!("inside operand r{} must be optional", v.0),
                                    ));
                                }
                            };
                            if dt != &expected && copy.as_ref() != Some(dt) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "inside result r{} has type {}, expected {}",
                                        dest.0,
                                        dt.name(),
                                        expected.name()
                                    ),
                                ));
                            }
                        }
                        Op::WrapMaybe { value } => {
                            let Some(vt) = reg_ty(*value) else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("wrap operand r{} has no type", value.0),
                                ));
                            };
                            match dt {
                                Ty::Optional(inner, _) if inner.as_ref() == vt => {}
                                _ => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!(
                                            "wrap result r{} has type {}, expected ~{}",
                                            dest.0,
                                            dt.name(),
                                            vt.name()
                                        ),
                                    ));
                                }
                            }
                        }
                        Op::EmptyMaybe { .. } => {
                            if !matches!(
                                dt,
                                Ty::Optional(_, faults) if faults.has_unnamed()
                            ) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "empty result r{} has type {}, expected optional with `~`",
                                        dest.0,
                                        dt.name()
                                    ),
                                ));
                            }
                        }
                        Op::Fault { value, cause, site } => {
                            let Some(vt) = reg_ty(*value) else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("fault value r{} has no type", value.0),
                                ));
                            };
                            let Ty::Optional(_, faults) = dt else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "fault result r{} has type {}, expected optional",
                                        dest.0,
                                        dt.name()
                                    ),
                                ));
                            };
                            if !faults.types().any(|atom| atom == vt) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "fault result r{} ({}) has no fault {}",
                                        dest.0,
                                        dt.name(),
                                        vt.name()
                                    ),
                                ));
                            }
                            if let Some(cause) = cause {
                                if reg_ty(*cause) != Some(&Ty::Cause) {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!("fault cause r{} must be Cause", cause.0),
                                    ));
                                }
                            } else if *site == UNPLACED {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("fault r{} has no site", dest.0),
                                ));
                            }
                        }
                        Op::IsFault { value, fault } => {
                            let inner = match reg_ty(*value) {
                                Some(Ty::Optional(_, faults)) => faults,
                                Some(Ty::Ref(r) | Ty::MutRef(r)) => match r.as_ref() {
                                    Ty::Optional(_, faults) => faults,
                                    _ => {
                                        return Err(VerifyError::at(
                                            bid,
                                            Some(i_idx),
                                            format!("isfault operand r{} must be optional", value.0),
                                        ));
                                    }
                                },
                                _ => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!("isfault operand r{} must be optional", value.0),
                                    ));
                                }
                            };
                            match fault {
                                Some(key) if !inner.types().any(|atom| atom.key() == *key) => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!("isfault asks for absent fault `{key}`"),
                                    ));
                                }
                                None if !inner.has_unnamed() => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        "isfault asks for unnamed absence in a named-only set",
                                    ));
                                }
                                _ => {}
                            }
                            if dt != &Ty::Bool {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("isfault result r{} must be bool", dest.0),
                                ));
                            }
                        }
                        Op::FaultPart { value, fault } => {
                            let (inner, wrapped) = match reg_ty(*value) {
                                Some(Ty::Optional(inner, faults)) => {
                                    (inner, (faults, None))
                                }
                                Some(Ty::Ref(r)) => match r.as_ref() {
                                    Ty::Optional(inner, faults) => {
                                        (inner, (faults, Some(Ty::Ref(Box::new(Ty::Unit)))))
                                    }
                                    _ => {
                                        return Err(VerifyError::at(
                                            bid,
                                            Some(i_idx),
                                            format!("fault part operand r{} must be optional", value.0),
                                        ));
                                    }
                                },
                                Some(Ty::MutRef(r)) => match r.as_ref() {
                                    Ty::Optional(inner, faults) => {
                                        (inner, (faults, Some(Ty::MutRef(Box::new(Ty::Unit)))))
                                    }
                                    _ => {
                                        return Err(VerifyError::at(
                                            bid,
                                            Some(i_idx),
                                            format!("fault part operand r{} must be optional", value.0),
                                        ));
                                    }
                                },
                                _ => {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!("fault part operand r{} must be optional", value.0),
                                    ));
                                }
                            };
                            let _ = inner;
                            let (faults, wrapper) = wrapped;
                            let Some(atom) = faults.types().find(|atom| atom.key() == *fault) else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("fault part asks for absent fault `{fault}`"),
                                ));
                            };
                            let (expected, copy) = match wrapper {
                                None => (atom.clone(), None),
                                Some(Ty::Ref(_)) => (
                                    Ty::Ref(Box::new(atom.clone())),
                                    Some(atom.clone()),
                                ),
                                Some(_) => (
                                    Ty::MutRef(Box::new(atom.clone())),
                                    Some(atom.clone()),
                                ),
                            };
                            if dt != &expected && copy.as_ref() != Some(dt) {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "fault part result r{} has type {}, expected {}",
                                        dest.0,
                                        dt.name(),
                                        expected.name()
                                    ),
                                ));
                            }
                        }
                        Op::Widen { value }
                            if matches!(
                                reg_ty(*value),
                                Some(Ty::Ref(t) | Ty::MutRef(t))
                                    if **t == *dt && matches!(dt, Ty::Optional(..))
                            ) => {}
                        Op::Widen { value } => {
                            let Some(Ty::Optional(vinner, from)) = reg_ty(*value) else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("widen operand r{} must be optional", value.0),
                                ));
                            };
                            let Ty::Optional(dinner, to) = dt else {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "widen result r{} has type {}, expected optional",
                                        dest.0,
                                        dt.name()
                                    ),
                                ));
                            };
                            let vt = reg_ty(*value);
                            if (vinner != dinner || !from.is_subset_of(to) || from == to)
                                && !vt.is_some_and(|vt| recontracts(vt, dt))
                            {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "widen result r{} ({}) is not a strict subset step of {}",
                                        dest.0,
                                        dt.name(),
                                        reg_ty(*value).map(Ty::name).unwrap_or_default()
                                    ),
                                ));
                            }
                        }
                        Op::Load { binding, .. } => {
                            if let Some(bt) = graph.binding_types.get(binding) {
                                // The type of the read decides whether the binding
                                // is emptied, the type of the binding whether it frees.
                                let owners_differ = matches!(
                                    (dt, bt),
                                    (Ty::Fn(a), Ty::Fn(b)) if a.may_capture() != b.may_capture()
                                );
                                if owners_differ || !ty_compat(dt, bt) {
                                    return Err(VerifyError::at(
                                        bid,
                                        Some(i_idx),
                                        format!(
                                            "load r{} from #{} has type {}, binding has {}",
                                            dest.0,
                                            binding.0,
                                            dt.name(),
                                            bt.name()
                                        ),
                                    ));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Instr::Store { binding, value, .. } => {
                    if let (Some(bt), Some(vt)) =
                        (graph.binding_types.get(binding), reg_ty(*value))
                    {
                        if !ty_compat(vt, bt) {
                            return Err(VerifyError::at(
                                bid,
                                Some(i_idx),
                                format!(
                                    "store r{} ({}) into #{} ({}) mismatches type",
                                    value.0,
                                    vt.name(),
                                    binding.0,
                                    bt.name()
                                ),
                            ));
                        }
                    }
                }
                Instr::Drop { .. } => {}
            }
        }
        match &block.end {
            End::Branch { cond, .. } => {
                if reg_ty(*cond) != Some(&Ty::Bool) {
                    return Err(VerifyError::at(
                        bid,
                        None,
                        format!("branch condition r{} must be bool", cond.0),
                    ));
                }
            }
            End::Return(Some(r)) => {
                if let (Some(rt), Some(vt)) = (&graph.result, reg_ty(*r)) {
                    if !ty_compat(vt, rt) {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!(
                                "return r{} has type {}, expected {}",
                                r.0,
                                vt.name(),
                                rt.name()
                            ),
                        ));
                    }
                }
            }
            End::Return(None) => {
                if let Some(rt) = &graph.result {
                    if rt != &Ty::Unit {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!("bare return in function returning {}", rt.name()),
                        ));
                    }
                }
            }
            End::Goto(_) | End::Stop => {}
        }
    }
    Ok(())
}

fn check_sites(graph: &Graph, table: &SiteTable) -> Result<(), VerifyError> {
    let len = table.entries().len();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            if let Instr::Set {
                op: Op::EmptyMaybe { site } | Op::Fault { site, .. },
                ..
            } = instr
            {
                if *site != UNPLACED && (*site as usize) >= len {
                    return Err(VerifyError::at(
                        BlockId(b_idx as u32),
                        Some(i_idx),
                        format!("site index {site} out of bounds (len {len})"),
                    ));
                }
            }
        }
    }
    for (&(b, i), &site) in &graph.site_ids {
        let Some(block) = graph.blocks.get(b as usize) else {
            return Err(VerifyError::global(format!(
                "site_ids references missing block {b}"
            )));
        };
        if i >= block.instrs.len() {
            return Err(VerifyError::at(
                BlockId(b),
                Some(i),
                "site_ids instruction index out of bounds",
            ));
        }
        if site != UNPLACED && (site as usize) >= len {
            return Err(VerifyError::at(
                BlockId(b),
                Some(i),
                format!("site_ids entry {site} out of bounds (len {len})"),
            ));
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OwnState {
    Uninitialized,
    Live,
    Dead,
    Conflict,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LoadOrigin {
    Fresh(BindingId),
    Dropped(BindingId),
    Overwritten(BindingId),
    Conflict,
}

fn join_own(a: OwnState, b: OwnState) -> OwnState {
    match (a, b) {
        (x, y) if x == y => x,
        (OwnState::Uninitialized, OwnState::Dead)
        | (OwnState::Dead, OwnState::Uninitialized) => OwnState::Dead,
        _ => OwnState::Conflict,
    }
}

fn join_origin(a: LoadOrigin, b: LoadOrigin) -> LoadOrigin {
    if a == b {
        a
    } else {
        LoadOrigin::Conflict
    }
}

fn carries_view(
    graph: &Graph,
    op: &Op,
    dest: Reg,
    has_origin: impl Fn(Reg) -> bool,
) -> bool {
    let result = graph
        .reg_types
        .get(dest.0 as usize)
        .and_then(Option::as_ref)
        .is_some_and(|t| {
            matches!(t, Ty::Optional(..) | Ty::Data(..) | Ty::Enum(_))
        });
    if !result {
        return false;
    }
    let reference = |r: &Reg| {
        has_origin(*r)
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

fn check_ownership(
    graph: &Graph,
    reachable: &[bool],
    owning: &BTreeSet<BindingId>,
) -> Result<(), VerifyError> {
    if owning.is_empty() {
        return Ok(());
    }
    let bindings: Vec<BindingId> = owning.iter().copied().collect();
    let idx_of: BTreeMap<BindingId, usize> = bindings
        .iter()
        .enumerate()
        .map(|(i, b)| (*b, i))
        .collect();
    let n_blocks = graph.blocks.len();
    let n_bind = bindings.len();

    let mut entry = vec![OwnState::Uninitialized; n_bind];
    for (bid, _, _) in &graph.params {
        if let Some(&slot) = idx_of.get(bid) {
            entry[slot] = OwnState::Live;
        }
    }

    type Fact = (Vec<OwnState>, BTreeMap<Reg, LoadOrigin>);
    let mut into: Vec<Option<Fact>> = vec![None; n_blocks];
    into[0] = Some((entry, BTreeMap::new()));
    let mut work = VecDeque::from([0usize]);

    while let Some(b_idx) = work.pop_front() {
        if !reachable[b_idx] {
            continue;
        }
        let Some((mut state, mut origins)) = into[b_idx].clone() else {
            continue;
        };
        let bid = BlockId(b_idx as u32);
        let block = &graph.blocks[b_idx];
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            match instr {
                Instr::Store { binding, .. } => {
                    if let Some(&slot) = idx_of.get(binding) {
                        if state[slot] == OwnState::Conflict {
                            return Err(VerifyError::at(
                                bid,
                                Some(i_idx),
                                format!(
                                    "conflicting ownership state before store to binding #{}",
                                    binding.0
                                ),
                            ));
                        }
                        state[slot] = OwnState::Live;
                        for origin in origins.values_mut() {
                            if *origin == LoadOrigin::Fresh(*binding) {
                                *origin = LoadOrigin::Overwritten(*binding);
                            }
                        }
                    }
                }
                Instr::Set {
                    dest,
                    op: Op::Load { binding, .. },
                    ..
                } => {
                    if let Some(&slot) = idx_of.get(binding) {
                        match state[slot] {
                            OwnState::Dead => {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("use after drop of binding #{}", binding.0),
                                ));
                            }
                            OwnState::Conflict => {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "conflicting ownership state before load of binding #{}",
                                        binding.0
                                    ),
                                ));
                            }
                            OwnState::Uninitialized | OwnState::Live => {
                                origins.insert(*dest, LoadOrigin::Fresh(*binding));
                            }
                        }
                    }
                }
                Instr::Drop { binding, .. } => {
                    if let Some(&slot) = idx_of.get(binding) {
                        match state[slot] {
                            OwnState::Uninitialized => {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "drop of uninitialized binding #{}",
                                        binding.0
                                    ),
                                ));
                            }
                            OwnState::Dead => {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!("double drop of binding #{}", binding.0),
                                ));
                            }
                            OwnState::Conflict => {
                                return Err(VerifyError::at(
                                    bid,
                                    Some(i_idx),
                                    format!(
                                        "conflicting ownership state before drop of binding #{}",
                                        binding.0
                                    ),
                                ));
                            }
                            OwnState::Live => {
                                state[slot] = OwnState::Dead;
                                for origin in origins.values_mut() {
                                    if *origin == LoadOrigin::Fresh(*binding) {
                                        *origin = LoadOrigin::Dropped(*binding);
                                    }
                                }
                            }
                        }
                    }
                }
                Instr::Set { dest, op, .. } => {
                    let operands = op.operands();
                    let origins_of: Vec<LoadOrigin> = operands
                        .iter()
                        .filter_map(|r| origins.get(r).copied())
                        .collect();
                    let propagates = match op {
                        Op::Inside(_)
                        | Op::FaultPart { .. }
                        | Op::Widen { .. }
                        | Op::Fault { .. }
                        | Op::Field { .. }
                        | Op::Index { .. }
                        | Op::Next { .. }
                        | Op::Unary { op: fortis_tree::UnOp::Deref, .. } => true,
                        Op::MethodCall { name, .. }
                            if matches!(name.as_str(), "ref" | "mut_ref") =>
                        {
                            true
                        }
                        Op::Record { .. } | Op::Variant { .. } | Op::Call { .. } => {
                            carries_view(graph, op, *dest, |r| origins.contains_key(&r))
                        }
                        _ => false,
                    };
                    if propagates
                        && let Some((first, rest)) = origins_of.split_first()
                    {
                        let mut combined = *first;
                        for other in rest {
                            combined = join_origin(combined, *other);
                        }
                        origins.insert(*dest, combined);
                    }
                }
            }
        }
        match &block.end {
            End::Return(ret) => {
                let returned = match ret {
                    Some(r) => match origins.get(r).copied() {
                        Some(LoadOrigin::Dropped(b)) => {
                            return Err(VerifyError::at(
                                bid,
                                None,
                                format!("return after drop of binding #{}", b.0),
                            ));
                        }
                        Some(LoadOrigin::Conflict) => {
                            return Err(VerifyError::at(
                                bid,
                                None,
                                format!(
                                    "conflicting ownership origin for returned register r{}",
                                    r.0
                                ),
                            ));
                        }
                        Some(LoadOrigin::Fresh(b)) => {
                            if state[idx_of[&b]] == OwnState::Dead {
                                return Err(VerifyError::at(
                                    bid,
                                    None,
                                    format!("return after drop of binding #{}", b.0),
                                ));
                            }
                            Some(b)
                        }
                        Some(LoadOrigin::Overwritten(b)) => {
                            return Err(VerifyError::at(
                                bid,
                                None,
                                format!("return after overwrite of binding #{}", b.0),
                            ));
                        }
                        None => None,
                    },
                    None => None,
                };
                for (slot, &s) in state.iter().enumerate() {
                    let b = bindings[slot];
                    if s == OwnState::Live && returned != Some(b) {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!("ownership leak of binding #{} at return", b.0),
                        ));
                    }
                    if s == OwnState::Conflict {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!(
                                "conflicting ownership state of binding #{} at return",
                                b.0
                            ),
                        ));
                    }
                }
            }
            End::Stop => {
                for (slot, &s) in state.iter().enumerate() {
                    let b = bindings[slot];
                    if s == OwnState::Live {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!("ownership leak of binding #{} at stop", b.0),
                        ));
                    }
                    if s == OwnState::Conflict {
                        return Err(VerifyError::at(
                            bid,
                            None,
                            format!(
                                "conflicting ownership state of binding #{} at stop",
                                b.0
                            ),
                        ));
                    }
                }
            }
            End::Goto(_) | End::Branch { .. } => {
                for succ in graph.after(bid) {
                    let s_idx = succ.0 as usize;
                    let changed = match &mut into[s_idx] {
                        None => {
                            into[s_idx] = Some((state.clone(), origins.clone()));
                            true
                        }
                        Some((existing_state, existing_origins)) => {
                            let mut any = false;
                            for (dst, &src) in existing_state.iter_mut().zip(&state) {
                                let next = join_own(*dst, src);
                                if next != *dst {
                                    *dst = next;
                                    any = true;
                                }
                            }
                            for (reg, &src_origin) in &origins {
                                match existing_origins.get_mut(reg) {
                                    Some(dst_origin) => {
                                        let next = join_origin(*dst_origin, src_origin);
                                        if next != *dst_origin {
                                            *dst_origin = next;
                                            any = true;
                                        }
                                    }
                                    None => {
                                        existing_origins.insert(*reg, src_origin);
                                        any = true;
                                    }
                                }
                            }
                            any
                        }
                    };
                    if changed {
                        work.push_back(s_idx);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Finds the first non-runtime function without a body reachable from `entry`.
///
/// Walks `Op::Call`, `Op::FnValue`, and any extra callee resolved by
/// `extra_callee(caller, dest_reg, op)` (such as `Op::Message` handlers,
/// resolved methods, or constructors) across reachable [`Graph`]s.
/// Calls to standard primitives and built-in constructors are skipped
/// because codegen lowers them directly.
pub fn bodiless_from<'a>(
    entry: &str,
    graph_of: impl Fn(&str) -> Option<&'a Graph>,
    extra_callee: impl Fn(&str, u32, &Op) -> Option<String>,
    runtime: &[&str],
) -> Option<String> {
    let mut seen: BTreeSet<String> = BTreeSet::from([entry.to_string()]);
    let mut todo: Vec<String> = vec![entry.to_string()];
    while let Some(caller) = todo.pop() {
        let Some(graph) = graph_of(&caller) else {
            continue;
        };
        for block in &graph.blocks {
            for instr in &block.instrs {
                let Instr::Set { dest, op, .. } = instr else {
                    continue;
                };
                let callee = match op {
                    Op::Call { callee, args } => {
                        if crate::builtin_constructor(callee, Some(args.len()))
                            || crate::primitive(callee).is_some()
                        {
                            None
                        } else {
                            Some(callee.clone())
                        }
                    }
                    Op::FnValue { name, .. } => Some(name.clone()),
                    other => extra_callee(&caller, dest.0, other),
                };
                let Some(name) = callee else {
                    continue;
                };
                if !seen.insert(name.clone()) {
                    continue;
                }
                if graph_of(&name).is_some() {
                    todo.push(name);
                } else if !runtime.contains(&name.as_str()) {
                    return Some(name);
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod empty_maybe_tests {
    use super::*;
    use crate::ir::{Block, End, RegionId};
    use crate::{FaultAtom, Faults, IntWidth};
    use fortis_diagnostics::Span;

    fn graph_with_empty(ty: Ty) -> Graph {
        Graph {
            kind: "function",
            name: "test".into(),
            blocks: vec![Block {
                instrs: vec![Instr::Set {
                    dest: Reg(0),
                    op: Op::EmptyMaybe { site: UNPLACED },
                    span: Span::new(0, 0, 0),
                }],
                end: End::Return(None),
                region: RegionId(0),
            }],
            regions: vec![None],
            stepped: vec![],
            minted_from: 0,
            condition_calls: Default::default(),
            params: vec![],
            result: None,
            reg_types: vec![Some(ty)],
            binding_types: BTreeMap::new(),
            site_ids: BTreeMap::new(),
        }
    }

    #[test]
    fn empty_maybe_requires_unnamed_fault_in_result_type() {
        let int = Ty::Int(IntWidth { bits: 64, signed: true });
        let card = FaultAtom::Type(Ty::Enum("Card".into()));
        let check = |ty| verify_graph(&graph_with_empty(ty), None, None, false);
        assert!(check(Ty::optional(int.clone())).is_ok());
        assert!(check(Ty::Optional(
            Box::new(int.clone()),
            Faults::from_atoms([card.clone(), FaultAtom::Unnamed]),
        ))
        .is_ok());
        assert!(check(Ty::Optional(
            Box::new(int.clone()),
            Faults::from_atoms([card]),
        ))
        .is_err());
        assert!(check(Ty::Optional(Box::new(int), Faults::empty())).is_err());
    }
}

#[cfg(test)]
mod named_fault_verify_tests {
    use super::*;
    use crate::ir::{Block, End, RegionId};
    use crate::{ContractSpec, FaultAtom, Faults, FnType, IntWidth};
    use fortis_diagnostics::Span;
    use fortis_trap::Reason;

    fn int() -> Ty {
        Ty::Int(IntWidth { bits: 64, signed: true })
    }

    fn fault_ty(name: &str) -> Ty {
        Ty::Data(name.to_string(), Vec::new())
    }

    fn atom(name: &str) -> FaultAtom {
        FaultAtom::Type(fault_ty(name))
    }

    fn opt(inner: Ty, atoms: impl IntoIterator<Item = FaultAtom>) -> Ty {
        Ty::Optional(Box::new(inner), Faults::from_atoms(atoms))
    }

    fn set(dest: u32, op: Op) -> Instr {
        Instr::Set {
            dest: Reg(dest),
            op,
            span: Span::new(0, 0, 0),
        }
    }

    fn graph(instrs: Vec<Instr>, types: Vec<Option<Ty>>) -> Graph {
        Graph {
            kind: "function",
            name: "test".into(),
            blocks: vec![Block {
                instrs,
                end: End::Stop,
                region: RegionId(0),
            }],
            regions: vec![None],
            stepped: vec![],
            minted_from: 0,
            condition_calls: Default::default(),
            params: vec![],
            result: None,
            reg_types: types,
            binding_types: BTreeMap::new(),
            site_ids: BTreeMap::new(),
        }
    }

    fn check(g: &Graph) -> Result<(), VerifyError> {
        verify_graph(g, None, None, false)
    }

    #[test]
    fn fault_operator_checks_result_value_cause_and_site() {
        let t = opt(int(), [atom("A")]);
        let valid = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(t.clone())],
        );
        assert!(check(&valid).is_ok());

        let wrong_result = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(int())],
        );
        assert!(check(&wrong_result).is_err());

        let missing_atom = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(opt(int(), [atom("B")]))],
        );
        assert!(check(&missing_atom).is_err());

        let bad_cause = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(1, Op::Const("0".into())),
                set(
                    2,
                    Op::Fault {
                        value: Reg(0),
                        cause: Some(Reg(1)),
                        site: UNPLACED,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(int()), Some(t.clone())],
        );
        assert!(check(&bad_cause).is_err());

        let good_cause = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(1, Op::Const("0".into())),
                set(
                    2,
                    Op::Fault {
                        value: Reg(0),
                        cause: Some(Reg(1)),
                        site: UNPLACED,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(Ty::Cause), Some(t.clone())],
        );
        assert!(check(&good_cause).is_ok());

        let unplaced = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: UNPLACED,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(t.clone())],
        );
        assert!(check(&unplaced).is_err());

        let mut table = SiteTable::default();
        table.note(Span::new(0, 0, 0), Reason::Rejected);
        let in_bounds = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(t.clone())],
        );
        assert!(verify_graph(&in_bounds, None, Some(&table), false).is_ok());
        let out_of_bounds = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 1,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(t)],
        );
        assert!(verify_graph(&out_of_bounds, None, Some(&table), false).is_err());
    }

    #[test]
    fn is_fault_checks_operand_atom_unnamed_and_result() {
        let named = opt(int(), [atom("A")]);
        let mixed = opt(int(), [atom("A"), FaultAtom::Unnamed]);
        let valid = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::IsFault {
                        value: Reg(1),
                        fault: Some("A".into()),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named.clone()), Some(Ty::Bool)],
        );
        assert!(check(&valid).is_ok());

        let via_ref = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::Unary {
                        op: fortis_tree::UnOp::Addr,
                        value: Reg(1),
                    },
                ),
                set(
                    3,
                    Op::IsFault {
                        value: Reg(2),
                        fault: Some("A".into()),
                    },
                ),
            ],
            vec![
                Some(fault_ty("A")),
                Some(named.clone()),
                Some(Ty::Ref(Box::new(named.clone()))),
                Some(Ty::Bool),
            ],
        );
        assert!(check(&via_ref).is_ok());

        let missing_atom = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::IsFault {
                        value: Reg(1),
                        fault: Some("B".into()),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named.clone()), Some(Ty::Bool)],
        );
        assert!(check(&missing_atom).is_err());

        let no_unnamed = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::IsFault {
                        value: Reg(1),
                        fault: None,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named), Some(Ty::Bool)],
        );
        assert!(check(&no_unnamed).is_err());

        let with_unnamed = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::IsFault {
                        value: Reg(1),
                        fault: None,
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(mixed), Some(Ty::Bool)],
        );
        assert!(check(&with_unnamed).is_ok());

        let non_optional = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::IsFault {
                        value: Reg(0),
                        fault: Some("A".into()),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(Ty::Bool)],
        );
        assert!(check(&non_optional).is_err());

        let wrong_result = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::IsFault {
                        value: Reg(1),
                        fault: Some("A".into()),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(opt(int(), [atom("A")])), Some(int())],
        );
        assert!(check(&wrong_result).is_err());
    }

    #[test]
    fn fault_part_checks_operand_atom_and_result_type() {
        let named = opt(int(), [atom("A")]);
        let valid = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::FaultPart {
                        value: Reg(1),
                        fault: "A".into(),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named.clone()), Some(fault_ty("A"))],
        );
        assert!(check(&valid).is_ok());

        let absent = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::FaultPart {
                        value: Reg(1),
                        fault: "B".into(),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named.clone()), Some(fault_ty("B"))],
        );
        assert!(check(&absent).is_err());

        let wrong_type = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::FaultPart {
                        value: Reg(1),
                        fault: "A".into(),
                    },
                ),
            ],
            vec![Some(fault_ty("A")), Some(named.clone()), Some(int())],
        );
        assert!(check(&wrong_type).is_err());

        let via_ref = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(
                    2,
                    Op::Unary {
                        op: fortis_tree::UnOp::Addr,
                        value: Reg(1),
                    },
                ),
                set(
                    3,
                    Op::FaultPart {
                        value: Reg(2),
                        fault: "A".into(),
                    },
                ),
            ],
            vec![
                Some(fault_ty("A")),
                Some(named.clone()),
                Some(Ty::Ref(Box::new(named))),
                Some(Ty::Ref(Box::new(fault_ty("A")))),
            ],
        );
        assert!(check(&via_ref).is_ok());
    }

    #[test]
    fn a_function_read_agrees_with_its_place_about_captured_state() {
        let function = |words: &[&'static str]| {
            Ty::Fn(FnType::new(
                Vec::new(),
                None,
                ContractSpec::from_words(words.iter().copied()),
            ))
        };
        let (plain, holds) = (function(&["no_capture"]), function(&[]));
        let passes = |stored: &Ty, place: &Ty, read: &Ty| {
            let mut graph = graph(
                vec![
                    set(0, Op::FnValue { name: "f".into(), captured: Vec::new() }),
                    Instr::Store {
                        binding: BindingId(0),
                        name: "f".into(),
                        value: Reg(0),
                        span: Span::new(0, 0, 0),
                    },
                    set(1, Op::Load { binding: BindingId(0), name: "f".into() }),
                ],
                vec![Some(stored.clone()), Some(read.clone())],
            );
            graph.binding_types.insert(BindingId(0), place.clone());
            check(&graph).is_ok()
        };
        assert!(passes(&plain, &plain, &plain));
        assert!(passes(&plain, &holds, &holds));
        assert!(!passes(&holds, &plain, &plain));
        assert!(!passes(&plain, &plain, &holds));
        assert!(!passes(&plain, &holds, &plain));
    }

    #[test]
    fn widen_requires_the_same_value_and_a_strict_subset_of_faults() {
        let from = opt(int(), [atom("A")]);
        let to = opt(int(), [atom("A"), atom("B")]);
        let valid = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(2, Op::Widen { value: Reg(1) }),
            ],
            vec![Some(fault_ty("A")), Some(from.clone()), Some(to.clone())],
        );
        assert!(check(&valid).is_ok());

        let equal = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(2, Op::Widen { value: Reg(1) }),
            ],
            vec![Some(fault_ty("A")), Some(from.clone()), Some(from.clone())],
        );
        assert!(check(&equal).is_err());

        let function = |words: &[&'static str], result: Ty| {
            opt(
                Ty::Fn(FnType::new(
                    Vec::new(),
                    Some(Box::new(result)),
                    ContractSpec::from_words(words.iter().copied()),
                )),
                [atom("A")],
            )
        };
        let widened = |from: Ty, to: Ty| {
            check(&graph(
                vec![
                    set(0, Op::Const("1".into())),
                    set(1, Op::Fault { value: Reg(0), cause: None, site: 0 }),
                    set(2, Op::Widen { value: Reg(1) }),
                ],
                vec![Some(fault_ty("A")), Some(from), Some(to)],
            ))
        };
        let apart = function(&["no_capture"], int());
        assert!(widened(apart.clone(), function(&[], int())).is_ok());
        assert!(widened(apart.clone(), apart.clone()).is_err());
        assert!(widened(function(&[], int()), apart.clone()).is_err());
        assert!(widened(apart, function(&[], Ty::Bool)).is_err());

        let shrinking = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(2, Op::Widen { value: Reg(1) }),
            ],
            vec![
                Some(fault_ty("A")),
                Some(opt(int(), [atom("A"), atom("B")])),
                Some(from.clone()),
            ],
        );
        assert!(check(&shrinking).is_err());

        let other_inner = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(
                    1,
                    Op::Fault {
                        value: Reg(0),
                        cause: None,
                        site: 0,
                    },
                ),
                set(2, Op::Widen { value: Reg(1) }),
            ],
            vec![
                Some(fault_ty("A")),
                Some(opt(int(), [atom("A")])),
                Some(opt(Ty::Bool, [atom("A"), atom("B")])),
            ],
        );
        assert!(check(&other_inner).is_err());

        let non_optional = graph(
            vec![
                set(0, Op::Const("1".into())),
                set(1, Op::Widen { value: Reg(0) }),
            ],
            vec![Some(fault_ty("A")), Some(to)],
        );
        assert!(check(&non_optional).is_err());
    }
}
