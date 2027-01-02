//! Typed MIR virtual machine executing Fortis programs, constants, and proofs.

use std::collections::HashMap;

use fortis_check::{CheckArtifact, Layout};
use fortis_diagnostics::Span;
use fortis_graph::{BlockId, End, Instr, Op};
use fortis_tree::{BinOp, BindingId, Program, TestKind, TypeDecl, TypeKind, UnOp};

use crate::cell_table::{CellAddr, CellTable, OwnerStack};
use crate::fast_hash::FastMap;
use crate::{
    CellState, ConstStop, ConstValues, Ended, Escape, Fault, Frozen, Internal, Letter,
    MAX_CALL_DEPTH, Mailbox, Opt, Outcome, Output, Proof, Value, fault_of, retag,
};

mod lower;
mod ops;

use lower::GuardedCall;
pub use lower::{MirBody, MirUnit};
#[cfg(test)]
use lower::build_unit;

/// Per-frame register file and local binding map.
pub(super) struct Frame {
    regs: Vec<Option<Value>>,
    bindings: FastMap<BindingId, Value>,
    pub(super) walk_lens: FastMap<BindingId, usize>,
    pub(super) sort_runs: FastMap<BindingId, fortis_runtime::sort::SortRun>,
}

impl Frame {
    fn new(reg_cap: usize) -> Self {
        Self {
            regs: vec![None; reg_cap],
            bindings: FastMap::default(),
            walk_lens: FastMap::default(),
            sort_runs: FastMap::default(),
        }
    }

    pub(super) fn get_reg(&self, reg: fortis_graph::Reg) -> Value {
        self.regs
            .get(reg.0 as usize)
            .and_then(Option::as_ref)
            .cloned()
            .expect("SSA register read before write")
    }

    fn set_reg(&mut self, reg: fortis_graph::Reg, val: Value) {
        let slot = reg.0 as usize;
        if self.regs.len() <= slot {
            self.regs.resize(slot + 1, None);
        }
        self.regs[slot] = Some(val);
    }
}

/// Explicit VM state with zero `thread_local!` dependencies.
pub(super) struct Vm<'a> {
    pub(super) program: &'a Program,
    pub(super) checked: &'a CheckArtifact,
    pub(super) layout: &'a Layout,
    pub(super) unit: &'a MirUnit,
    pub(super) consts: &'a HashMap<String, Value>,
    pub(super) cells: CellTable<CellState, Letter>,
    pub(super) owners: OwnerStack,
    pub(super) held_letters: Vec<Vec<(Value, Letter)>>,
    pub(super) budget: Option<u32>,
    pub(super) out: &'a mut dyn Output,
    pub(super) depth: u32,
    pub(super) scenario_invs: Vec<(usize, Span)>,
    pub(super) inv_broke_after: Option<Span>,
    /// Callers collected while a trap unwinds; empty on the normal path.
    pub(super) trace: Vec<(String, Span)>,
}

impl<'a> Vm<'a> {
    fn new(
        program: &'a Program,
        checked: &'a CheckArtifact,
        layout: &'a Layout,
        unit: &'a MirUnit,
        consts: &'a HashMap<String, Value>,
        budget: Option<u32>,
        out: &'a mut dyn Output,
    ) -> Self {
        Self {
            program,
            checked,
            layout,
            unit,
            consts,
            cells: CellTable::new(),
            owners: OwnerStack::new(),
            held_letters: Vec::new(),
            budget,
            out,
            depth: 0,
            scenario_invs: Vec::new(),
            inv_broke_after: None,
            trace: Vec::new(),
        }
    }

    /// Records the caller frame only when the callee unwinds with a fault.
    pub(super) fn traced<T>(
        &mut self,
        caller: Option<(&str, Span)>,
        call: impl FnOnce(&mut Self) -> Outcome<T>,
    ) -> Outcome<T> {
        let rejected = self.depth >= MAX_CALL_DEPTH;
        let res = call(self);
        if res.is_err()
            && !rejected
            && let Some((name, site)) = caller
        {
            self.trace.push((name.to_string(), site));
        }
        res
    }

    fn spend(&mut self) -> Outcome<()> {
        if let Some(left) = self.budget.as_mut() {
            if *left == 0 {
                return Err(Fault::ConstBudgetExhausted.into());
            }
            *left -= 1;
        }
        Ok(())
    }

    pub(super) fn call_body(
        &mut self,
        body_idx: usize,
        args: Vec<Value>,
        receiver: Option<Value>,
        captures: Vec<Value>,
    ) -> Outcome<Value> {
        if self.depth >= MAX_CALL_DEPTH {
            return Err(Fault::StackLimitExceeded.into());
        }
        let body = self.unit.body(body_idx);
        let mut frame = Frame::new(body.graph.reg_types.len().max(16));
        if let (Some(recv_id), Some(recv_val)) = (body.receiver, receiver) {
            frame.bindings.insert(recv_id, recv_val);
        }
        for (id, val) in body.captures.iter().copied().zip(captures) {
            frame.bindings.insert(id, val);
        }
        for ((id, ty), val) in body.params.iter().zip(args) {
            let val = match ty {
                Some(t) => retag(val, t, self.program),
                None => val,
            };
            frame.bindings.insert(*id, val);
        }
        self.depth += 1;
        self.owners.enter();
        let res = self.exec_graph(body, &mut frame);
        let left_owners = self.owners.leave();
        self.depth -= 1;
        let failed = matches!(res, Err(Escape::Fault(_) | Escape::Broken(_)));
        let mut close_err = None;
        for addr in left_owners.into_iter().rev() {
            if self.cells.is_alive(addr)
                && let Err(e) = self.stop_addr_implicit(addr, !failed && close_err.is_none())
                && close_err.is_none()
            {
                close_err = Some(e);
            }
        }
        let val = res?;
        if let Some(err) = close_err {
            return Err(err);
        }
        Ok(match &body.result_ty {
            Some(ty) => retag(val, ty, self.program),
            None => val,
        })
    }

    fn exec_graph(&mut self, body: &lower::MirBody, frame: &mut Frame) -> Outcome<Value> {
        self.exec_from(body, frame, (BlockId(0), 0), None)
    }

    /// Executes from `start`. At instruction `until` execution stops before it
    /// runs and its `Op::Require` condition becomes the result.
    fn exec_from(
        &mut self,
        body: &lower::MirBody,
        frame: &mut Frame,
        start: (BlockId, usize),
        until: Option<(BlockId, usize)>,
    ) -> Outcome<Value> {
        let graph = &body.graph;
        let caller = body.name.as_str();
        let mut block_idx = start.0.0 as usize;
        let mut skip = start.1;
        let mut arenas: Vec<(fortis_graph::RegionId, std::rc::Rc<std::cell::RefCell<crate::Store>>)> =
            Vec::new();
        let outcome = 'exec: loop {
            let block = &graph.blocks[block_idx];
            for (instr_idx, instr) in block.instrs.iter().enumerate().skip(skip) {
                if until == Some((BlockId(block_idx as u32), instr_idx)) {
                    let cond = match instr {
                        Instr::Set { op: Op::Require(cond), .. } => *cond,
                        _ => unreachable!("until points at Op::Require"),
                    };
                    break 'exec Ok(frame.get_reg(cond));
                }
                if let Err(e) = self.spend() {
                    break 'exec Err(e);
                }
                match instr {
                    Instr::Set { dest, op, span } => {
                        let method_target = body
                            .method_targets
                            .get(&(block_idx as u32, instr_idx))
                            .map(String::as_str);
                        let val = match self.exec_op(
                            caller,
                            graph,
                            block,
                            *dest,
                            op,
                            *span,
                            method_target,
                            body.facts.proven_safe(BlockId(block_idx as u32), instr_idx),
                            frame,
                            &mut arenas,
                        ) {
                            Ok(v) => v,
                            Err(e) => break 'exec Err(e.located(*span)),
                        };
                        frame.set_reg(*dest, val);
                    }
                    Instr::Store { binding, value, .. } => {
                        let val = frame.get_reg(*value);
                        if matches!(val, Value::Int(0, _)) {
                            frame.walk_lens.remove(binding);
                        }
                        frame.bindings.insert(*binding, val);
                    }
                    Instr::Drop { .. } => {}
                }
            }
            let next_idx = match &block.end {
                End::Goto(to) => to.0 as usize,
                End::Branch { cond, then, other } => {
                    let yes = match crate::behind_with_cells(&frame.get_reg(*cond), Some(&self.cells)) {
                        Ok(v) => v,
                        Err(e) => break 'exec Err(e),
                    };
                    if yes == Value::Bool(true) {
                        then.0 as usize
                    } else {
                        other.0 as usize
                    }
                }
                End::Return(Some(reg)) => {
                    let val = frame.get_reg(*reg);
                    break 'exec Ok(val);
                }
                End::Return(None) | End::Stop => break 'exec Ok(Value::Unit),
            };
            let next_region = graph.blocks[next_idx].region;
            if next_region != block.region {
                arenas.retain(|(r, store)| {
                    if graph.outlives(*r, next_region) {
                        true
                    } else {
                        store.borrow_mut().alive = false;
                        false
                    }
                });
            }
            block_idx = next_idx;
            skip = 0;
        };
        for (_, store) in arenas {
            store.borrow_mut().alive = false;
        }
        outcome
    }

    /// Whether the first clause of a closed call that is not true is false.
    fn clause_fails(&mut self, call: &GuardedCall, budget: u32) -> bool {
        let body = self.unit.body(call.body);
        let mut frame = Frame::new(body.graph.reg_types.len());
        self.depth = 1;
        self.owners.enter();
        let closed = self.closed_args(body, call, &mut frame).is_some();
        self.budget = Some(budget);
        let fails = closed
            && call
                .clauses
                .iter()
                .map(|c| self.exec_from(body, &mut frame, c.start, Some(c.end)))
                .find(|got| !matches!(got, Ok(Value::Bool(true))))
                .is_some_and(|got| matches!(got, Ok(Value::Bool(false))));
        self.owners.leave();
        fails
    }

    /// Evaluates arguments built only from literals, constants, and operators.
    /// Both operands of `&&` and `||` are evaluated, so a fault in either one
    /// leaves the call undecided. Any other instruction or edge gives `None`.
    fn closed_args(
        &mut self,
        body: &lower::MirBody,
        call: &GuardedCall,
        frame: &mut Frame,
    ) -> Option<()> {
        let stop = call.clauses.first()?.start;
        let caller = body.name.as_str();
        let mut arenas = Vec::new();
        let mut joins: Vec<(BlockId, BindingId, BinOp, Value)> = Vec::new();
        let mut at = body.graph.entry();
        loop {
            while let Some((_, binding, op, left)) = joins.pop_if(|join| join.0 == at) {
                let right = frame.bindings.remove(&binding)?;
                frame.bindings.insert(binding, crate::binary(op, left, right).ok()?);
            }
            let block = &body.graph.blocks[at.0 as usize];
            let end = if at == stop.0 { stop.1 } else { block.instrs.len() };
            for instr in &block.instrs[..end] {
                match instr {
                    Instr::Store { binding, value, .. } => {
                        frame.bindings.insert(*binding, frame.get_reg(*value));
                    }
                    Instr::Set { dest, op, span } => {
                        let closed = match op {
                            Op::Const(_)
                            | Op::BeforeRun { .. }
                            | Op::WrapMaybe { .. }
                            | Op::Binary { .. }
                            | Op::Unary { op: UnOp::Neg | UnOp::Not, .. } => true,
                            Op::Load { binding, .. } => frame.bindings.contains_key(binding),
                            _ => false,
                        };
                        if !closed {
                            return None;
                        }
                        let value = self
                            .exec_op(caller, &body.graph, block, *dest, op, *span, None, false, frame, &mut arenas)
                            .ok()?;
                        frame.set_reg(*dest, value);
                    }
                    Instr::Drop { .. } => return None,
                }
            }
            if at == stop.0 {
                return Some(());
            }
            at = match block.end {
                End::Goto(to) if joins.last().is_some_and(|join| join.0 == to) => to,
                End::Branch { cond, then, other } => {
                    let op = *call.logical.get(&at)?;
                    let (rest, after) =
                        if op == BinOp::And { (then, other) } else { (other, then) };
                    let Some(Instr::Set { op: Op::Load { binding, .. }, .. }) = block.instrs.last()
                    else {
                        return None;
                    };
                    joins.push((after, *binding, op, frame.get_reg(cond)));
                    rest
                }
                _ => return None,
            };
        }
    }

    pub(super) fn build_type(
        &mut self,
        decl: &TypeDecl,
        name: &str,
        args: Vec<Value>,
        caller: Option<(&str, Span)>,
    ) -> Outcome<Value> {
        let val = if let Some(idx) = self.unit.body_index(name) {
            self.traced(caller, |vm| vm.call_body(idx, args, None, Vec::new()))?
        } else {
            let mut laid = Vec::with_capacity(decl.fields.len());
            for f in &decl.fields {
                let v = match self
                    .unit
                    .field_defaults
                    .get(&(name.to_string(), f.name.clone()))
                    .or_else(|| self.unit.field_defaults.get(&(decl.name.clone(), f.name.clone())))
                {
                    Some(&idx) => self.traced(caller, |vm| vm.call_body(idx, Vec::new(), None, Vec::new()))?,
                    None if f.ty.optional_inner().is_some() => crate::absent(fortis_trap::Reason::FieldUnset),
                    None => Value::Unit,
                };
                laid.push((f.name.clone(), retag(v, &f.ty, self.program)));
            }
            match decl.kind {
                TypeKind::Struct => Value::Struct {
                    type_name: decl.name.clone(),
                    fields: laid,
                },
                TypeKind::Entity => Value::Entity {
                    type_name: decl.name.clone(),
                    fields: std::rc::Rc::new(std::cell::RefCell::new(laid)),
                },
                TypeKind::Cell => {
                    let addr = self.cells.create(CellState {
                        type_name: decl.name.clone(),
                        fields: laid,
                        post: Mailbox::default(),
                    });
                    Value::Machine {
                        type_name: decl.name.clone(),
                        addr,
                    }
                }
            }
        };
        Ok(self.publish_cell(val))
    }

    fn publish_cell(&mut self, value: Value) -> Value {
        if let Value::Machine { type_name, addr } = &value {
            self.owners.own(*addr);
            return Value::Cell {
                type_name: type_name.clone(),
                addr: *addr,
            };
        }
        let mut value = value;
        if matches!(&value, Value::Opt(Opt::Some(_))) {
            let Some(Opt::Some(inner)) = value.take_opt() else {
                unreachable!("just matched")
            };
            return Value::Opt(Opt::Some(Box::new(self.publish_cell(*inner))));
        }
        value
    }

    fn ready_for_answer(&self, addr: CellAddr) -> Outcome<()> {
        match self.cells.resolve(addr).map(|s| s.post.busy) {
            Err(crate::cell_table::CellError::Stopped) => Err(Fault::CellStopped.into()),
            Err(_) | Ok(true) => Err(Fault::CellBusy.into()),
            Ok(false) => Ok(()),
        }
    }

    fn set_cell_busy(&mut self, addr: CellAddr, busy: bool) {
        if let Ok(state) = self.cells.resolve_mut(addr) {
            state.post.busy = busy;
        }
    }

    fn work_cell(&mut self, addr: CellAddr, caller: Option<(&str, Span)>) -> Outcome<()> {
        loop {
            let next = self.cells.pop_next(addr);
            let letter = match next {
                Ok(Some(l)) => l,
                Ok(None) | Err(_) => return Ok(()),
            };
            self.set_cell_busy(addr, true);
            let done = self.run_letter(addr, letter, caller);
            self.set_cell_busy(addr, false);
            done?;
        }
    }

    fn run_letter(&mut self, addr: CellAddr, letter: Letter, caller: Option<(&str, Span)>) -> Outcome<Value> {
        let type_name = self
            .cells
            .resolve(addr)
            .map(|s| s.type_name.clone())
            .map_err(fault_of)?;
        let cell = Value::Machine {
            type_name: type_name.clone(),
            addr,
        };
        self.call_user_method_at(&cell, &type_name, &letter.handler, letter.args, Span::new(0, 0, 0), None, caller)
    }

    pub(super) fn cell_deliver(&mut self, cell: &Value, letter: Letter) -> Outcome<()> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.cells.enqueue(addr, letter).map_err(|e| Escape::Fault(fault_of(e)))?;
        if self.cells.resolve(addr).map(|s| s.post.busy).unwrap_or(true) {
            return Ok(());
        }
        self.work_cell(addr, None)
    }

    pub(super) fn cell_answer(
        &mut self,
        caller: &str,
        cell: &Value,
        letter: Letter,
        span: Span,
    ) -> Outcome<Value> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.ready_for_answer(addr)?;
        let site = Some((caller, span));
        self.work_cell(addr, site)?;
        self.set_cell_busy(addr, true);
        let got = self.run_letter(addr, letter, site);
        self.set_cell_busy(addr, false);
        if !matches!(got, Err(Escape::Fault(_) | Escape::Broken(_))) {
            self.work_cell(addr, site)?;
        }
        got
    }

    pub(super) fn cell_stop(&mut self, cell: &Value) -> Outcome<()> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.stop_addr(addr)
    }

    fn stop_addr(&mut self, addr: CellAddr) -> Outcome<()> {
        self.ready_for_answer(addr)?;
        self.work_cell(addr, None)?;
        self.cells.begin_close(addr).map_err(|e| Escape::Fault(fault_of(e)))?;
        self.cells.finish_close(addr).map_err(|e| Escape::Fault(fault_of(e)))?;
        self.owners.drain(addr);
        Ok(())
    }

    pub(super) fn stop_addr_implicit(&mut self, addr: CellAddr, work: bool) -> Outcome<()> {
        if !self.cells.is_alive(addr) {
            return Ok(());
        }
        let played = if work { self.work_cell(addr, None) } else { Ok(()) };
        let closed = if self.cells.is_alive(addr) {
            while let Ok(Some(_)) = self.cells.pop_next(addr) {}
            self.cells
                .begin_close(addr)
                .and_then(|()| self.cells.finish_close(addr))
                .map_err(|e| Escape::Fault(fault_of(e)))
        } else {
            Ok(())
        };
        self.owners.drain(addr);
        played?;
        closed
    }

    pub(super) fn cell_turn(
        &mut self,
        caller: Option<(&str, Span)>,
        cell: &Value,
        body_idx: usize,
        args: Vec<Value>,
    ) -> Outcome<Value> {
        self.held_letters.push(Vec::new());
        let got = self.traced(caller, |vm| {
            vm.call_body(body_idx, args, Some(cell.clone()), Vec::new())
        });
        let mine = self.held_letters.pop().unwrap_or_default();
        if matches!(
            &got,
            Ok(Value::Opt(Opt::Empty(_) | Opt::Fault { .. }))
        ) {
            return got;
        }
        if matches!(&got, Err(Escape::Fault(_) | Escape::Broken(_))) {
            return got;
        }
        for (to, letter) in mine {
            self.cell_deliver(&to, letter)?;
        }
        got
    }

    fn run_scenario(
        &mut self,
        steps: &[usize],
    ) -> Proof {
        let mut frame = Frame::new(64);
        let mut invariants: Vec<(usize, u64)> = Vec::new();
        let mut serial = 0u64;
        self.owners.enter();
        for &step_idx in steps {
            frame.regs.clear();
            let body = self.unit.body(step_idx);
            if body.is_invariant {
                let val = match self.exec_graph(body, &mut frame) {
                    Ok(v) => v,
                    Err(Escape::Broken(at)) => {
                        self.drain_scenario_owners();
                        return Proof::Broke(at, None);
                    }
                    Err(other) => {
                        self.drain_scenario_owners();
                        return Proof::Fell(other);
                    }
                };
                if val != Value::Bool(true) {
                    self.drain_scenario_owners();
                    return Proof::Broke(body.step_span.unwrap_or(Span::new(0, 0, 0)), None);
                }
                invariants.push((step_idx, serial));
                continue;
            }
            serial += 1;
            let step_at = body.step_span;
            if let Err(err) = self.exec_graph(body, &mut frame) {
                self.drain_scenario_owners();
                return match err {
                    Escape::Broken(at) => Proof::Broke(at, None),
                    other => Proof::Fell(other),
                };
            }
            for &(inv_idx, registered) in &invariants {
                if registered >= serial {
                    continue;
                }
                let inv_body = self.unit.body(inv_idx);
                frame.regs.clear();
                match self.exec_graph(inv_body, &mut frame) {
                    Ok(Value::Bool(true)) => {}
                    Ok(_) => {
                        self.drain_scenario_owners();
                        return Proof::Broke(
                            inv_body.step_span.unwrap_or(Span::new(0, 0, 0)),
                            step_at,
                        );
                    }
                    Err(Escape::Broken(at)) => {
                        self.drain_scenario_owners();
                        return Proof::Broke(at, step_at);
                    }
                    Err(other) => {
                        self.drain_scenario_owners();
                        return Proof::Fell(other);
                    }
                }
            }
        }
        self.drain_scenario_owners();
        Proof::Passed
    }

    fn drain_scenario_owners(&mut self) {
        let left = self.owners.leave();
        for addr in left.into_iter().rev() {
            if self.cells.is_alive(addr) {
                let _ = self.stop_addr_implicit(addr, true);
            }
        }
    }
}

struct Nowhere;

impl crate::Output for Nowhere {
    fn line(&mut self, _: &str) {}
    fn text(&mut self, _: &str) {}
    fn err(&mut self, _: &str) {}
}

fn thaw_map(constants: &ConstValues) -> HashMap<String, Value> {
    constants
        .entries
        .iter()
        .map(|(name, value, _)| (name.clone(), value.thaw()))
        .collect()
}

/// Evaluates constants via the typed MIR-VM.
pub(crate) fn prepare_consts(
    program: &Program,
    checked: &CheckArtifact,
    budget: u32,
) -> Result<ConstValues, ConstStop> {
    prepare_consts_with_verify(program, checked, budget, true)
}

pub(crate) fn prepare_consts_with_verify(
    program: &Program,
    checked: &CheckArtifact,
    budget: u32,
    strict_verify: bool,
) -> Result<ConstValues, ConstStop> {
    let unit = lower::build_unit_with_verify(program, checked, strict_verify, None, false)
        .map_err(|_| ConstStop::Fell("lowering".into(), Fault::UnresolvedBinding))?;
    let layout = Layout::new(program);
    let mut map = HashMap::new();
    let mut entries = Vec::new();
    let mut sink = Nowhere;
    for (name, body_idx, ty) in &unit.consts {
        let mut vm = Vm::new(program, checked, &layout, &unit, &map, Some(budget), &mut sink);
        let got = vm.call_body(*body_idx, Vec::new(), None, Vec::new());
        let spent = budget - vm.budget.unwrap_or(budget);
        match got {
            Ok(value) => {
                let value = retag(value, ty, program);
                let frozen = Frozen::freeze(&value, program)
                    .ok_or_else(|| ConstStop::Refused(name.clone()))?;
                map.insert(name.clone(), value);
                entries.push((name.clone(), frozen, spent));
            }
            Err(Escape::Fault(why)) if why.internal() == Some(Internal::ConstBudgetExhausted) => {
                return Err(ConstStop::Budget(name.clone()));
            }
            Err(Escape::Fault(why)) => {
                return Err(ConstStop::Fell(name.clone(), why));
            }
            Err(_) => {
                return Err(ConstStop::Refused(name.clone()));
            }
        }
    }
    Ok(ConstValues { entries })
}

/// Returns the calls that would always give an absence: every argument is built
/// from literals, constants, and operators, and the first clause that is not
/// true is false. A fault or an exhausted budget leaves the call to run time.
pub(crate) fn unmet_requires(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    budget: u32,
) -> Vec<Span> {
    if program.functions.iter().all(|f| f.requires.is_empty()) {
        return Vec::new();
    }
    let Ok(unit) = lower::build_unit_with_verify(program, checked, true, None, true) else {
        return Vec::new();
    };
    let layout = Layout::new(program);
    let consts = thaw_map(constants);
    let mut sink = Nowhere;
    unit.calls
        .iter()
        .filter(|call| {
            let mut vm = Vm::new(program, checked, &layout, &unit, &consts, None, &mut sink);
            vm.clause_fails(call, budget)
        })
        .map(|call| call.span)
        .collect()
}

/// Runs `main` via the typed MIR-VM using constants evaluated during preparation.
pub fn run_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Outcome<Ended> {
    run_prepared_inner(program, checked, constants, out, true, None)
}

/// Runs `main` and also returns the caller frames collected on a fault.
pub fn run_prepared_traced(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
    trace: &mut Vec<(String, Span)>,
) -> Outcome<Ended> {
    run_prepared_inner(program, checked, constants, out, true, Some(trace))
}

/// Lowers a checked program into the specialized bodies that the VM executes,
/// for a backend that has to translate exactly the same code.
pub fn lowered(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
) -> Result<MirUnit, fortis_graph::Untranslated> {
    lower::build_unit_with_verify(program, checked, true, Some(constants), false)
}

/// Reads `FORTIS_LOG` once before a run when a log call is reachable.
pub(crate) fn init_log(
    unit: &MirUnit,
    starts: &[&str],
    out: &mut dyn Output,
) {
    let bodies = unit
        .bodies
        .iter()
        .map(|b| (b.name.as_str(), &b.graph, Some(&b.method_targets)));
    if !fortis_graph::reaches_primitive(bodies, starts, "fortis_log") {
        return;
    }
    if let Err(value) = fortis_trap::line::read_level() {
        let said = format!(
            "error: FORTIS_LOG=`{}` is not a log level: expected error, warn or info\n",
            value.to_string_lossy()
        );
        out.err(&said);
        std::process::exit(101);
    }
}

pub(crate) fn run_prepared_inner(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
    strict_verify: bool,
    trace: Option<&mut Vec<(String, Span)>>,
) -> Outcome<Ended> {
    crate::record_cell_stats(0, 0);
    let unit = lower::build_unit_with_verify(program, checked, strict_verify, Some(constants), false)
        .map_err(|fortis_graph::Untranslated(sp)| Fault::UnresolvedBinding.located(sp))?;
    let consts = thaw_map(constants);
    let layout = Layout::new(program);
    let main_idx = unit.body_index("main").expect("`run` needs an entry point");
    crate::vm::init_log(&unit, &["main"], out);
    let mut vm = Vm::new(program, checked, &layout, &unit, &consts, None, out);
    let res = vm.call_body(main_idx, Vec::new(), None, Vec::new());
    crate::record_cell_stats(vm.cells.alive_slots(), vm.cells.slots());
    if res.is_err()
        && let Some(trace) = trace
    {
        *trace = vm.trace;
    }
    res?;
    Ok(Ended::Fine)
}

/// Runs all `test` and `scenario` blocks via the typed MIR-VM.
pub fn run_proofs_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    crate::record_cell_stats(0, 0);
    let unit = match lower::build_unit_with_verify(program, checked, true, Some(constants), false) {
        Ok(u) => u,
        Err(fortis_graph::Untranslated(sp)) => {
            return vec![(
                "bindings".to_string(),
                Proof::Fell(Fault::UnresolvedBinding.located(sp).into()),
            )];
        }
    };
    let consts = thaw_map(constants);
    let layout = Layout::new(program);
    let mut starts: Vec<&str> = vec!["main"];
    for (_, _, steps, single) in &unit.tests {
        if let Some(idx) = single {
            starts.push(unit.body(*idx).name.as_str());
        }
        for idx in steps {
            starts.push(unit.body(*idx).name.as_str());
        }
    }
    init_log(&unit, &starts, out);
    let mut done = Vec::with_capacity(unit.tests.len());
    for (name, kind, steps, single) in &unit.tests {
        let mut vm = Vm::new(program, checked, &layout, &unit, &consts, None, out);
        let proof = match (*kind, single) {
            (TestKind::Scenario, None) => vm.run_scenario(steps),
            (_, Some(idx)) => match vm.call_body(*idx, Vec::new(), None, Vec::new()) {
                Ok(_) => Proof::Passed,
                Err(Escape::Broken(at)) => Proof::Broke(at, vm.inv_broke_after),
                Err(other) => Proof::Fell(other),
            },
            _ => Proof::Fell(Fault::UnresolvedBinding.into()),
        };
        crate::record_cell_stats(vm.cells.alive_slots(), vm.cells.slots());
        done.push((name.clone(), proof));
    }
    done
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;

    fn compile(src: &str) -> (Program, CheckArtifact) {
        let file = SourceFile::new(0, "vm-close-test", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
        let checked = fortis_check::check_artifact(&program, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
        (program, checked)
    }

    #[test]
    fn stop_addr_implicit_propagates_queued_fault_and_closes_slot() {
        let src = r#"
cell Worker {
    mut state.boom(d as int) as int {
        return 10 / d;
    }
    mut state.ok_boom() {
        assert 1 == 2;
    }
}
main() {}
"#;
        let (program, checked) = compile(src);
        let unit = build_unit(&program, &checked).expect("lower");
        let layout = Layout::new(&program);
        let consts = HashMap::new();
        let mut sink = Nowhere;
        let mut vm = Vm::new(&program, &checked, &layout, &unit, &consts, None, &mut sink);
        let first = vm.cells.create(CellState {
            type_name: "Worker".to_string(),
            fields: Vec::new(),
            post: Mailbox::default(),
        });
        let second = vm.cells.create(CellState {
            type_name: "Worker".to_string(),
            fields: Vec::new(),
            post: Mailbox::default(),
        });
        vm.set_cell_busy(first, true);
        vm.set_cell_busy(second, true);
        vm.cells
            .enqueue(
                first,
                Letter {
                    handler: "ok_boom".to_string(),
                    args: Vec::new(),
                },
            )
            .expect("enqueue first");
        vm.cells
            .enqueue(
                second,
                Letter {
                    handler: "boom".to_string(),
                    args: vec![Value::Int(0, fortis_check::IntWidth::signed(64))],
                },
            )
            .expect("enqueue second");
        assert_eq!(vm.cells.alive_slots(), 2);
        let res_second = vm.stop_addr_implicit(second, true);
        assert!(
            matches!(res_second, Err(Escape::Fault(_))),
            "expected fault from queued boom(0), got {res_second:?}"
        );
        let res_first = vm.stop_addr_implicit(first, true);
        assert!(
            matches!(res_first, Err(Escape::Broken(_))),
            "expected broken assert from queued ok_boom(), got {res_first:?}"
        );
        assert_eq!(vm.cells.alive_slots(), 0);
    }
}
