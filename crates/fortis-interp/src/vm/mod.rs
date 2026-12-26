//! Typed MIR virtual machine executing Fortis programs, constants, and proofs.

use std::collections::HashMap;

use fortis_check::{CheckArtifact, Layout};
use fortis_diagnostics::Span;
use fortis_graph::{End, Instr};
use fortis_tree::{BindingId, Program, TestKind, TypeDecl, TypeKind};

use crate::cell_table::{CellAddr, CellTable, OwnerStack};
use crate::fast_hash::FastMap;
use crate::{
    CellState, ConstStop, ConstValues, Ended, Escape, Fault, Frozen, Internal, Letter,
    MAX_CALL_DEPTH, Mailbox, Opt, Outcome, Output, Proof, Value, fault_of, put_back, retag,
    snapshot,
};

mod lower;
mod ops;

use lower::{MirUnit, build_unit};

/// Per-frame register file and local binding map.
pub(super) struct Frame {
    regs: Vec<Option<Value>>,
    bindings: FastMap<BindingId, Value>,
    pub(super) walk_lens: FastMap<BindingId, usize>,
}

impl Frame {
    fn new(reg_cap: usize) -> Self {
        Self {
            regs: vec![None; reg_cap],
            bindings: FastMap::default(),
            walk_lens: FastMap::default(),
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
        }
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
        let mut close_err = None;
        for addr in left_owners.into_iter().rev() {
            if self.cells.is_alive(addr)
                && let Err(e) = self.stop_addr_implicit(addr)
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
        let graph = &body.graph;
        let mut block_idx = 0usize;
        let mut arenas: Vec<(fortis_graph::RegionId, std::rc::Rc<std::cell::RefCell<crate::Store>>)> =
            Vec::new();
        let outcome = 'exec: loop {
            let block = &graph.blocks[block_idx];
            for (instr_idx, instr) in block.instrs.iter().enumerate() {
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
                            graph,
                            block,
                            *dest,
                            op,
                            *span,
                            method_target,
                            frame,
                            &mut arenas,
                        ) {
                            Ok(v) => v,
                            Err(e) => break 'exec Err(e.located(*span)),
                        };
                        frame.set_reg(*dest, val);
                    }
                    Instr::Store { binding, value, .. } => {
                        let mut val = frame.get_reg(*value);
                        if matches!(val, Value::Int(0, _)) {
                            frame.walk_lens.remove(binding);
                        }
                        if let Some(&wraps) = body.store_wraps.get(&(block_idx as u32, instr_idx)) {
                            for _ in 0..wraps {
                                val = Value::Opt(Opt::Some(Box::new(val)));
                            }
                        } else if let Some(&want) =
                            body.store_opt_depths.get(&(block_idx as u32, instr_idx))
                        {
                            let mut cur = &val;
                            let mut have = 0usize;
                            while let Value::Opt(Opt::Some(inner)) = cur {
                                have += 1;
                                cur = inner;
                            }
                            if matches!(cur, Value::Opt(Opt::Empty(_))) {
                                have = want;
                            }
                            while have < want {
                                val = Value::Opt(Opt::Some(Box::new(val)));
                                have += 1;
                            }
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
                    let mut val = frame.get_reg(*reg);
                    if let Some(&wraps) = body.return_wraps.get(&(block_idx as u32)) {
                        for _ in 0..wraps {
                            val = Value::Opt(Opt::Some(Box::new(val)));
                        }
                    }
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
        };
        for (_, store) in arenas {
            store.borrow_mut().alive = false;
        }
        outcome
    }

    pub(super) fn build_type(
        &mut self,
        decl: &TypeDecl,
        name: &str,
        args: Vec<Value>,
    ) -> Outcome<Value> {
        let val = if let Some(idx) = self.unit.body_index(name) {
            self.call_body(idx, args, None, Vec::new())?
        } else {
            let mut laid = Vec::with_capacity(decl.fields.len());
            for f in &decl.fields {
                let v = match self
                    .unit
                    .field_defaults
                    .get(&(name.to_string(), f.name.clone()))
                    .or_else(|| self.unit.field_defaults.get(&(decl.name.clone(), f.name.clone())))
                {
                    Some(&idx) => self.call_body(idx, Vec::new(), None, Vec::new())?,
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

    fn work_cell(&mut self, addr: CellAddr) -> Outcome<()> {
        loop {
            let next = self.cells.pop_next(addr);
            let letter = match next {
                Ok(Some(l)) => l,
                Ok(None) | Err(_) => return Ok(()),
            };
            self.set_cell_busy(addr, true);
            let done = self.run_letter(addr, letter);
            self.set_cell_busy(addr, false);
            done?;
        }
    }

    fn run_letter(&mut self, addr: CellAddr, letter: Letter) -> Outcome<Value> {
        let type_name = self
            .cells
            .resolve(addr)
            .map(|s| s.type_name.clone())
            .map_err(fault_of)?;
        let cell = Value::Machine {
            type_name: type_name.clone(),
            addr,
        };
        self.call_user_method_at(&cell, &type_name, &letter.handler, letter.args, Span::new(0, 0, 0), None)
    }

    pub(super) fn cell_deliver(&mut self, cell: &Value, letter: Letter) -> Outcome<()> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.cells.enqueue(addr, letter).map_err(|e| Escape::Fault(fault_of(e)))?;
        if self.cells.resolve(addr).map(|s| s.post.busy).unwrap_or(true) {
            return Ok(());
        }
        self.work_cell(addr)
    }

    pub(super) fn cell_answer(
        &mut self,
        cell: &Value,
        letter: Letter,
        _span: Span,
    ) -> Outcome<Value> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.ready_for_answer(addr)?;
        self.work_cell(addr)?;
        self.set_cell_busy(addr, true);
        let got = self.run_letter(addr, letter);
        self.set_cell_busy(addr, false);
        if !matches!(got, Err(Escape::Fault(_))) {
            self.work_cell(addr)?;
        }
        got
    }

    pub(super) fn cell_stop(&mut self, cell: &Value) -> Outcome<()> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        self.stop_addr(addr)
    }

    fn stop_addr(&mut self, addr: CellAddr) -> Outcome<()> {
        self.ready_for_answer(addr)?;
        self.work_cell(addr)?;
        self.cells.begin_close(addr).map_err(|e| Escape::Fault(fault_of(e)))?;
        self.cells.finish_close(addr).map_err(|e| Escape::Fault(fault_of(e)))?;
        self.owners.drain(addr);
        Ok(())
    }

    pub(super) fn stop_addr_implicit(&mut self, addr: CellAddr) -> Outcome<()> {
        if !self.cells.is_alive(addr) {
            return Ok(());
        }
        let played = self.work_cell(addr);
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
        cell: &Value,
        body_idx: usize,
        args: Vec<Value>,
    ) -> Outcome<Value> {
        let (_, addr) = crate::cell_handle(cell).expect("checker ensured cell");
        let mut linked = Vec::new();
        let before: Vec<(String, Value)> = self
            .cells
            .resolve(addr)
            .expect("checker ensured live cell")
            .fields
            .iter()
            .map(|(n, v)| (n.clone(), snapshot(v, &mut linked)))
            .collect();
        self.held_letters.push(Vec::new());
        let got = self.call_body(body_idx, args, Some(cell.clone()), Vec::new());
        let mine = self.held_letters.pop().unwrap_or_default();
        match got {
            Ok(Value::Opt(Opt::Empty(_))) => {
                if let Ok(state) = self.cells.resolve_mut(addr) {
                    state.fields = before;
                }
                put_back(linked);
                return got;
            }
            Err(Escape::Fault(_) | Escape::Broken(_)) => return got,
            _ => {}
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
                let _ = self.stop_addr_implicit(addr);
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
    let unit = lower::build_unit_with_verify(program, checked, strict_verify)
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
    let settled = settle_entries(program, checked, &unit, &map, budget);
    Ok(ConstValues { entries, settled })
}

fn settle_entries(
    program: &Program,
    checked: &CheckArtifact,
    unit: &MirUnit,
    consts: &HashMap<String, Value>,
    budget: u32,
) -> Vec<((u32, u32, u32), bool)> {
    let mut calls: Vec<&fortis_tree::Expr> = Vec::new();
    fortis_tree::walk::expressions(program, &mut |e| {
        if let fortis_tree::ExprKind::Call { callee, args, .. } = &e.kind {
            let guarded = program
                .functions
                .iter()
                .any(|f| f.name == *callee && !f.requires.is_empty());
            if guarded && args.iter().all(|a| crate::const_eval::fixed(a, checked)) {
                calls.push(e);
            }
        }
    });
    let layout = Layout::new(program);
    let mut out = Vec::new();
    let mut sink = Nowhere;
    for call in calls {
        let fortis_tree::ExprKind::Call { callee, args, .. } = &call.kind else {
            continue;
        };
        let specialized = checked
            .instances
            .get(&lower::span_key(call.span))
            .map(|(name, got)| fortis_check::copy_name(name, got));
        let body_name = specialized.as_deref().unwrap_or(callee.as_str());
        let Some(f_idx) = unit.body_index(body_name) else {
            continue;
        };
        let req_bodies = unit.body(f_idx).requires_bodies.clone();
        let mut vm = Vm::new(program, checked, &layout, unit, consts, Some(budget), &mut sink);
        let mut values = Vec::new();
        let mut known = true;
        for a in args {
            let Some(val) = eval_fixed_expr(a, consts, checked, program) else {
                known = false;
                break;
            };
            values.push(val);
        }
        if !known {
            continue;
        }
        let mut holds = true;
        let mut ok = true;
        for req_idx in req_bodies {
            match vm.call_body(req_idx, values.clone(), None, Vec::new()) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    holds = false;
                    break;
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.push((lower::span_key(call.span), holds));
        }
    }
    out
}

fn eval_fixed_expr(
    e: &fortis_tree::Expr,
    consts: &HashMap<String, Value>,
    checked: &CheckArtifact,
    program: &Program,
) -> Option<Value> {
    use fortis_tree::{ExprKind, StrPart, UnOp};
    match &e.kind {
        ExprKind::Int(text) => {
            let w = match checked.types.get(&lower::span_key(e.span)) {
                Some(fortis_check::Ty::Int(w)) => *w,
                _ => fortis_check::IntWidth::signed(64),
            };
            Some(Value::Int(text.parse().ok()?, w))
        }
        ExprKind::Dec(text) => Some(Value::Dec(fortis_check::Decimal::parse(text)?)),
        ExprKind::Float(text) => {
            let bits = match checked.types.get(&lower::span_key(e.span)) {
                Some(fortis_check::Ty::Float(b)) => *b,
                _ => 64,
            };
            Some(Value::Float(crate::narrow(text.parse().ok()?, bits), bits))
        }
        ExprKind::Bool(b) => Some(Value::Bool(*b)),
        ExprKind::Char(c) => Some(Value::Char(*c)),
        ExprKind::Str(parts) => {
            let mut s = String::new();
            for p in parts {
                match p {
                    StrPart::Text(t) => s.push_str(t),
                    _ => return None,
                }
            }
            Some(Value::Str(std::rc::Rc::new(s)))
        }
        ExprKind::Name(n) => consts.get(n).cloned(),
        ExprKind::Unary { op: UnOp::Neg, value } if matches!(value.kind, ExprKind::Int(_)) => {
            let ExprKind::Int(text) = &value.kind else {
                return None;
            };
            let w = match checked.types.get(&lower::span_key(e.span)) {
                Some(fortis_check::Ty::Int(w)) => *w,
                _ => fortis_check::IntWidth::signed(64),
            };
            Some(Value::Int(format!("-{text}").parse().ok()?, w))
        }
        ExprKind::Unary { op, value } => {
            let v = eval_fixed_expr(value, consts, checked, program)?;
            crate::unary(*op, v).ok()
        }
        ExprKind::Binary { op, left, right } => {
            let l = eval_fixed_expr(left, consts, checked, program)?;
            let r = eval_fixed_expr(right, consts, checked, program)?;
            crate::binary(*op, l, r).ok()
        }
        _ => None,
    }
}

/// Runs `main` via the typed MIR-VM using constants evaluated during preparation.
pub fn run_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Outcome<Ended> {
    run_prepared_inner(program, checked, constants, out, true)
}

pub(crate) fn run_prepared_inner(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
    strict_verify: bool,
) -> Outcome<Ended> {
    crate::record_cell_stats(0, 0);
    let unit = lower::build_unit_with_verify(program, checked, strict_verify)
        .map_err(|fortis_graph::Untranslated(sp)| Fault::UnresolvedBinding.located(sp))?;
    let consts = thaw_map(constants);
    let layout = Layout::new(program);
    let main_idx = unit.body_index("main").expect("`run` needs an entry point");
    let mut vm = Vm::new(program, checked, &layout, &unit, &consts, None, out);
    let res = vm.call_body(main_idx, Vec::new(), None, Vec::new());
    crate::record_cell_stats(vm.cells.alive_slots(), vm.cells.slots());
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
    let unit = match build_unit(program, checked) {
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
    boom(d as int) as int mut {
        return 10 / d;
    }
    ok_boom() mut {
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
        let res_second = vm.stop_addr_implicit(second);
        assert!(
            matches!(res_second, Err(Escape::Fault(_))),
            "expected fault from queued boom(0), got {res_second:?}"
        );
        let res_first = vm.stop_addr_implicit(first);
        assert!(
            matches!(res_first, Err(Escape::Broken(_))),
            "expected broken assert from queued ok_boom(), got {res_first:?}"
        );
        assert_eq!(vm.cells.alive_slots(), 0);
    }
}
