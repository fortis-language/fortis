//! Operation execution for the MIR-VM, reusing `fortis-interp` value helpers.

use std::cell::RefCell;
use std::rc::Rc;

use fortis_check::{Decimal, IntWidth, Ty};
use fortis_diagnostics::Span;
use fortis_graph::{Block, Graph, Instr, Letter as GraphLetter, Op, Part, Piece, Reg, UNPLACED};
use fortis_trap::{Cause, Reason};
use fortis_tree::{BindingId, TypeKind, UnOp};

use crate::{
    CellState, Detail, Escape, Fault, Letter, Mailbox, Opt, Outcome, Place, Store, Value,
    absent, absent_at_sites, arith_method, behind_with_cells, call_primitive_with_sites,
    cell_handle, copy_whole, descend_with_cells, field_of_with_cells,
    list_method_with_sites, machine_of, make_range, map_method, own_method, slot,
    pointed_with_cells, reach_with_cells, retag, retag_spelling, said_index, show_with_sites,
    slot_of, unary, write_at_with_cells,
};

use super::{Frame, Vm};

pub(super) fn eval_const(text: &str, ty: Option<&Ty>, span: Span, sites: &fortis_check::SiteTable) -> Value {
    if text == "true" {
        return Value::Bool(true);
    }
    if text == "false" {
        return Value::Bool(false);
    }
    if text == "unit" {
        return Value::Unit;
    }
    if text == "empty" {
        let reason = [Reason::LetGo, Reason::FieldUnset]
            .into_iter()
            .find(|r| sites.index_of(span, *r).is_some())
            .unwrap_or(Reason::FieldUnset);
        return absent_at_sites(reason, span, sites);
    }
    if text.starts_with('\'') && text.ends_with('\'') && text.len() >= 2 {
        return Value::Char(fortis_graph::parse_char_literal(text).unwrap_or('\0'));
    }
    if text.starts_with('"') && text.ends_with('"') && text.len() >= 2 {
        return Value::Str(Rc::new(text[1..text.len() - 1].to_string()));
    }
    match ty {
        Some(Ty::Float(bits)) => {
            let v = if *bits == 32 {
                f64::from(text.parse::<f32>().expect("checker parsed float"))
            } else {
                text.parse::<f64>().expect("checker parsed float")
            };
            Value::Float(v, *bits)
        }
        Some(Ty::Decimal) => Value::Dec(Decimal::parse(text).expect("checker parsed decimal")),
        Some(Ty::Int(w)) => Value::Int(text.parse().expect("checker parsed int"), *w),
        _ if text.contains('.') => {
            Value::Float(text.parse().expect("checker parsed float"), 64)
        }
        _ => Value::Int(text.parse().expect("checker parsed int"), IntWidth::signed(64)),
    }
}

fn find_def(graph: &Graph, reg: Reg) -> Option<(&Op, Span)> {
    graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
        Instr::Set { dest, op, span } if *dest == reg => Some((op, *span)),
        _ => None,
    })
}

enum TraceRoot {
    Binding(BindingId),
    Ptr(Value),
}

fn trace_root(
    graph: &Graph,
    frame: &Frame,
    reg: Reg,
    allow_ptr: bool,
) -> Option<(TraceRoot, Vec<Place>)> {
    let mut steps = Vec::new();
    let mut cur = reg;
    loop {
        let (op, _) = find_def(graph, cur)?;
        match op {
            Op::Load { binding, .. } => {
                steps.reverse();
                return Some((TraceRoot::Binding(*binding), steps));
            }
            Op::Unary { op: UnOp::Deref, value } if allow_ptr => {
                steps.reverse();
                return Some((TraceRoot::Ptr(frame.get_reg(*value)), steps));
            }
            Op::Field { base, name } => {
                steps.push(Place::Field(name.clone()));
                cur = *base;
            }
            Op::Index { base, at } => {
                steps.push(Place::Index(frame.get_reg(*at)));
                cur = *base;
            }
            Op::Inside(base) if !allow_ptr => {
                steps.push(Place::Inside);
                cur = *base;
            }
            Op::FaultPart { value: base, .. } if !allow_ptr => {
                steps.push(Place::Fault);
                cur = *base;
            }
            _ => return None,
        }
    }
}

fn pin_binding(slot: &mut Value) -> Rc<RefCell<Value>> {
    match slot {
        Value::Pinned(at) => Rc::clone(at),
        held => {
            let at = Rc::new(RefCell::new(held.clone()));
            *held = Value::Pinned(Rc::clone(&at));
            at
        }
    }
}

fn reg_type(graph: &Graph, dest: Reg) -> Option<&Ty> {
    graph.reg_types.get(dest.0 as usize).and_then(Option::as_ref)
}

fn mark_received(value: Value, call: Span, sites: &fortis_check::SiteTable) -> Value {
    let Some(site) = sites.index_of(call, Reason::StackLimitExceeded) else {
        return value;
    };
    fn mark(mut value: Value, site: u32) -> Value {
        if !matches!(value, Value::Opt(_)) {
            return value;
        }
        match value.take_opt().expect("checked as `~T`") {
            Opt::Empty(c) => Value::Opt(Opt::Empty(c.received_at(site))),
            Opt::Fault {
                fault,
                value,
                cause,
            } => Value::Opt(Opt::Fault {
                fault,
                value,
                cause: cause.received_at(site),
            }),
            Opt::Some(inner) if matches!(*inner, Value::Opt(_)) => {
                Value::Opt(Opt::Some(Box::new(mark(*inner, site))))
            }
            Opt::Some(inner) => Value::Opt(Opt::Some(inner)),
        }
    }
    mark(value, site)
}

impl<'a> Vm<'a> {
    pub(super) fn exec_op(
        &mut self,
        caller: &str,
        graph: &Graph,
        block: &Block,
        dest: Reg,
        op: &Op,
        span: Span,
        method_target: Option<&str>,
        proven_safe: bool,
        frame: &mut Frame,
        arenas: &mut Vec<(fortis_graph::RegionId, Rc<RefCell<Store>>)>,
    ) -> Outcome<Value> {
        match op {
            Op::Call { callee, args } => self.exec_call_op(caller, callee, args, span, frame),
            Op::CallValue { callee, args } => self.exec_call_value_op(caller, *callee, args, span, frame),
            Op::MethodCall { base, name, args } => {
                self.exec_method(caller, graph, frame, *base, name, args, span, method_target, dest)
            }
            _ => self.exec_non_call_op(caller, graph, block, dest, op, span, method_target, proven_safe, frame, arenas),
        }
    }

    #[inline(never)]
    fn exec_call_value_op(
        &mut self,
        caller: &str,
        callee: Reg,
        args: &[Reg],
        span: Span,
        frame: &Frame,
    ) -> Outcome<Value> {
        let f = behind_with_cells(&frame.get_reg(callee), Some(&self.cells))?;
        let mut vals = Vec::with_capacity(args.len());
        for r in args {
            vals.push(frame.get_reg(*r));
        }
        let Value::Function { target, environment } = &f else {
            unreachable!("checker required function value");
        };
        let target = *target;
        let caps = environment.as_ref().map(|e| e.to_vec()).unwrap_or_default();
        let res = self.traced(Some((caller, span)), |vm| vm.call_body(target, vals, None, caps))?;
        Ok(mark_received(res, span, &self.checked.sites))
    }

    #[inline(never)]
    fn exec_call_op(
        &mut self,
        caller: &str,
        callee: &str,
        args: &[Reg],
        span: Span,
        frame: &Frame,
    ) -> Outcome<Value> {
        let mut vals = Vec::with_capacity(args.len());
        for r in args {
            vals.push(frame.get_reg(*r));
        }
        if callee == "Map" || callee == "Map::with_seed" || callee == "TreeMap" {
            return Ok(Value::Map(
                Rc::new(RefCell::new(Vec::new())),
                None,
                callee == "TreeMap",
            ));
        }
        if let Some(rest) = callee.strip_prefix("$inv_reg:") {
            let idx: usize = rest.parse().expect("valid invariant body index");
            let body = self.unit.body(idx);
            let mut inv_frame = Frame::new(body.graph.reg_types.len().max(16));
            inv_frame.bindings = frame.bindings.clone();
            let got = self.exec_graph(body, &mut inv_frame)?;
            if got != Value::Bool(true) {
                return Err(Escape::Broken(span));
            }
            self.scenario_invs.push((idx, span));
            return Ok(Value::Unit);
        }
        if callee == "$inv_check" {
            for &(idx, inv_span) in &self.scenario_invs.clone() {
                let body = self.unit.body(idx);
                let mut inv_frame = Frame::new(body.graph.reg_types.len().max(16));
                inv_frame.bindings = frame.bindings.clone();
                let got = self.exec_graph(body, &mut inv_frame)?;
                if got != Value::Bool(true) {
                    self.inv_broke_after = Some(span);
                    return Err(Escape::Broken(inv_span));
                }
            }
            return Ok(Value::Unit);
        }
        if callee == "Resource::bytes" {
            let Value::Int(n, _) = &vals[0] else {
                unreachable!("checker asked for int");
            };
            return Ok(Value::Resource(*n));
        }
        if fortis_check::primitive(callee).is_some() {
            let vals = self.values_behind(vals)?;
            return call_primitive_with_sites(
                callee,
                &vals,
                span,
                self.out,
                Some(&self.checked.sites),
            );
        }
        if let Some(d) = self.program.types.iter().find(|t| t.name == callee) {
            return self.build_type(d, callee, vals, Some((caller, span)));
        }
        if let Some(idx) = self.unit.body_index(callee) {
            let res = self.traced(Some((caller, span)), |vm| vm.call_body(idx, vals, None, Vec::new()))?;
            return Ok(mark_received(res, span, &self.checked.sites));
        }
        Err(Fault::UnresolvedBinding.into())
    }

    /// Reads through references, including those into cell state.
    fn values_behind(&self, vals: Vec<Value>) -> Outcome<Vec<Value>> {
        vals.iter().map(|v| behind_with_cells(v, Some(&self.cells))).collect()
    }

    #[inline(never)]
    fn exec_non_call_op(
        &mut self,
        caller: &str,
        graph: &Graph,
        block: &Block,
        dest: Reg,
        op: &Op,
        span: Span,
        method_target: Option<&str>,
        proven_safe: bool,
        frame: &mut Frame,
        arenas: &mut Vec<(fortis_graph::RegionId, Rc<RefCell<Store>>)>,
    ) -> Outcome<Value> {
        let sites = &self.checked.sites;
        match op {
            Op::Const(text) => Ok(eval_const(text, reg_type(graph, dest), span, sites)),
            Op::Load { binding, .. } => {
                let raw = match frame.bindings.get(binding) {
                    Some(value) => value.clone(),
                    // The owner of a temporary cell stays unbound when a branch skips
                    // its creation; closing it is then a no-op.
                    None if matches!(reg_type(graph, dest), Some(Ty::Cell(_))) => Value::Unit,
                    None => return Err(Fault::UnresolvedBinding.into()),
                };
                match &raw {
                    Value::Pinned(at) => Ok(at.borrow().clone()),
                    _ => Ok(raw),
                }
            }
            Op::BeforeRun { name } => self
                .consts
                .get(name)
                .cloned()
                .ok_or_else(|| Fault::UnresolvedBinding.into()),
            Op::EmptyMaybe { site } => {
                let entry_reason = if *site != UNPLACED {
                    sites
                        .entries()
                        .get(*site as usize)
                        .and_then(|s| s.reason)
                } else {
                    None
                };
                let reason = entry_reason.unwrap_or_else(|| {
                    [Reason::LetGo, Reason::FieldUnset, Reason::NotFound, Reason::KeyNotFound]
                        .into_iter()
                        .find(|r| sites.index_of(span, *r).is_some())
                        .unwrap_or(Reason::FieldUnset)
                });
                let cause = Cause::new(reason, *site)
                    .expect("an absence reason can be a value");
                Ok(Value::Opt(Opt::Empty(cause)))
            }
            Op::WrapMaybe { value } => {
                let raw = frame.get_reg(*value);
                let keeps_ref = matches!(
                    reg_type(graph, dest),
                    Some(Ty::Optional(inner, _)) if matches!(**inner, Ty::Ref(_) | Ty::MutRef(_))
                );
                let v = if keeps_ref { raw } else { behind_with_cells(&raw, Some(&self.cells))? };
                Ok(Value::Opt(Opt::Some(Box::new(v))))
            }
            Op::Present(value) => {
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                Ok(Value::Bool(matches!(v, Value::Opt(Opt::Some(_)))))
            }
            Op::Inside(value) => {
                let raw = frame.get_reg(*value);
                if let Value::Ref(at, path) = &raw
                    && matches!(reg_type(graph, dest), Some(Ty::Ref(_) | Ty::MutRef(_)))
                {
                    let mut next = path.as_ref().clone();
                    next.push(Place::Inside);
                    return Ok(Value::Ref(Rc::clone(at), Rc::new(next)));
                }
                let mut v = behind_with_cells(&raw, Some(&self.cells))?;
                match v.take_opt() {
                    Some(Opt::Some(inner)) => Ok(*inner),
                    // Lowering may emit `Inside` before `Branch(Present)` as an unchecked payload extract.
                    Some(Opt::Empty(_)) | Some(Opt::Fault { .. }) => {
                        Ok(Value::Unit)
                    }
                    None => Ok(v),
                }
            }
            Op::Fault { value, cause, site } => {
                let v = behind_with_cells(
                    &frame.get_reg(*value),
                    Some(&self.cells),
                )?;
                let key = reg_type(graph, *value)
                    .map(|t| t.key())
                    .ok_or(Fault::UnresolvedBinding)?;
                let cause = match cause {
                    Some(reg) => match frame.get_reg(*reg) {
                        Value::Cause(c) => c,
                        Value::Opt(Opt::Fault {
                            cause, ..
                        })
                        | Value::Opt(Opt::Empty(cause)) => cause,
                        _ => Cause::named(*site),
                    },
                    None => Cause::named(*site),
                };
                Ok(Value::Opt(Opt::Fault {
                    fault: Rc::from(key.as_str()),
                    value: Box::new(v),
                    cause,
                }))
            }
            Op::IsFault { value, fault } => {
                let v = behind_with_cells(
                    &frame.get_reg(*value),
                    Some(&self.cells),
                )?;
                let found = match &v {
                    Value::Opt(Opt::Fault {
                        fault: key, ..
                    }) => match fault {
                        Some(want) => key.as_ref() == want.as_str(),
                        None => false,
                    },
                    Value::Opt(Opt::Empty(_)) => {
                        fault.is_none()
                    }
                    _ => false,
                };
                Ok(Value::Bool(found))
            }
            Op::FaultPart { value, fault } => {
                let raw = frame.get_reg(*value);
                if let Value::Ref(at, path) = &raw
                    && matches!(
                        reg_type(graph, dest),
                        Some(Ty::Ref(_) | Ty::MutRef(_))
                    )
                {
                    let mut next = path.as_ref().clone();
                    next.push(Place::Fault);
                    return Ok(Value::Ref(
                        Rc::clone(at),
                        Rc::new(next),
                    ));
                }
                let mut v = behind_with_cells(
                    &raw,
                    Some(&self.cells),
                )?;
                match v.take_opt() {
                    Some(Opt::Fault {
                        fault: key,
                        value: payload,
                        ..
                    }) => {
                        if key.as_ref() == fault.as_str() {
                            Ok(*payload)
                        } else {
                            Ok(Value::Unit)
                        }
                    }
                    Some(Opt::Some(inner)) => Ok(*inner),
                    Some(Opt::Empty(_)) | None => {
                        Ok(Value::Unit)
                    }
                }
            }
            Op::Widen { value } => {
                let held = frame.get_reg(*value);
                behind_with_cells(&held, Some(&self.cells))
            }
            Op::Assert(value) => {
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                if v == Value::Bool(true) {
                    Ok(Value::Unit)
                } else {
                    Err(Escape::Broken(span))
                }
            }
            Op::Require(value) => {
                if proven_safe {
                    return Ok(Value::Bool(true));
                }
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                if v == Value::Bool(true) {
                    Ok(Value::Bool(true))
                } else {
                    let detail = self
                        .checked
                        .sites
                        .index_of(span, Reason::ContractUnmet)
                        .and_then(|site| self.checked.sites.text(site))
                        .map(|text| Detail::Said(said_index(text)))
                        .unwrap_or(Detail::None);
                    Err(Fault::ContractUnmet
                        .located(span)
                        .with_detail(detail)
                        .into())
                }
            }
            Op::Unary { op: u @ (UnOp::Addr | UnOp::AddrMut), value } => {
                self.make_addr(graph, frame, *u, *value)
            }
            Op::Unary { op: UnOp::Deref, value } => {
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                pointed_with_cells(&v, Some(&self.cells))
            }
            Op::Unary { op: u, value } => {
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                unary(*u, v)
            }
            Op::Binary { op: b, left, right } => {
                let l = behind_with_cells(&frame.get_reg(*left), Some(&self.cells))?;
                let r = behind_with_cells(&frame.get_reg(*right), Some(&self.cells))?;
                crate::binary_checked(*b, l, r, proven_safe)
            }
            Op::Join(pieces) => {
                let text = reg_type(graph, dest) == Some(&Ty::Text);
                let mut s = String::new();
                for p in pieces {
                    match p {
                        Piece::Text(t) => s.push_str(t),
                        Piece::Value(r) => {
                            let is_why = find_def(graph, *r)
                                .is_some_and(|(_, sp)| self.unit.why_spans.contains(&sp));
                            let v = behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?;
                            if text
                                && let Value::Text { said, .. } = &v
                            {
                                s.push_str(said);
                            } else if is_why {
                                if let Value::Opt(
                                    Opt::Empty(c)
                                    | Opt::Fault { cause: c, .. },
                                ) = v
                                {
                                    s.push_str(&sites.show(c));
                                } else if let Value::Cause(c) = v {
                                    s.push_str(&sites.show(c));
                                } else {
                                    s.push_str(&show_with_sites(&v, sites, &self.cells)?);
                                }
                            } else {
                                s.push_str(&show_with_sites(&v, sites, &self.cells)?);
                            }
                        }
                    }
                }
                if text {
                    Ok(Value::Text { said: Rc::new(s), at: span })
                } else {
                    Ok(Value::Str(Rc::new(s)))
                }
            }
            Op::List(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for r in items {
                    vals.push(behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?);
                }
                Ok(Value::List(Rc::new(RefCell::new(vals)), None))
            }
            Op::Range { start, end } => {
                let s = behind_with_cells(&frame.get_reg(*start), Some(&self.cells))?;
                let e = match end {
                    Some(r) => Some(behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?),
                    None => None,
                };
                Ok(make_range(&s, e.as_ref()))
            }
            Op::More { source, at } => {
                let src = behind_with_cells(&frame.get_reg(*source), Some(&self.cells))?;
                let pos = behind_with_cells(&frame.get_reg(*at), Some(&self.cells))?;
                let Value::Int(i, _) = pos else {
                    unreachable!("loop counter is int");
                };
                let pos_binding = find_def(graph, *at).and_then(|(op, _)| match op {
                    Op::Load { binding, .. } => Some(*binding),
                    _ => None,
                });
                let more = match &src {
                    Value::Range { next, end, through, .. } => {
                        let cur = next.checked_add(i);
                        match cur {
                            Some(v) => if *through { v <= *end } else { v < *end },
                            None => false,
                        }
                    }
                    Value::List(items, _) => {
                        let len = items.borrow().len();
                        if let Some(b) = pos_binding {
                            let expected = *frame.walk_lens.entry(b).or_insert(len);
                            if len != expected {
                                return Err(Fault::CollectionModifiedDuringIteration.into());
                            }
                        }
                        slot_of(i, len).is_some()
                    }
                    Value::Map(pairs, _, _) => {
                        let len = pairs.borrow().len();
                        if let Some(b) = pos_binding {
                            let expected = *frame.walk_lens.entry(b).or_insert(len);
                            if len != expected {
                                return Err(Fault::CollectionModifiedDuringIteration.into());
                            }
                        }
                        slot_of(i, len).is_some()
                    }
                    Value::Str(text) => {
                        i >= 0 && (i as usize) < text.chars().count()
                    }
                    _ => unreachable!("iterable source"),
                };
                Ok(Value::Bool(more))
            }
            Op::Next { source, at, value } => {
                let raw_src = frame.get_reg(*source);
                let pos = behind_with_cells(&frame.get_reg(*at), Some(&self.cells))?;
                let Value::Int(i, _) = pos else {
                    unreachable!("loop counter is int");
                };
                let src = behind_with_cells(&raw_src, Some(&self.cells))?;
                if let (Value::Ref(ref_at, ref_path), Value::List(..)) = (&raw_src, &src)
                    && matches!(reg_type(graph, dest), Some(Ty::Ref(_) | Ty::MutRef(_)))
                {
                    let mut next = ref_path.as_ref().clone();
                    next.push(Place::Index(Value::Int(i, IntWidth::signed(64))));
                    return Ok(Value::Ref(Rc::clone(ref_at), Rc::new(next)));
                }
                match &src {
                    Value::Range { next, width, .. } => {
                        Ok(Value::Int(next + i, *width))
                    }
                    Value::List(items, _) => {
                        let taken = items.borrow();
                        let idx = slot_of(i, taken.len())
                            .ok_or(Fault::IndexOutOfBounds)?;
                        Ok(taken[idx].clone())
                    }
                    Value::Map(pairs, _, _) => {
                        let taken = pairs.borrow();
                        let idx = slot_of(i, taken.len())
                            .ok_or(Fault::IndexOutOfBounds)?;
                        Ok(if *value {
                            taken[idx].1.clone()
                        } else {
                            taken[idx].0.clone()
                        })
                    }
                    Value::Str(text) => {
                        let c = text.chars().nth(i as usize)
                            .ok_or(Fault::IndexOutOfBounds)?;
                        Ok(Value::Char(c))
                    }
                    _ => unreachable!("iterable source"),
                }
            }
            Op::SortNext { list, at, before } => {
                let raw_list = frame.get_reg(*list);
                let src = behind_with_cells(&raw_list, Some(&self.cells))?;
                let Value::Int(at_value, _) = behind_with_cells(
                    &frame.get_reg(*at),
                    Some(&self.cells),
                )? else {
                    unreachable!("sort place is int");
                };
                let Value::Bool(before_value) = behind_with_cells(
                    &frame.get_reg(*before),
                    Some(&self.cells),
                )? else {
                    unreachable!("sort comparison is bool");
                };
                let Value::List(items, _) = &src else {
                    unreachable!("sort target is list");
                };
                let Some(pos_binding) = find_def(graph, *at).and_then(|(op, _)| match op {
                    Op::Load { binding, .. } => Some(*binding),
                    _ => None,
                }) else {
                    unreachable!("sort place is a binding");
                };
                let items = Rc::clone(items);
                let run = frame
                    .sort_runs
                    .entry(pos_binding)
                    .or_insert_with(|| fortis_runtime::sort::SortRun::new(items.borrow().len()));
                let len = items.borrow().len();
                let next = run.next(len, at_value as i64, before_value, |a, m, b| {
                    items.borrow_mut()[a..b].rotate_left(m - a);
                });
                Ok(Value::Int(next as i128, IntWidth::signed(64)))
            }
            Op::Index { base, at } => {
                let owner = behind_with_cells(&frame.get_reg(*base), Some(&self.cells))?;
                let place = behind_with_cells(&frame.get_reg(*at), Some(&self.cells))?;
                if let Value::Map(pairs, types, sorted) = &owner {
                    let place = match types {
                        Some((k, _)) => retag_spelling(place, k, self.program),
                        None => place,
                    };
                    let taken = pairs.borrow();
                    let found = slot(&taken, &place, *sorted)?;
                    if proven_safe {
                        let i = match found {
                            Ok(i) => i,
                            Err(_) => unreachable!("MIR proved the key present"),
                        };
                        return Ok(taken[i].1.clone());
                    }
                    return match found {
                        Ok(i) => Ok(taken[i].1.clone()),
                        Err(_) => Err(Fault::KeyNotFound.into()),
                    };
                }
                let Value::List(items, _) = &owner else {
                    unreachable!("checker saw a list");
                };
                let Value::Int(n, _) = place else {
                    unreachable!("checker saw an integer index");
                };
                let taken = items.borrow();
                if proven_safe {
                    return Ok(taken[n as usize].clone());
                }
                match slot_of(n, taken.len()) {
                    Some(i) => Ok(taken[i].clone()),
                    None => Err(Fault::IndexOutOfBounds
                        .with_detail(Detail::Pair(n, taken.len() as i128))
                        .into()),
                }
            }
            Op::Within { at, list } => {
                let place = behind_with_cells(&frame.get_reg(*at), Some(&self.cells))?;
                let owner = behind_with_cells(&frame.get_reg(*list), Some(&self.cells))?;
                if let Value::Map(pairs, types, sorted) = &owner {
                    let place = match types {
                        Some((k, _)) => retag_spelling(place, k, self.program),
                        None => place,
                    };
                    let has = matches!(slot(&pairs.borrow(), &place, *sorted)?, Ok(_));
                    return Ok(Value::Bool(has));
                }
                if let Value::Range { next, end, through, .. } = &owner {
                    let Value::Int(n, _) = &place else {
                        unreachable!("checker matched range membership");
                    };
                    let inside = if *through {
                        *n >= *next && *n <= *end
                    } else {
                        *n >= *next && *n < *end
                    };
                    return Ok(Value::Bool(inside));
                }
                let (Value::Int(n, _), Value::List(items, _)) = (&place, &owner) else {
                    unreachable!("checker matched within");
                };
                Ok(Value::Bool(slot_of(*n, items.borrow().len()).is_some()))
            }
            Op::Field { base, name } => {
                let raw = frame.get_reg(*base);
                if let Value::Ref(at, path) = &raw
                    && matches!(reg_type(graph, dest), Some(Ty::Ref(_) | Ty::MutRef(_)))
                {
                    let mut next = path.as_ref().clone();
                    if let Some((_, field)) = name.split_once('.') {
                        next.push(Place::Payload(field.to_string()));
                    } else {
                        next.push(Place::Field(name.clone()));
                    }
                    return Ok(Value::Ref(Rc::clone(at), Rc::new(next)));
                }
                let owner = behind_with_cells(&raw, Some(&self.cells))?;
                Ok(field_of_with_cells(&owner, name, Some(&self.cells)))
            }
            // A view field is stored by value here; keep the Ref if a payload copy shows up in profiles.
            Op::Record { name, fields } => {
                let decl = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *name)
                    .expect("checker found type");
                let mut written = std::collections::HashMap::new();
                for (f_name, r) in fields {
                    written.insert(f_name.clone(), behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?);
                }
                let mut laid = Vec::with_capacity(decl.fields.len());
                for f in &decl.fields {
                    let v = match written.remove(&f.name) {
                        Some(v) => v,
                        None => {
                            let idx = method_target
                                .and_then(|k| {
                                    self.unit
                                        .field_defaults
                                        .get(&(k.to_string(), f.name.clone()))
                                })
                                .or_else(|| {
                                    self.unit
                                        .field_defaults
                                        .get(&(name.clone(), f.name.clone()))
                                })
                                .copied()
                                .expect("checker ensured field default");
                            self.traced(Some((caller, span)), |vm| vm.call_body(idx, Vec::new(), None, Vec::new()))?
                        }
                    };
                    laid.push((f.name.clone(), retag(v, &f.ty, self.program)));
                }
                Ok(match decl.kind {
                    TypeKind::Struct => Value::Struct {
                        type_name: name.clone(),
                        fields: laid,
                    },
                    TypeKind::Entity => Value::Entity {
                        type_name: name.clone(),
                        fields: Rc::new(RefCell::new(laid)),
                    },
                    TypeKind::Cell => {
                        let addr = self.cells.create(CellState {
                            type_name: name.clone(),
                            fields: laid,
                            post: Mailbox::default(),
                        });
                        Value::Machine {
                            type_name: name.clone(),
                            addr,
                        }
                    }
                })
            }
            Op::Variant { name, fields } => {
                let (enum_name, variant) = name
                    .split_once('.')
                    .or_else(|| name.split_once("::"))
                    .expect("enum.variant");
                let decl = self
                    .program
                    .enums
                    .iter()
                    .find(|e| e.name == enum_name)
                    .and_then(|e| e.variants.iter().find(|v| v.name == variant));
                let mut laid = Vec::with_capacity(fields.len());
                for (f_name, r) in fields {
                    let got = behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?;
                    let f_ty = decl.and_then(|v| v.fields.iter().find(|f| f.name == *f_name));
                    laid.push((
                        f_name.clone(),
                        match f_ty {
                            Some(f) => retag(got, &f.ty, self.program),
                            None => got,
                        },
                    ));
                }
                if let Some(v_decl) = decl {
                    for f in &v_decl.fields {
                        if !laid.iter().any(|(n, _)| n == &f.name)
                            && let Some(&idx) = self.unit.variant_defaults.get(&(
                                enum_name.to_string(),
                                variant.to_string(),
                                f.name.clone(),
                            ))
                        {
                            let v = self.traced(Some((caller, span)), |vm| vm.call_body(idx, Vec::new(), None, Vec::new()))?;
                            laid.push((f.name.clone(), retag(v, &f.ty, self.program)));
                        }
                    }
                }
                Ok(Value::Variant {
                    enum_name: enum_name.to_string(),
                    variant: variant.to_string(),
                    fields: laid,
                })
            }
            Op::Is { value, variant } => {
                let v = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                let (want_e, want_v) = variant
                    .split_once('.')
                    .or_else(|| variant.split_once("::"))
                    .unwrap_or(("", variant.as_str()));
                Ok(Value::Bool(match &v {
                    Value::Variant { enum_name, variant, .. } => {
                        (want_e.is_empty() || enum_name == want_e) && variant == want_v
                    }
                    _ => false,
                }))
            }
            Op::FnValue { name, captured } => {
                let target = self
                    .unit
                    .body_index(name)
                    .ok_or(Fault::UnresolvedBinding)?;
                let environment = if captured.is_empty() {
                    None
                } else {
                    let mut vals = Vec::with_capacity(captured.len());
                    for r in captured {
                        vals.push(frame.get_reg(*r));
                    }
                    Some(Rc::from(vals))
                };
                Ok(Value::Function { target, environment })
            }
            Op::CallValue { .. } | Op::Call { .. } | Op::MethodCall { .. } => {
                unreachable!("dispatched in exec_op")
            }
            Op::Replace { base, path, value, inserts } => {
                let mut steps = Vec::with_capacity(path.len());
                for p in path {
                    steps.push(match p {
                        Part::Field(n) => Place::Field(n.clone()),
                        Part::Index(r) => Place::Index(behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?),
                    });
                }
                let val = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                if let Some((TraceRoot::Binding(binding), _)) =
                    trace_root(graph, frame, *base, false)
                    && let Some(slot) = frame.bindings.get(&binding).cloned()
                {
                    match &slot {
                        Value::Pinned(at) => {
                            let at = Rc::clone(at);
                            write_at_with_cells(
                                self.program,
                                &at,
                                &steps,
                                val,
                                *inserts,
                                Some(&mut self.cells),
                            )?;
                            return Ok(Value::Pinned(at));
                        }
                        Value::Ref(at, start) => {
                            let at = Rc::clone(at);
                            let start = Rc::clone(start);
                            let mut whole = start.as_ref().clone();
                            whole.extend(steps);
                            write_at_with_cells(
                                self.program,
                                &at,
                                &whole,
                                val,
                                *inserts,
                                Some(&mut self.cells),
                            )?;
                            return Ok(Value::Ref(at, start));
                        }
                        _ => {}
                    }
                }
                let mut owner = behind_with_cells(&frame.get_reg(*base), Some(&self.cells))?;
                descend_with_cells(self.program, &mut owner, &steps, val, *inserts, Some(&mut self.cells))?;
                Ok(owner)
            }
            Op::WriteThrough { ptr, path, value, inserts } => {
                let mut steps = Vec::with_capacity(path.len());
                for p in path {
                    steps.push(match p {
                        Part::Field(n) => Place::Field(n.clone()),
                        Part::Index(r) => Place::Index(behind_with_cells(&frame.get_reg(*r), Some(&self.cells))?),
                    });
                }
                let val = behind_with_cells(&frame.get_reg(*value), Some(&self.cells))?;
                let p = behind_with_cells(&frame.get_reg(*ptr), Some(&self.cells))?;
                let Value::Ptr { at, path: base_path } = &p else {
                    unreachable!("checker saw a pointer");
                };
                let mut whole = base_path.as_ref().clone();
                whole.extend(steps);
                write_at_with_cells(self.program, at, &whole, val, *inserts, Some(&mut self.cells))?;
                Ok(Value::Unit)
            }
            Op::Arena { cap, site } => {
                let cap_val = behind_with_cells(&frame.get_reg(*cap), Some(&self.cells))?;
                let Value::Resource(n) = cap_val else {
                    unreachable!("checker asked for bytes");
                };
                let label = find_def(graph, *site).map(|(_, sp)| sp).unwrap_or(span);
                usize::try_from(n).map_err(|_| {
                    Fault::ArenaExhausted.located(label).with_detail(Detail::Arena(label))
                })?;
                let _ = behind_with_cells(&frame.get_reg(*site), Some(&self.cells))?;
                let store = Rc::new(RefCell::new(Store {
                    slots: Vec::new(),
                    costs: Vec::new(),
                    types: Vec::new(),
                    alive: true,
                    left: n,
                    label,
                }));
                let arena_region = match block.end {
                    fortis_graph::End::Goto(body) => graph.blocks[body.0 as usize].region,
                    _ => block.region,
                };
                arenas.push((arena_region, Rc::clone(&store)));
                Ok(Value::Arena(store))
            }
            Op::Create { name, args } => {
                let d = self
                    .program
                    .types
                    .iter()
                    .find(|t| t.name == *name)
                    .expect("checker found cell type");
                let mut vals = Vec::with_capacity(args.len());
                for r in args {
                    vals.push(frame.get_reg(*r));
                }
                self.build_type(d, name, vals, Some((caller, span)))
            }
            Op::Message { letter, base, name, args } => {
                let cell = behind_with_cells(&frame.get_reg(*base), Some(&self.cells))?;
                let mut vals = Vec::with_capacity(args.len());
                for r in args {
                    vals.push(frame.get_reg(*r));
                }
                let msg = Letter {
                    handler: name.clone(),
                    args: vals,
                };
                match letter {
                    GraphLetter::Ask => self.cell_answer(caller, &cell, msg, span),
                    GraphLetter::Post => {
                        self.cell_deliver(&cell, msg)?;
                        Ok(Value::Unit)
                    }
                    GraphLetter::Emit => {
                        if let Some(top) = self.held_letters.last_mut() {
                            top.push((cell, msg));
                        }
                        Ok(Value::Unit)
                    }
                }
            }
            Op::Drain { cell, explicit } => {
                let mut c = behind_with_cells(&frame.get_reg(*cell), Some(&self.cells))?;
                if *explicit {
                    self.cell_stop(&c)?;
                } else {
                    while matches!(c, Value::Opt(_)) {
                        match c.take_opt() {
                            Some(Opt::Some(inner)) => c = *inner,
                            _ => return Ok(Value::Unit),
                        }
                    }
                    if let Some((_, addr)) = cell_handle(&c)
                        && self.cells.is_alive(addr)
                    {
                        self.stop_addr_implicit(addr, true)?;
                    }
                }
                Ok(Value::Unit)
            }
        }
    }

    fn make_addr(&self, graph: &Graph, frame: &mut Frame, op: UnOp, value: Reg) -> Outcome<Value> {
        if let Some((root, steps)) = trace_root(graph, frame, value, true) {
            match root {
                TraceRoot::Binding(binding) => {
                    let slot = frame.bindings.get_mut(&binding).ok_or(Fault::UnresolvedBinding)?;
                    if let (UnOp::Addr, Value::Cell { type_name, addr }) = (op, &*slot)
                        && steps.is_empty()
                    {
                        return Ok(Value::Addr {
                            type_name: type_name.clone(),
                            addr: *addr,
                        });
                    }
                    let at = pin_binding(slot);
                    reach_with_cells(&at.borrow(), &steps, Some(&self.cells))?;
                    return Ok(Value::Ptr {
                        at,
                        path: Rc::new(steps),
                    });
                }
                TraceRoot::Ptr(ptr) => {
                    let Value::Ptr { at, path } = &ptr else {
                        unreachable!("checker saw pointer under *");
                    };
                    let mut whole = path.as_ref().clone();
                    whole.extend(steps);
                    reach_with_cells(&at.borrow(), &whole, Some(&self.cells))?;
                    return Ok(Value::Ptr {
                        at: Rc::clone(at),
                        path: Rc::new(whole),
                    });
                }
            }
        }
        let v = behind_with_cells(&frame.get_reg(value), Some(&self.cells))?;
        let at = Rc::new(RefCell::new(v));
        Ok(Value::Ptr {
            at,
            path: Rc::new(Vec::new()),
        })
    }

    fn make_ref_from_reg(&self, graph: &Graph, frame: &mut Frame, base: Reg) -> Outcome<Value> {
        if let Some((TraceRoot::Binding(binding), steps)) =
            trace_root(graph, frame, base, false)
        {
            let slot = frame.bindings.get_mut(&binding).ok_or(Fault::UnresolvedBinding)?;
            if let Value::Ref(at, start) = slot {
                let mut whole = start.as_ref().clone();
                whole.extend(steps);
                reach_with_cells(&at.borrow(), &whole, Some(&self.cells))?;
                return Ok(Value::Ref(Rc::clone(at), Rc::new(whole)));
            }
            let at = pin_binding(slot);
            reach_with_cells(&at.borrow(), &steps, Some(&self.cells))?;
            return Ok(Value::Ref(at, Rc::new(steps)));
        }
        let v = behind_with_cells(&frame.get_reg(base), Some(&self.cells))?;
        Ok(Value::Ref(Rc::new(RefCell::new(v)), Rc::new(Vec::new())))
    }

    fn exec_method(
        &mut self,
        caller: &str,
        graph: &Graph,
        frame: &mut Frame,
        base: Reg,
        name: &str,
        args: &[Reg],
        span: Span,
        method_target: Option<&str>,
        dest: Reg,
    ) -> Outcome<Value> {
        if matches!(name, "ref" | "mut_ref") && args.is_empty() {
            return self.make_ref_from_reg(graph, frame, base);
        }
        let owner = behind_with_cells(&frame.get_reg(base), Some(&self.cells))?;
        let mut vals = Vec::with_capacity(args.len());
        for r in args {
            vals.push(frame.get_reg(*r));
        }

        // Internal lowering-synthesized rollback and early-exit methods.
        match name {
            "cut~" => {
                let Value::List(items, _) = &owner else {
                    unreachable!("cut~ on list");
                };
                let Value::Int(n, _) = vals[0] else {
                    unreachable!("cut~ len is int");
                };
                items.borrow_mut().truncate(n.max(0) as usize);
                return Ok(Value::Unit);
            }
            "find~" => {
                let Value::Map(pairs, types, sorted) = &owner else {
                    unreachable!("find~ on map");
                };
                let key = behind_with_cells(&vals[0], Some(&self.cells))?;
                let key = match types {
                    Some((k, _)) => retag_spelling(key, k, self.program),
                    None => key,
                };
                let idx = match slot(&pairs.borrow(), &key, *sorted)? {
                    Ok(i) => i as i128,
                    Err(i) => {
                        if *sorted {
                            !(i as i128)
                        } else {
                            -1
                        }
                    }
                };
                return Ok(Value::Int(idx, IntWidth::signed(64)));
            }
            "swap~" => {
                let Value::Map(pairs, types, sorted) = &owner else {
                    unreachable!("swap~ on map");
                };
                let key = behind_with_cells(&vals[0], Some(&self.cells))?;
                let val = behind_with_cells(&vals[1], Some(&self.cells))?;
                let (key, val) = match types {
                    Some((k, v)) => (
                        retag_spelling(key, k, self.program),
                        retag_spelling(val, v, self.program),
                    ),
                    None => (key, val),
                };
                let idx = slot(&pairs.borrow(), &key, *sorted)?;
                let mut taken = pairs.borrow_mut();
                return match idx {
                    Ok(i) => {
                        let old = std::mem::replace(&mut taken[i].1, val);
                        Ok(Value::Opt(Opt::Some(Box::new(old))))
                    }
                    Err(i) => {
                        if *sorted {
                            taken.insert(i, (key, val));
                        } else {
                            taken.push((key, val));
                        }
                        Ok(absent(Reason::KeyNotFound))
                    }
                };
            }
            "take~" => {
                let Value::Map(pairs, types, sorted) = &owner else {
                    unreachable!("take~ on map");
                };
                let key = behind_with_cells(&vals[0], Some(&self.cells))?;
                let key = match types {
                    Some((k, _)) => retag_spelling(key, k, self.program),
                    None => key,
                };
                let mut taken = pairs.borrow_mut();
                return match slot(&taken, &key, *sorted)? {
                    Ok(i) => {
                        let (_, value) = taken.remove(i);
                        Ok(Value::Opt(Opt::Some(Box::new(value))))
                    }
                    Err(_) => Ok(absent_at_sites(
                        Reason::KeyNotFound,
                        span,
                        &self.checked.sites,
                    )),
                };
            }
            "back~" => {
                let Value::Map(pairs, _, sorted) = &owner else {
                    unreachable!("back~ on map");
                };
                let Value::Int(idx, _) = vals[0] else {
                    unreachable!("back~ index is int");
                };
                let mut old = vals[1].clone();
                let mut taken = pairs.borrow_mut();
                if idx >= 0 {
                    if let Some(Opt::Some(prev)) = old.take_opt()
                        && let Some(slot) = taken.get_mut(idx as usize)
                    {
                        slot.1 = *prev;
                    }
                } else if *sorted {
                    let at = (!idx) as usize;
                    if at < taken.len() {
                        taken.remove(at);
                    }
                } else {
                    taken.pop();
                }
                return Ok(Value::Unit);
            }
            "cause~" => {
                let mut owner = owner;
                let cause = match owner.take_opt() {
                    Some(Opt::Fault { cause, .. })
                    | Some(Opt::Empty(cause)) => cause,
                    _ => Cause::named(UNPLACED),
                };
                return Ok(Value::Cause(cause));
            }
            "leave~" => {
                return Ok(owner);
            }
            "copy~" => {
                return Ok(copy_whole(&owner));
            }
            _ => {}
        }

        if matches!(owner, Value::Int(..) | Value::Float(..) | Value::Dec(_)) {
            return arith_method(owner, name, vals, span, &self.checked.sites);
        }
        if name == "copy"
            && vals.is_empty()
            && matches!(
                owner,
                Value::Struct { .. }
                    | Value::Variant { .. }
                    | Value::Opt(_)
                    | Value::Str(_)
                    | Value::Function { .. }
            )
            && !own_method(self.program, &owner, name)
        {
            return Ok(copy_whole(&owner));
        }
        if matches!(owner, Value::Opt(_)) {
            let mut owner = owner;
            let inside = owner.take_opt().expect("checker saw `~T`");
            return match (name, inside) {
                (_, Opt::Some(v)) => Ok(*v),
                ("or", Opt::Empty(_) | Opt::Fault { .. }) => {
                    Ok(vals.remove(0))
                }
                (
                    "or_stop",
                    Opt::Empty(cause) | Opt::Fault { cause, .. },
                ) => {
                    let detail = match find_def(graph, args[0]) {
                        Some((Op::Const(t), msg_span))
                            if t.starts_with('"') && t.ends_with('"') && t.len() >= 2 =>
                        {
                            Detail::Literal(msg_span)
                        }
                        _ => match &vals[0] {
                            Value::Str(s) => Detail::Said(said_index(s)),
                            _ => Detail::None,
                        },
                    };
                    Err(Fault::ExpectationFailed
                        .located(span)
                        .with_detail(detail)
                        .because_with(cause, &self.checked.sites)
                        .into())
                }
                _ => unreachable!("checker knows ~T methods"),
            };
        }
        if matches!(owner, Value::List(..)) {
            return list_method_with_sites(
                self.program,
                &owner,
                name,
                vals,
                span,
                Some(&self.checked.sites),
            );
        }
        if matches!(owner, Value::Map(..)) {
            let vals = self.values_behind(vals)?;
            return map_method(self.program, &owner, name, vals, span, &self.checked.sites);
        }
        if matches!(owner, Value::Arena(_) | Value::Span { .. }) {
            let element = match reg_type(graph, dest) {
                Some(Ty::Span(item) | Ty::MutSpan(item)) => Some((**item).clone()),
                _ => None,
            };
            return crate::arena_method_with_layout(
                self.program,
                owner,
                name,
                vals,
                element,
                Some(self.layout),
                span,
                &self.checked.sites,
            );
        }
        if let Value::Str(text) = &owner {
            if name == "len" {
                return Ok(Value::Int(text.chars().count() as i128, IntWidth::signed(64)));
            }
            unreachable!("checker knows string methods: {name}");
        }
        let type_name = match &owner {
            Value::Struct { type_name, .. }
            | Value::Entity { type_name, .. }
            | Value::Machine { type_name, .. }
            | Value::Cell { type_name, .. }
            | Value::Addr { type_name, .. } => type_name.clone(),
            _ => unreachable!("checker ensured receiver has methods"),
        };
        self.call_user_method_at(&owner, &type_name, name, vals, span, method_target, Some((caller, span)))
    }

    pub(super) fn call_user_method_at(
        &mut self,
        owner: &Value,
        type_name: &str,
        name: &str,
        args: Vec<Value>,
        _span: Span,
        method_target: Option<&str>,
        caller: Option<(&str, Span)>,
    ) -> Outcome<Value> {
        let full = match method_target {
            Some(target) => target.to_string(),
            None => format!("{type_name}.{name}"),
        };
        let idx = self
            .unit
            .body_index(&full)
            .ok_or(Fault::UnresolvedBinding)?;
        let is_cell = matches!(
            owner,
            Value::Cell { .. } | Value::Addr { .. } | Value::Machine { .. }
        );
        let recv = if is_cell {
            machine_of(owner)
        } else {
            owner.clone()
        };
        if is_cell && self.unit.body(idx).is_atomic {
            return self.cell_turn(caller, &recv, idx, args);
        }
        self.traced(caller, |vm| vm.call_body(idx, args, Some(recv), Vec::new()))
    }
}
