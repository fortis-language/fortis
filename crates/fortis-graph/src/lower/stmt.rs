use super::*;
use super::core::{fits_shape, opt_depth};

impl<'a> Lower<'a> {
    fn assignment_is_mut_ref(&self, a: &AssignStmt) -> bool {
        match self.active_bound() {
            Some(bound) => self.meta.types.get(a.root_id)
                .is_some_and(|ty| matches!(substituted(ty, bound), Ty::MutRef(_))),
            None => (self.mut_ref)(a.name_span),
        }
    }

    /// Lowers a branch condition jumping directly to `yes` or `no`.
    ///
    /// `&&` and `||` short-circuit as control flow without materializing a boolean
    /// value.
    pub(super) fn lower_cond(
        &mut self,
        e: &Expr,
        then: BlockId,
        other: BlockId,
    ) -> Result<(), Untranslated> {
        let ExprKind::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            left,
            right,
        } = &e.kind
        else {
            let cond = self.lowered(e)?;
            self.seal_with(End::Branch { cond, then, other });
            return Ok(());
        };
        let rest = self.opened();
        if *op == BinOp::And {
            self.lower_cond(left, rest, other)?;
        } else {
            self.lower_cond(left, then, rest)?;
        }
        self.switch_to(rest);
        self.lower_cond(right, then, other)
    }

    /// Finishes a body whose result is `() ~ Δ`: falling off the end
    /// returns the unit success wrapped into the declared result type.
    pub(super) fn finish_body(&mut self, span: Span) {
        if self.is_closed() {
            return;
        }
        let Some(res) = self.result.clone() else {
            return;
        };
        if let Ty::Optional(inner, _) = &res
            && **inner == Ty::Unit
        {
            let unit = self.fresh();
            self.lay(Instr::Set {
                dest: unit,
                op: Op::Const("unit".to_string()),
                span,
            });
            self.set_reg_ty(unit, Ty::Unit);
            let wrapped = self.wrap_n(unit, 1, span, &res);
            self.return_with(Some(wrapped), span);
        }
    }

    pub(super) fn lower_block(
        &mut self,
        block: &TreeBlock,
    ) -> Result<(), Untranslated> {
        self.cell_frames.push(Vec::new());
        let res = (|| {
            for s in &block.statements {
                self.lower_stmt(s)?;
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            Ok(())
        })();
        self.cell_frames.pop();
        res
    }

    pub(super) fn lower_stmt(&mut self, s: &Stmt) -> Result<(), Untranslated> {
        match s {
            Stmt::Undo(b) => {
                if self.in_compensation > 0 {
                    return Ok(());
                }
                let slot = self
                    .undo_plan
                    .get(&b.id)
                    .cloned()
                    .ok_or(Untranslated(b.span))?;
                self.active_undo.insert(slot.action_index, self.region);
                if let Some(frame) = self.frames.last() {
                    if frame.local
                        && let Some(key) = frame.key
                    {
                        let here = self.here();
                        self.record_arming(here, key, b.span);
                    }
                }
                if let Some(frame) = self.frames.last_mut() {
                    frame.epoch += 1;
                    frame.segment = 0;
                }
            }
            Stmt::Fn(f) => {
                let name = self.lift(f, Vec::new());
                if let Some(id) = self
                    .resolution
                    .declared_at(f.name_span, &f.name)
                {
                    self.lifted.insert(id, name.clone());
                }
            }
            Stmt::Discard(e) if self.meta.is_reset(e.id) => {
                let (deref, name, name_span, path) = fortis_tree::as_place_or_deref(e)
                    .ok_or(Untranslated(e.span))?;
                let write = Stmt::Assign(fortis_tree::AssignStmt {
                    id: fortis_tree::NodeId::DUMMY,
                    start: name_span,
                    root_id: if deref.is_none() && path.is_empty() {
                        e.id
                    } else {
                        fortis_tree::NodeId::DUMMY
                    },
                    name,
                    name_span,
                    deref: deref.map(Box::new),
                    path,
                    op: None,
                    ends: Vec::new(),
                    value: Expr::new(ExprKind::Empty, e.span),
                });
                self.lower_stmt(&write)?;
            }
            Stmt::Let(let_stmt) => {
                let binding = self
                    .resolution
                    .declared_at(let_stmt.name_span, &let_stmt.name)
                    .ok_or(Untranslated(let_stmt.name_span))?;
                let prev_bound = self.bound_create;
                self.bound_create =
                    Self::create_expr_span(&let_stmt.value);
                let prev_role = self.store_target;
                self.store_target = Some((binding, StoreRole::BindByType));
                let res = self.lower_into(
                    binding,
                    &let_stmt.name,
                    let_stmt.name_span,
                    &let_stmt.value,
                );
                self.store_target = prev_role;
                res?;
                self.bound_create = prev_bound;
                let moved = self.moved_cell_source(&let_stmt.value);
                self.register_cell(
                    binding,
                    &let_stmt.name,
                    let_stmt.name_span,
                    moved,
                );
            }
            Stmt::Assign(a) if a.deref.is_some() => {
                let ptr = a
                    .deref
                    .as_deref()
                    .ok_or(Untranslated(a.name_span))?;
                self.lower_deref_write(a, ptr)?
            }
            Stmt::Assign(a)
                if !a.path.is_empty()
                    || (a.op.is_none()
                        && self.assignment_is_mut_ref(a)) =>
            {
                self.lower_part_write(a)?
            }
            Stmt::Assign(a) => {
                let binding = self
                    .resolution
                    .use_at(a.name_span)
                    .ok_or(Untranslated(a.name_span))?;
                let prev_role = self.store_target;
                self.store_target = Some((binding, StoreRole::Assign));
                let res = if let Some(op) = a.op {
                    self.lower_compound_whole(a, binding, op)
                } else {
                    self.lower_into(
                        binding,
                        &a.name,
                        a.name_span,
                        &a.value,
                    )
                };
                self.store_target = prev_role;
                res?;
            }
            Stmt::Expr(e) => {
                self.lower_expr_stmt(e, Access::Read)?;
            }
            Stmt::Discard(e)
                if matches!(
                    &e.kind,
                    ExprKind::ChainCall { block, .. }
                        if !block.body.tail
                ) =>
            {
                self.chain_stmt(e)?
            }
            Stmt::Discard(e) => {
                if let ExprKind::Match(m) = &e.kind {
                    if let ExprKind::Block(b) = &m.scrutinee.kind {
                        self.match_block_into(None, e, m, b)?;
                    } else {
                        self.match_into(None, m)?;
                    }
                } else if let ExprKind::Arena(a) = &e.kind {
                    self.arena_into(None, a)?;
                } else if let ExprKind::Block(b) = &e.kind {
                    self.block_into(None, b)?;
                } else {
                    let use_as = if matches!(e.kind, ExprKind::Name(_)) {
                        Access::Give
                    } else { Access::Read };
                    self.lowered_as(e, use_as)?;
                }
            }
            Stmt::Return(r) => {
                if r.local && self.local_frame().is_some() {
                    let frame = self
                        .local_frame()
                        .expect("checked just above");
                    let subject_ty = frame
                        .subject_ty
                        .clone()
                        .ok_or(Untranslated(r.span))?;
                    let value = match &r.value {
                        Some(e)
                            if matches!(e.kind, ExprKind::Empty) =>
                        {
                            let reg = self.fresh();
                            let op = self.empty_op(e.span);
                            self.lay(Instr::Set {
                                dest: reg,
                                op,
                                span: e.span,
                            });
                            self.set_reg_ty(reg, subject_ty);
                            Some(reg)
                        }
                        Some(e) => {
                            let reg =
                                self.lowered_as(e, Access::Give)?;
                            self.set_reg_ty(reg, subject_ty);
                            Some(reg)
                        }
                        None => None,
                    };
                    self.local_fail_edge(value, r.span)?;
                    return Ok(());
                }
                let place = match &r.value {
                    Some(e) => {
                        let access = if self.cell_return {
                            Access::ReturnCell
                        } else {
                            Access::Give
                        };
                        let mut reg = self.lowered_as(e, access)?;
                        if let Some(res_ty) = self.result.clone()
                        {
                            let cur = self
                                .reg_types
                                .get(reg.0 as usize)
                                .and_then(Option::as_ref)
                                .cloned()
                                .or_else(|| {
                                    let def_load = self.blocks[self.at].instrs.iter().find_map(|i| match i {
                                        Instr::Set {
                                            dest,
                                            op: Op::Load { binding, .. },
                                            ..
                                        } if *dest == reg => Some(*binding),
                                        _ => None,
                                    });
                                    def_load.and_then(|b| {
                                        self.stepped.iter().find(|s| s.binding == b).and_then(|s| {
                                            self.ty_at(s.step)
                                        })
                                    })
                                });
                            if let Some(cur_ty) = cur {
                                if let Some(fitted) = self.fit(
                                    reg,
                                    &res_ty,
                                    e.span,
                                ) {
                                    reg = fitted;
                                } else {
                                    let res_behind = res_ty.behind();
                                    let cur_behind = cur_ty.behind();
                                    let mut need = None;
                                    if let Ty::Optional(inner, _) = res_behind {
                                        let mut depth = 0usize;
                                        let mut opt: &Ty = inner.as_ref();
                                        loop {
                                            if fits_shape(cur_behind, opt) {
                                                need = Some(depth + 1);
                                                break;
                                            }
                                            if let Ty::Optional(next, _) = opt {
                                                depth += 1;
                                                opt = next;
                                            } else {
                                                break;
                                            }
                                        }
                                    }
                                    let wraps = need.unwrap_or_else(|| {
                                        opt_depth(res_behind).saturating_sub(opt_depth(cur_behind))
                                    });
                                    if wraps > 0
                                        && !matches!(e.kind, ExprKind::Empty)
                                    {
                                        reg = self.wrap_n(reg, wraps, e.span, &res_ty);
                                    }
                                }
                            }
                        }
                        Some(reg)
                    }
                    None => {
                        if let Some(res_ty) = self.result.clone()
                            && let Ty::Optional(inner, _) =
                                &res_ty
                            && **inner == Ty::Unit
                        {
                            let unit = self.fresh();
                            self.lay(Instr::Set {
                                dest: unit,
                                op: Op::Const(
                                    "unit".to_string(),
                                ),
                                span: r.span,
                            });
                            self.set_reg_ty(unit, Ty::Unit);
                            let wrapped = self.wrap_n(
                                unit,
                                1,
                                r.span,
                                &res_ty,
                            );
                            Some(wrapped)
                        } else {
                            None
                        }
                    }
                };
                self.leave_walks(0)?;
                let fault_only = match &r.value {
                    Some(v) => matches!(
                        v.kind,
                        ExprKind::Empty | ExprKind::Fault(_)
                    ),
                    None => false,
                };
                if (self.typed.is_none()
                    || matches!(self.result, Some(Ty::Optional(..))))
                    && let (Some(value), false) =
                        (place, self.armed.is_empty())
                {
                    let at = Span::new(r.span.file, r.span.start,
                    r.span.start);
                    let kept = self.minted();
                    self.lay(Instr::Store {
                        binding: kept,
                        name: "held".to_string(),
                        value,
                        span: at,
                    });
                    let has = self.has_value(value, at);
                    let full = self.opened();
                    let empty = self.opened();
                    self.seal_with(End::Branch {
                        cond: has,
                        then: full,
                        other: empty,
                    });
                    self.switch_to(empty);
                    self.run_armed_range(0, Some((kept, at)))?;
                    self.close_cells(0);
                    let gone = self.read_minted(kept, "held", at);
                    self.return_with(Some(gone), r.span);
                    self.switch_to(full);
                    self.close_cells(0);
                    if !fault_only {
                        self.record_success_exit(r.span);
                    }
                    let kept_value = self.read_minted(kept,
                    "held", at);
                    self.return_with(Some(kept_value), r.span);
                    return Ok(());
                }
                if let (Some(value), true) =
                    (place, self.close_makes_blocks())
                {
                    let at = Span::new(
                        r.span.file,
                        r.span.start,
                        r.span.start,
                    );
                    let kept = self.minted();
                    self.lay(Instr::Store {
                        binding: kept,
                        name: "held".to_string(),
                        value,
                        span: at,
                    });
                    self.close_cells(0);
                    if !fault_only {
                        self.record_success_exit(r.span);
                    }
                    let kept_value = self.read_minted(kept,
                    "held", at);
                    self.return_with(Some(kept_value), r.span);
                    return Ok(());
                }
                self.close_cells(0);
                if !fault_only {
                    self.record_success_exit(r.span);
                }
                self.return_with(place, r.span);
            }
            Stmt::Post(e) | Stmt::Emit(e) => {
                let letter = if matches!(s, Stmt::Post(_)) {
                    Letter::Post
                } else {
                    Letter::Emit
                };
                let op = self.letter(letter, e)?;
                let sent = self.fresh();
                self.lay(Instr::Set {
                    dest: sent,
                    op,
                    span: e.span,
                });
            }
            Stmt::Drain(e) => {
                let cell = self.lowered(e)?;
                let stopped = self.fresh();
                self.lay(Instr::Set {
                    dest: stopped,
                    op: Op::Drain {
                        cell,
                        explicit: true,
                    },
                    span: e.span,
                });
                if matches!(e.kind, ExprKind::Name(_)) {
                    if let Some(id) = self.resolution.use_at(e.span) {
                        self.drop_cell_anywhere(id);
                    }
                }
            }
            Stmt::Assert(e) | Stmt::Invariant(e) => {
                let cond = self.lowered(e)?;
                let held = self.fresh();
                self.lay(Instr::Set {
                    dest: held,
                    op: Op::Assert(cond),
                    span: e.span,
                });
            }
            Stmt::If(if_stmt) => self.lower_if(if_stmt)?,
            Stmt::While(loop_stmt) => self.lower_while(loop_stmt)?,
            Stmt::For(for_stmt) => self.lower_for(for_stmt)?,
            Stmt::Break(span) => match self.loops.last() {
                Some(l) => {
                    let after = l.after;
                    let cell_depth = l.cell_depth;
                    let word = l.depth;
                    let frame_depth = l.frame_depth;
                    let crossed: Vec<Frame> = self
                        .frames
                        .get(frame_depth..)
                        .map(|f| f.to_vec())
                        .unwrap_or_default();
                    let keys: Vec<NodeId> = crossed
                        .iter()
                        .filter(|f| f.local)
                        .filter_map(|f| f.key)
                        .collect();
                    let from = crossed.first().map(|f| f.armed_from);
                    self.leave_walks(word)?;
                    if let Some(from) = from {
                        self.run_armed_range(from, None)?;
                    }
                    self.close_cells(cell_depth);
                    self.record_exit_frames(keys, *span);
                    self.seal_with(End::Goto(after));
                }
                None => return Err(Untranslated(*span)),
            },
            Stmt::Continue(span) => match self.loops.last() {
                Some(l) => {
                    let again = l.again;
                    let cell_depth = l.cell_depth;
                    let own = usize::from(l.walk.is_some());
                    let word = l.depth + own;
                    let frame_depth = l.frame_depth;
                    let crossed: Vec<Frame> = self
                        .frames
                        .get(frame_depth..)
                        .map(|f| f.to_vec())
                        .unwrap_or_default();
                    let keys: Vec<NodeId> = crossed
                        .iter()
                        .filter(|f| f.local)
                        .filter_map(|f| f.key)
                        .collect();
                    let from = crossed.first().map(|f| f.armed_from);
                    self.leave_walks(word)?;
                    if let Some(from) = from {
                        self.run_armed_range(from, None)?;
                    }
                    self.close_cells(cell_depth);
                    self.record_exit_frames(keys, *span);
                    self.seal_with(End::Goto(again));
                }
                None => return Err(Untranslated(*span)),
            },
        }
        Ok(())
    }

    /// Lowers a path assignment: `p::x = 9`, `xs[i] = 9`, `p::inner::n = 9`.
    ///
    /// Evaluates path indices first, then the right-hand side, and loads the root
    /// binding last immediately before the store so overwrite freeing does not treat
    /// the replaced value as dead before `Replace` consumes it.
    pub(super) fn lower_part_write(
        &mut self,
        a: &AssignStmt,
    ) -> Result<(), Untranslated> {
        let binding = self
            .resolution
            .use_at(a.name_span)
            .ok_or(Untranslated(a.name_span))?;
        if let Some(op) = a.op {
            return self.lower_part_compound(a, binding, op);
        }
        let inserts = matches!(a.path.last(), Some(Step::Index(_)));
        let mut all: Vec<&Expr> = a
            .path
            .iter()
            .filter_map(|step| match step {
                Step::Index(at) => Some(at),
                Step::Field(..) => None,
            })
            .collect();
        all.push(&a.value);
        let len = all.len();
        let mut got = self.operands_as(
            &all,
            |i| {
                if i + 1 == len || (inserts && i + 2 == len) {
                    Access::Give
                } else {
                    Access::Read
                }
            },
            false,
        )?;
        let value = got.pop().ok_or(Untranslated(a.name_span))?;
        let mut keys = got.into_iter();
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    keys.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        let base = self.load_root(binding, a);
        let replaced = self.fresh();
        self.lay(Instr::Set {
            dest: replaced,
            op: Op::Replace {
                base,
                path,
                value,
                inserts,
            },
            span: a.name_span,
        });
        if !a.path.is_empty() {
            self.lay_store_as(
                StoreRole::Assign,
                Instr::Store {
                    binding,
                    name: a.name.clone(),
                    value: replaced,
                    span: a.name_span,
                },
            );
        }
        Ok(())
    }

    /// Lowers a write through a pointer: `*p = v`, `(*p).x = v`, `(*p)[i] = v`.
    pub(super) fn lower_deref_write(
        &mut self,
        a: &AssignStmt,
        ptr_expr: &Expr,
    ) -> Result<(), Untranslated> {
        if let Some(op) = a.op {
            return self.lower_deref_compound(a, ptr_expr, op);
        }
        let inserts = matches!(a.path.last(), Some(Step::Index(_)));
        let mut all: Vec<&Expr> = vec![ptr_expr];
        for step in &a.path {
            if let Step::Index(at) = step {
                all.push(at);
            }
        }
        all.push(&a.value);
        let len = all.len();
        let mut got = self.operands_as(
            &all,
            |i| {
                if i == 0 {
                    Access::Read
                } else if i + 1 == len || (inserts && i + 2 == len) {
                    Access::Give
                } else {
                    Access::Read
                }
            },
            false,
        )?;
        let value = got.pop().ok_or(Untranslated(a.name_span))?;
        let mut iter = got.into_iter();
        let ptr = iter.next().ok_or(Untranslated(a.name_span))?;
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    iter.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::WriteThrough {
                ptr,
                path,
                value,
                inserts,
            },
            span: a.name_span,
        });
        Ok(())
    }

    /// Lowers a compound assignment `x op= y` reading and writing one binding.
    pub(super) fn lower_compound_whole(
        &mut self,
        a: &AssignStmt,
        binding: BindingId,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let current = self.load_root(binding, a);
        self.place_use(current, Access::Read, a.name_span);
        let value = self.lowered_as(&a.value, Access::Give)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        self.lay(Instr::Store {
            binding,
            name: a.name.clone(),
            value: sum,
            span: a.name_span,
        });
        Ok(())
    }

    /// Lowers `p::x op= y`, evaluating path indices once and reusing them for both the
    /// read and the write.
    pub(super) fn lower_part_compound(
        &mut self,
        a: &AssignStmt,
        binding: BindingId,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let keys = self.operands(&index_exprs(a))?;
        let path = self.parts(keys, a)?;
        let base = self.load_root(binding, a);
        let current = self.read_place(base, a, &path);
        self.place_use(current, Access::Read, a.name_span);
        let value = self.lowered_as(&a.value, Access::Give)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        let base = self.load_root(binding, a);
        let replaced = self.fresh();
        self.lay(Instr::Set {
            dest: replaced,
            op: Op::Replace {
                base,
                path,
                value: sum,
                inserts: false,
            },
            span: a.name_span,
        });
        self.lay_store_as(
            StoreRole::Assign,
            Instr::Store {
                binding,
                name: a.name.clone(),
                value: replaced,
                span: a.name_span,
            },
        );
        Ok(())
    }

    /// Lowers `(*p).x op= y`, evaluating the pointer and path indices once.
    pub(super) fn lower_deref_compound(
        &mut self,
        a: &AssignStmt,
        ptr_expr: &Expr,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let mut all = vec![ptr_expr];
        all.extend(index_exprs(a));
        let mut got = self.operands(&all)?;
        let mut iter = got.drain(..);
        let ptr = iter.next().ok_or(Untranslated(a.name_span))?;
        let path = self.parts(iter.collect(), a)?;
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::Unary {
                op: UnOp::Deref,
                value: ptr,
            },
            span: a.name_span,
        });
        let current = self.read_place(dest, a, &path);
        self.place_use(current, Access::Read, a.name_span);
        let value = self.lowered_as(&a.value, Access::Give)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::WriteThrough {
                ptr,
                path,
                value: sum,
                inserts: false,
            },
            span: a.name_span,
        });
        Ok(())
    }

    /// Loads the root binding of a write (called twice for compound updates: once to
    /// compute the value, once immediately before replacement).
    pub(super) fn load_root(&mut self, binding: BindingId, a: &AssignStmt) -> Reg
    {
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::Load {
                binding,
                name: a.name.clone(),
            },
            span: a.name_span,
        });
        dest
    }

    /// Reads a place along an already-evaluated path, preserving each step's span.
    pub(super) fn read_place(
        &mut self,
        mut base: Reg,
        a: &AssignStmt,
        path: &[Part],
    ) -> Reg {
        for (i, part) in path.iter().enumerate() {
            let dest = self.fresh();
            let op = match part {
                Part::Field(name) => Op::Field {
                    base,
                    name: name.clone(),
                },
                Part::Index(at) => Op::Index { base, at: *at },
            };
            let end = a.ends.get(i).copied().unwrap_or(a.name_span);
            self.lay(Instr::Set {
                dest,
                op,
                span: a.name_span.to(end),
            });
            base = dest;
        }
        base
    }

    /// Builds write-path segments from evaluated index registers.
    pub(super) fn parts(
        &mut self,
        keys: Vec<Reg>,
        a: &AssignStmt,
    ) -> Result<Vec<Part>, Untranslated> {
        let mut keys = keys.into_iter();
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    keys.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        Ok(path)
    }

    /// Lowers a statement-form expression whose result is not bound.
    /// Keeps `fallback` access for ordinary expressions.
    pub(super) fn lower_expr_stmt(
        &mut self,
        e: &Expr,
        fallback: Access,
    ) -> Result<(), Untranslated> {
        match &e.kind {
            ExprKind::ChainCall { .. } => self.chain_stmt(e),
            ExprKind::Match(m) => {
                if let ExprKind::Block(b) = &m.scrutinee.kind {
                    self.match_block_into(None, e, m, b)
                } else {
                    self.match_into(None, m)
                }
            }
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_into(
                e.id,
                None,
                base,
                *op,
                head,
                (*op_span, e.span),
                None,
            ),
            ExprKind::Arena(a) => self.arena_into(None, a),
            ExprKind::Block(b) => self.block_into(None, b),
            _ => {
                self.lowered_as(e, fallback)?;
                Ok(())
            }
        }
    }

    /// Lowers a branch or `match` arm block into a target binding from its trailing
    /// expression; `break`, `continue`, or `return` closes the block early so no
    /// trailing store is emitted.
    pub(super) fn block_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        b: &TreeBlock,
    ) -> Result<(), Untranslated> {
        self.cell_frames.push(Vec::new());
        let res = (|| {
            let (rest, tail) = match b.statements.split_last() {
                Some((Stmt::Expr(e), rest)) if b.tail => (rest,
                Some(e)),
                _ => (&b.statements[..], None),
            };
            for s in rest {
                self.lower_stmt(s)?;
            }
            match (tail, target) {
                (Some(e), Some((id, name, span))) => {
                    self.lower_into(id, name, span, e)?
                }
                (Some(e), None) => {
                    self.lower_expr_stmt(e, Access::Read)?;
                }
                (None, _) => {}
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            Ok(())
        })();
        self.cell_frames.pop();
        res
    }

    pub(super) fn lower_if(&mut self, s: &IfStmt) -> Result<(), Untranslated> {
        let then = self.opened();
        let other = self.opened();
        let after = self.opened();
        self.lower_cond(&s.cond, then, other)?;

        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        self.switch_to(then);
        self.lower_block(&s.then_block)?;
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));

        self.cell_frames = saved.clone();
        self.switch_to(other);
        if let Some(block) = &s.else_block {
            self.lower_block(block)?;
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));

        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    /// Lowers a `while` loop with a dedicated header block so the entry edge and back
    /// edge meet at a block with predecessors.
    pub(super) fn lower_while(
        &mut self,
        s: &WhileStmt,
    ) -> Result<(), Untranslated> {
        let again = self.opened();
        let body = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        self.lower_cond(&s.cond, body, after)?;

        self.loops.push(Loop {
            again,
            after,
            walk: None,
            depth: self.walks.len(),
            cell_depth: self.cell_frames.len(),
            frame_depth: self.frames.len(),
        });
        self.switch_to(body);
        self.reset_loop_slots(s.body.span);
        self.lower_block(&s.body)?;
        self.seal_with(End::Goto(again));
        self.loops.pop();

        self.switch_to(after);
        Ok(())
    }

    /// Lowers `for x[, y] in source { body }`.
    ///
    /// Place sources are re-read each iteration (protected against mutation while
    /// iterating); computed sources are evaluated once and parked in a binding. The
    /// `has_more` test sits in the header and `next` sits at the top of the loop
    /// body. A wildcard binder `_` is not stored.
    pub(super) fn lower_for(&mut self, f: &ForStmt) -> Result<(), Untranslated> {
        let item = if f.name == "_" {
            None
        } else {
            Some(
                self.resolution
                    .declared_at(f.name_span, &f.name)
                    .ok_or(Untranslated(f.name_span))?,
            )
        };
        let value = match &f.value {
            Some(v) if v.name != "_" => Some((
                self.resolution
                    .declared_at(v.span, &v.name)
                    .ok_or(Untranslated(v.span))?,
                v,
            )),
            _ => None,
        };
        let mut move_walk = None;
        let held = if self.is_place(&f.source) {
            if self.mir_meta.is_some() {
                move_walk = Some(self.lowered_as(&f.source, Access::Walk)?);
            }
            None
        } else {
            let value = self.lowered_as(&f.source, Access::Walk)?;
            if self.mir_meta.is_some() {
                move_walk = Some(value);
            }
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "walk".to_string(),
                value,
                span: f.source.span,
            });
            Some(id)
        };
        let pos_id = self.minted();
        let zero = self.lay_i64("0", f.source.span);
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: zero,
            span: f.source.span,
        });
        let again = self.opened();
        let body = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let walk = Walk {
            source: f.source.clone(),
            held,
            pos: pos_id,
            span: f.name_span.to(f.source.span),
        };
        let more = self.walk_more(&walk)?;
        self.seal_with(End::Branch {
            cond: more,
            then: body,
            other: after,
        });

        self.loops.push(Loop {
            again,
            after,
            walk: Some(walk.clone()),
            depth: self.walks.len(),
            cell_depth: self.cell_frames.len(),
            frame_depth: self.frames.len(),
        });
        self.walks.push(walk);
        self.switch_to(body);
        self.reset_loop_slots(f.name_span.to(f.body.span));
        let source = self.again(&f.source, held, "walk")?;
        let at_reg = self.read_minted(pos_id, "place", f.name_span);
        let inherits = self.mir_meta.is_some()
            && self.meta.types.get(f.source.id).is_some_and(|t| {
                let t = match self.active_bound() {
                    Some(bound) => substituted(t, bound),
                    None => t.clone(),
                };
                matches!(t, Ty::Ref(_) | Ty::MutRef(_))
                    && matches!(t.behind(), Ty::List(_) | Ty::Map(_, _, _))
            });
        let mut binders: Vec<(BindingId, String, Span, bool)> = Vec::new();
        if let Some(binding) = item {
            binders.push((binding, f.name.clone(), f.name_span, false));
        }
        if let Some((binding, v)) = value {
            binders.push((binding, v.name.clone(), v.span, true));
        }
        for (binding, name, span, is_value) in binders {
            let next = self.fresh();
            self.lay(Instr::Set {
                dest: next,
                op: Op::Next { source, at: at_reg, value: is_value },
                span,
            });
            if !is_value && let Some(meta) = &mut self.mir_meta {
                meta.for_steps.insert(next);
            }
            self.lay_store_as(
                StoreRole::Bind { inherits },
                Instr::Store { binding, name, value: next, span },
            );
        }
        if let Some(meta) = &mut self.mir_meta {
            meta.for_counters.insert(pos_id);
        }
        let one = self.lay_i64("1", f.name_span);
        let next_pos = self.fresh();
        self.lay(Instr::Set {
            dest: next_pos,
            op: Op::Binary {
                op: BinOp::Add,
                left: at_reg,
                right: one,
            },
            span: f.name_span,
        });
        self.set_reg_ty(
            next_pos,
            Ty::Int(IntWidth::signed(64)),
        );
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: f.name_span,
        });
        self.ownership_scopes.extend(move_walk);
        self.lower_block(&f.body)?;
        if move_walk.is_some() {
            self.ownership_scopes.pop();
        }
        self.seal_with(End::Goto(again));
        self.loops.pop();
        self.walks.pop();

        self.switch_to(after);
        Ok(())
    }

    /// Checks lengths of all walks opened deeper than `from`, from innermost to
    /// outermost, on an early exit.
    pub(super) fn leave_walks(
        &mut self,
        from: usize,
    ) -> Result<(), Untranslated> {
        let walks: Vec<Walk> =
            self.walks[from..].iter().rev().cloned().collect();
        for walk in &walks {
            self.walk_more(walk)?;
        }
        Ok(())
    }

    /// Emits `Op::More` for `walk` in the current block using the loop header span for
    /// length-mismatch diagnostics.
    pub(super) fn walk_more(&mut self, walk: &Walk) -> Result<Reg, Untranslated> {
        let source = self.again(&walk.source, walk.held, "walk")?;
        let at = self.read_minted(walk.pos, "place", walk.span);
        let more = self.fresh();
        self.lay(Instr::Set {
            dest: more,
            op: Op::More { source, at },
            span: walk.span,
        });
        Ok(more)
    }

    /// Materializes a walk or `match` subject in the current block from either its
    /// parked binding or a fresh read of the place.
    pub(super) fn again(
        &mut self,
        source: &Expr,
        held: Option<BindingId>,
        name: &str,
    ) -> Result<Reg, Untranslated> {
        match held {
            Some(id) => Ok(self.read_minted(id, name, source.span)),
            None => self.lowered_as(source, Access::Replay),
        }
    }

    /// Loads a synthetic binding introduced during lowering.
    pub(super) fn read_minted(
        &mut self,
        id: BindingId,
        name: &str,
        at: Span,
    ) -> Reg {
        let read = self.fresh();
        self.lay(Instr::Set {
            dest: read,
            op: Op::Load {
                binding: id,
                name: name.to_string(),
            },
            span: at,
        });
        read
    }

    /// Lowers a cell message (`ask`, `post`, or `emit`) wrapping a handler call.
    pub(super) fn letter(
        &mut self,
        letter: Letter,
        call: &Expr,
    ) -> Result<Op, Untranslated> {
        let ExprKind::MethodCall {
            base, name, args, ..
        } = &call.kind
        else {
            return Err(Untranslated(call.span));
        };
        let mut all: Vec<&Expr> = vec![base];
        all.extend(args.iter());
        let mut got = self.operands_with_receiver(&all, |i| if i == 0 { Access::Project } else { Access::Letter }, true, Some((Access::Read, None)))?;
        let base = got.remove(0);
        Ok(Op::Message {
            letter,
            base,
            name: name.clone(),
            args: got,
        })
    }

    /// Builds a variant name as `Enum::Variant` from the resolver symbol on the left.
    pub(super) fn variant_name(
        &self,
        base: &Expr,
        variant: &str,
    ) -> Result<String, Untranslated> {
        match &base.kind {
            ExprKind::Name(head)
                if self.resolution.is_symbol_at(base.span) =>
            {
                Ok(format!("{head}::{variant}"))
            }
            _ => Err(Untranslated(base.span)),
        }
    }
}
