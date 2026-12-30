use super::*;

/// Whether a chain hands on the element answered by `.find`.
pub(super) fn finds(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::SearchCall { op: SearchOp::Find, .. } => true,
        ExprKind::ChainCall { base, op: ChainOp::Then | ChainOp::When, block, .. } => {
            finds(base)
                || matches!(block.body.statements.last(), Some(Stmt::Expr(tail)) if finds(tail))
        }
        _ => false,
    }
}

impl<'a> Lower<'a> {
    /// Lowers `name = base.then/when/or_else { ... }`.
    ///
    /// Before branching, `name` receives the fallback value (receiver emptiness for
    /// `.then`/`.when`, receiver value for `.or_else`). The step block overwrites
    /// `name` on its path, reading its parameter from a binding written before the
    /// branch. `.find` and `.with` use dedicated lowering helpers.
    ///
    /// Emptiness produced by the step itself (rejected `.when`, missed `.find`) uses
    /// the step name span as its origin.
    pub(super) fn chain_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        base: &Expr,
        (op, op_span, whole): (ChainOp, Span, Span),
        block: &InlineBlock,
        test: Option<Ty>,
    ) -> Result<(), Untranslated> {
        let refused = Err(Untranslated(span));
        let paired = with_call(base).filter(|_| {
            op == ChainOp::Then && block.params.len() == 2
        });
        if paired.is_none()
            && matches!(op, ChainOp::Then | ChainOp::When)
            && block.params.len() != 1
        {
            return refused;
        }
        if !block.body.tail {
            return refused;
        }
        let target = Some((binding, name, span));
        if let Some((first, other)) = paired {
            let after = self.opened();
            let pair = (first, other, whole);
            self.with_into(target, pair, block, after)?;
            self.switch_to(after);
            return Ok(());
        }
        let parts = block.body.statements.split_last();
        let Some((Stmt::Expr(tail), head)) = parts else {
            return refused;
        };
        let giving = op == ChainOp::Then && (test.is_some() || finds(base));
        let prev_bound = self.bound_create;
        if op == ChainOp::Then {
            self.bound_create = Self::create_expr_span(base);
        }
        let access = if finds(base)
            && (op == ChainOp::OrElse || (op == ChainOp::When && test.is_some()))
        {
            Access::Give
        } else {
            Access::Project
        };
        let held = self.lowered_as(base, access)?;
        self.place_use(held, Access::EnterStep, base.span);
        self.bound_create = prev_bound;
        if let Some(src) = self.moved_cell_source(base) {
            if self.resolution.is_optional_cell_owner(src) {
                self.drop_cell_anywhere(src);
            }
        }
        let mut cell_param = None;
        let base_borrowed = self.mir_meta.is_some() && self.is_expr_borrowed_mut(base);
        for (param, at) in &block.params {
            let id = self
                .resolution
                .declared_at(*at, param)
                .ok_or(Untranslated(*at))?;
            let prev = self.store_target;
            self.store_target = Some((id, StoreRole::Bind { inherits: base_borrowed }));
            self.store_inside(held, id, param, *at);
            if op == ChainOp::When && let Some(meta) = &mut self.mir_meta {
                meta.looking.insert(id);
            }
            self.store_target = prev;
            if op == ChainOp::Then &&
            self.resolution.is_cell_owner(id) {
                cell_param = Some((id, param.clone(), *at));
            }
        }
        if !self.binding_types.contains_key(&binding)
            && let Some(ty) = self.effective_at(whole)
        {
            self.set_binding_ty(binding, ty);
        }
        if op == ChainOp::OrElse {
            let inside = self.fresh();
            self.lay(Instr::Set {
                dest: inside,
                op: Op::Inside(held),
                span,
            });
            let got = self.wrap_for_binding(inside, binding, span);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: got,
                span,
            });
            self.stepped(binding, got, Layer::Produced, whole);
        } else {
            let carried = self.carry_empty_for_binding(held, binding, span, whole);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: carried,
                span,
            });
            self.stepped(binding, carried, Layer::Carried, whole);
        }
        let frame = op == ChainOp::OrElse
            && self.open_reason(held, block.body.id, block.body.span);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        let (then, other) = if op == ChainOp::OrElse {
            (after, run)
        } else {
            (run, after)
        };
        let mode = if op == ChainOp::When { Access::When } else { Access::Chain };
        let test = if op == ChainOp::Then { None } else { test };
        self.edge_use(then, held, mode, base.span, test);
        self.seal_with(End::Branch {
            cond: has,
            then,
            other,
        });
        self.switch_to(run);
        self.ownership_scopes.push(held);
        self.cell_frames.push(Vec::new());
        if let Some((id, param, at)) = cell_param {
            self.register_cell(id, &param, at, None);
        }
        for s in head {
            self.lower_stmt(s)?;
        }
        if op == ChainOp::When {
            let keep = self.lowered(tail)?;
            let reject = self.opened();
            self.seal_with(End::Branch {
                cond: keep,
                then: after,
                other: reject,
            });
            self.switch_to(reject);
            let empty = self.fresh();
            let empty = self.lay_step_empty(empty, op_span, binding, span, whole);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: empty,
                span,
            });
            self.stepped(binding, empty, Layer::Carried, whole);
        } else {
            let value = if giving {
                self.lowered_as(tail, Access::Give)?
            } else {
                self.lowered(tail)?
            };
            let value = self.wrap_for_binding(value, binding, span);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value,
                span,
            });
            self.stepped(binding, value, Layer::Produced, whole);
        }
        if !self.is_closed() {
            let depth = self.cell_frames.len() - 1;
            self.close_cells(depth);
        }
        self.cell_frames.pop();
        self.ownership_scopes.pop();
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    /// Lowers a statement-form chain step such as `x.then { |v| A }` or
    /// `x.then { |v| A }.or_else { B }` without producing a result binding.
    pub(super) fn chain_stmt(&mut self, e: &Expr) -> Result<(), Untranslated> {
        let refused = Err(Untranslated(e.span));
        let ExprKind::ChainCall {
            base,
            op,
            op_span: _,
            block,
        } = &e.kind
        else {
            return refused;
        };
        let after_then = matches!(
            base.kind,
            ExprKind::ChainCall {
                op: ChainOp::Then,
                ..
            }
        );
        if *op == ChainOp::OrElse && !after_then {
            return self.or_else_stmt(base, block);
        }
        if *op == ChainOp::Then && block.params.len() == 2 {
            let Some((first, other)) = with_call(base) else {
                return refused;
            };
            let after = self.opened();
            let pair = (first, other, e.span);
            self.with_into(None, pair, block, after)?;
            self.switch_to(after);
            return Ok(());
        }
        let (then, other) = match (op, &base.kind) {
            (ChainOp::Then, _) => (block, None),
            (
                ChainOp::OrElse,
                ExprKind::ChainCall {
                    op: ChainOp::Then,
                    block: then,
                    ..
                },
            ) if block.params.is_empty() => (then, Some(block)),
            _ => return refused,
        };
        let receiver = match other {
            Some(_) => {
                let ExprKind::ChainCall { base, .. } = &base.kind
                else {
                    return refused;
                };
                base
            }
            None => base,
        };
        let [(param, at)] = &then.params[..] else {
            return refused;
        };
        let id = self
            .resolution
            .declared_at(*at, param)
            .ok_or(Untranslated(*at))?;
        let owns_cell = self.resolution.is_cell_owner(id);
        let prev_bound = self.bound_create;
        if owns_cell {
            self.bound_create = Self::create_expr_span(receiver);
        }
        let held = self.lowered_as(receiver, Access::Project)?;
        self.place_use(held, Access::EnterStep, receiver.span);
        self.bound_create = prev_bound;
        if owns_cell {
            if let Some(src) = self.moved_cell_source(receiver) {
                if self.resolution.is_optional_cell_owner(src) {
                    self.drop_cell_anywhere(src);
                }
            }
        }
        let recv_borrowed = self.mir_meta.is_some() && self.is_expr_borrowed_mut(receiver);
        let prev = self.store_target;
        self.store_target = Some((id, StoreRole::Bind { inherits: recv_borrowed }));
        self.store_inside(held, id, param, *at);
        self.store_target = prev;
        let frame = match other {
            Some(block) => self.open_reason(held, block.body.id, block.body.span),
            None => false,
        };
        let has = self.has_value(held, receiver.span);
        let run = self.opened();
        let rest = self.opened();
        let after = self.opened();
        self.edge_use(run, held, Access::Chain, receiver.span, None);
        self.seal_with(End::Branch {
            cond: has,
            then: run,
            other: rest,
        });
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        self.switch_to(run);
        self.ownership_scopes.push(held);
        if owns_cell {
            self.cell_frames.push(Vec::new());
            self.register_cell(id, param, *at, None);
        }
        self.lower_block(&then.body)?;
        if owns_cell {
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));
        self.cell_frames = saved.clone();
        self.switch_to(rest);
        if let Some(block) = other {
            self.lower_block(&block.body)?;
        }
        if frame {
            self.reasons.pop();
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));
        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.ownership_scopes.pop();
        self.switch_to(after);
        Ok(())
    }

    /// Lowers `base?` and `base? ~E`: continues with the success value or
    /// leaves the function through the failure edge.
    ///
    /// The base is evaluated once. The full optional is parked in `held`
    /// before branching; its success payload is extracted before the branch
    /// into a separate temporary. The failure edge transfers the original
    /// fault or builds and returns the replacement.
    pub(super) fn try_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        whole: Span,
        base: &Expr,
        fault: Option<&Expr>,
    ) -> Result<(), Untranslated> {
        let base_ty = self.expr_type(base);
        let (success_ty, fault_moves) = match &base_ty {
            Some(Ty::Optional(inner, faults)) => {
                ((**inner).clone(), faults.types().any(can_move))
            }
            _ => (Ty::Unit, false),
        };
        let success_moves = base_ty.is_some() && can_move(&success_ty);
        let place_base = source_place(base);
        let mut saved = HashMap::new();
        let held = if place_base {
            self.lower_place_cached(base, &mut saved, false)?
        } else if success_moves || fault_moves {
            self.lowered_as(base, Access::Give)?
        } else {
            self.lowered(base)?
        };
        let reason = if place_base {
            let kept = self.minted();
            self.lay(Instr::Store {
                binding: kept,
                name: PARKED.to_string(),
                value: held,
                span: base.span,
            });
            kept
        } else {
            let owner = self.minted();
            self.lay(Instr::Store {
                binding: owner,
                name: "held".to_string(),
                value: held,
                span: base.span,
            });
            owner
        };
        let base_value = if place_base {
            held
        } else {
            self.read_minted(reason, "held", base.span)
        };
        let taken_reg = self.fresh();
        self.lay(Instr::Set {
            dest: taken_reg,
            op: Op::Inside(base_value),
            span: base.span,
        });
        let taken = self.minted();
        self.lay(Instr::Store {
            binding: taken,
            name: "taken".to_string(),
            value: taken_reg,
            span: base.span,
        });
        let has = self.has_value(base_value, base.span);
        let success = self.opened();
        let failure = self.opened();
        if success_moves {
            self.edge_use(
                success,
                held,
                Access::Take,
                base.span,
                Some(success_ty.clone()),
            );
        }
        if fault_moves && let Some(ty) = base_ty.clone() {
            self.edge_use(
                failure,
                held,
                Access::Take,
                base.span,
                Some(ty),
            );
        }
        self.seal_with(End::Branch {
            cond: has,
            then: success,
            other: failure,
        });
        self.switch_to(failure);
        if let Some(replacement) = fault {
            let here = self.read_minted(
                reason,
                if place_base { PARKED } else { "held" },
                base.span,
            );
            let frame = self.open_reason(
                here,
                replacement.id,
                replacement.span,
            );
            let ret = Stmt::Return(fortis_tree::ReturnStmt {
                value: Some(replacement.clone()),
                span: whole,
                local: true,
            });
            self.lower_stmt(&ret)?;
            if frame {
                self.reasons.pop();
            }
        } else {
            let here = if place_base {
                self.lower_place_cached(base, &mut saved, true)?
            } else {
                self.read_minted(reason, "held", base.span)
            };
            let leaving =
                self.method_op(here, "leave~", Vec::new(), base.span);
            if let Some(frame) = self.local_frame() {
                let ty = frame
                    .subject_ty
                    .clone()
                    .ok_or(Untranslated(base.span))?;
                self.set_reg_ty(leaving, ty);
                self.local_fail_edge(Some(leaving), base.span)?;
            } else {
                let fault = self.minted();
                self.lay(Instr::Store {
                    binding: fault,
                    name: "fault".to_string(),
                    value: leaving,
                    span: base.span,
                });
                self.leave_walks(0)?;
                self.run_armed_range(0, Some((fault, base.span)))?;
                self.close_cells(0);
                let gone =
                    self.read_minted(fault, "fault", base.span);
                self.return_with(Some(gone), whole);
            }
        }
        self.switch_to(success);
        if !self.binding_types.contains_key(&binding)
            && let Some(ty) = self.effective_at(whole)
        {
            self.set_binding_ty(binding, ty);
        }
        let got = self.read_minted(taken, "taken", whole);
        let got = self.wrap_for_binding(got, binding, span);
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: got,
            span,
        });
        self.stepped(binding, got, Layer::Produced, whole);
        Ok(())
    }

    /// Lowers statement-form `x.or_else { ... };`; the block runs when empty and
    /// receives the emptiness reason as its parameter.
    pub(super) fn or_else_stmt(
        &mut self,
        base: &Expr,
        block: &InlineBlock,
    ) -> Result<(), Untranslated> {
        let held = self.lowered_as(base, Access::Chain)?;
        let frame = self.open_reason(held, block.body.id, block.body.span);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: run,
        });
        self.switch_to(run);
        self.lower_block(&block.body)?;
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    /// Lowers `a.with(b).then { |x, y| ... }` with two receivers.
    ///
    /// Both receivers are evaluated in order and parked in bindings. If either is
    /// empty, its reason is written to the result; otherwise the step parameters
    /// receive both inner values.
    pub(super) fn with_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        (first, other, whole): (&Expr, &Expr, Span),
        block: &InlineBlock,
        missing: BlockId,
    ) -> Result<(), Untranslated> {
        if let Some((id, _, _)) = target
            && !self.binding_types.contains_key(&id)
            && let Some(ty) = self.effective_at(whole)
        {
            self.set_binding_ty(id, ty);
        }
        let mut park = |expr: &Expr| {
            let access = if finds(expr) {
                Access::Give
            } else {
                Access::Read
            };
            let value = self.lowered_as(expr, access)?;
            let kept = self.minted();
            self.lay(Instr::Store {
                binding: kept,
                name: PARKED.to_string(),
                value,
                span: expr.span,
            });
            Ok::<_, Untranslated>(kept)
        };
        let receivers = [first, other];
        let parked = [park(first)?, park(other)?];
        for (kept, expr) in parked.into_iter().zip(receivers) {
            let value = self.read_minted(kept, PARKED, expr.span);
            let cond = self.has_value(value, expr.span);
            let full = self.opened();
            let empty = if target.is_some() {
                self.opened()
            } else {
                missing
            };
            self.edge_use(full, value, Access::Chain, expr.span, None);
            self.seal_with(End::Branch {
                cond,
                then: full,
                other: empty,
            });
            if let Some((id, name, span)) = target {
                self.switch_to(empty);
                let value = self.read_minted(kept, PARKED, expr.span);
                let value = self.carry_empty_for_binding(value, id, span, whole);
                self.lay(Instr::Store {
                    binding: id,
                    name: name.to_string(),
                    value,
                    span,
                });
                self.stepped(id, value, Layer::Carried, whole);
                self.seal_with(End::Goto(missing));
            }
            self.switch_to(full);
        }
        let mut cell_params = Vec::new();
        for ((param, at), (kept, expr)) in
            block.params.iter().zip(parked.into_iter().zip(receivers))
        {
            let id = self
                .resolution
                .declared_at(*at, param)
                .ok_or(Untranslated(*at))?;
            let held = self.read_minted(kept, PARKED, expr.span);
            let expr_borrowed = self.mir_meta.is_some() && self.is_expr_borrowed_mut(expr);
            let prev = self.store_target;
            self.store_target = Some((id, StoreRole::Bind { inherits: expr_borrowed }));
            self.store_inside(held, id, param, *at);
            self.store_target = prev;
            if self.resolution.is_cell_owner(id) {
                cell_params.push((id, param.clone(), *at));
            }
        }
        if !cell_params.is_empty() {
            self.cell_frames.push(Vec::new());
            for (id, param, at) in &cell_params {
                self.register_cell(*id, param, *at, None);
            }
        }
        match target {
            Some((id, name, span)) => {
                let parts = block.body.statements.split_last();
                let Some((Stmt::Expr(tail), head)) = parts else {
                    return Err(Untranslated(block.body.span));
                };
                if !block.body.tail {
                    return Err(Untranslated(block.body.span));
                }
                for s in head {
                    self.lower_stmt(s)?;
                }
                let value = self.lowered(tail)?;
                let value = self.wrap_for_binding(value, id, span);
                self.lay(Instr::Store {
                    binding: id,
                    name: name.to_string(),
                    value,
                    span,
                });
                self.stepped(id, value, Layer::Produced, whole);
            }
            None => self.lower_block(&block.body)?,
        }
        if !cell_params.is_empty() {
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
        }
        self.seal_with(End::Goto(missing));
        Ok(())
    }

    /// Lowers list searches: `xs.find(rule)`, `xs.any(rule)`, and
    /// `xs.count[v](cond)`.
    ///
    /// Uses the same walk protocol as `for`. Value rules evaluate once before the
    /// loop; slot conditions evaluate per element with the element binding acting as
    /// a view. `find` stores the match and stops, `any` stores `true` and stops, and
    /// `count` increments and continues.
    pub(super) fn search_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        base: &Expr,
        op: SearchOp,
        head: &SearchHead,
        (op_span, whole): (Span, Span),
        test: Option<Ty>,
    ) -> Result<(), Untranslated> {
        let mut move_walk = None;
        let test = test.filter(|_| op == SearchOp::Find);
        let held = if self.is_place(base) {
            if self.mir_meta.is_some() {
                let source = self.lowered_as(base, Access::Project)?;
                self.use_with_type(source, Access::Search, base.span, test);
                move_walk = Some(source);
            }
            None
        } else {
            let value = self.lowered_as(base, Access::Project)?;
            if self.mir_meta.is_some() {
                self.use_with_type(value, Access::Search, base.span, test);
                move_walk = Some(value);
            }
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "walk".to_string(),
                value,
                span: base.span,
            });
            Some(id)
        };
        if let Some((id, name, span)) = target {
            let (text, layer, at) = match op {
                SearchOp::Find => (None, Layer::Carried, op_span),
                SearchOp::Any => (Some("false"), Layer::Produced, span),
                SearchOp::Count => (Some("0"), Layer::Produced, span),
            };
            let init = self.fresh();
            let init = match text {
                Some(t) => {
                    self.lay(Instr::Set {
                        dest: init,
                        op: Op::Const(t.to_string()),
                        span: at,
                    });
                    init
                }
                None => {
                    if !self.binding_types.contains_key(&id)
                        && let Some(ty) = self.effective_at(whole)
                    {
                        self.set_binding_ty(id, ty);
                    }
                    self.lay_step_empty(init, at, id, span, whole)
                }
            };
            self.lay(Instr::Store {
                binding: id,
                name: name.to_string(),
                value: init,
                span,
            });
            self.stepped(id, init, layer, whole);
        }
        enum Rule {
            Value(Reg),
            Range { start: Reg, end: Option<Reg> },
            Predicate {
                callee: String,
                takes_ref: bool,
                arg_span: Span,
            },
            Pattern,
            Cond,
        }
        let rule = match head {
            SearchHead::Arg(arg) => match &arg.kind {
                ExprKind::Range { start, end } => {
                    let start = self.lowered(start)?;
                    let end = match end {
                        Some(end) => Some(self.lowered(end)?),
                        None => None,
                    };
                    Rule::Range { start, end }
                }
                ExprKind::Name(callee)
                    if self.meta.predicate_at(arg.id).is_some() =>
                {
                    let takes_ref = self
                        .meta
                        .predicate_at(arg.id)
                        .unwrap_or(false);
                    Rule::Predicate {
                        callee: callee.clone(),
                        takes_ref,
                        arg_span: arg.span,
                    }
                }
                _ => Rule::Value(self.lowered(arg)?),
            },
            SearchHead::Pattern { .. } => Rule::Pattern,
            SearchHead::Bind { .. } => Rule::Cond,
        };
        let pos_id = self.minted();
        let zero = self.lay_i64("0", base.span);
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: zero,
            span: base.span,
        });
        let again = self.opened();
        let body = self.opened();
        let hit = self.opened();
        let miss = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let walk = Walk {
            source: base.clone(),
            held,
            pos: pos_id,
            span: whole,
        };
        let more = self.walk_more(&walk)?;
        self.seal_with(End::Branch {
            cond: more,
            then: body,
            other: after,
        });

        self.switch_to(body);
        let source = self.again(base, held, "walk")?;
        let at_reg = self.read_minted(pos_id, "place", whole);
        let elem_span = match head {
            SearchHead::Bind { pattern_span, .. } => *pattern_span,
            SearchHead::Pattern { span, .. } => *span,
            SearchHead::Arg(arg) => match &arg.kind {
                ExprKind::Range { start, .. } => start.span,
                _ => arg.span,
            },
        };
        let (item, item_name, item_span) = match head {
            SearchHead::Bind {
                pattern: Pattern::Bind { name, span, .. },
                ..
            } => {
                let id = self
                    .resolution
                    .declared_at(*span, name)
                    .ok_or(Untranslated(*span))?;
                (id, name.clone(), *span)
            }
            SearchHead::Arg(_)
            | SearchHead::Pattern { .. }
            | SearchHead::Bind { .. } => {
                (self.minted(), "walk".to_string(), elem_span)
            }
        };
        let next = self.fresh();
        self.lay(Instr::Set {
            dest: next,
            op: Op::Next {
                source,
                at: at_reg,
                value: false,
            },
            span: elem_span,
        });
        self.lay_store_as(
            StoreRole::Bind { inherits: false },
            Instr::Store {
                binding: item,
                name: item_name.clone(),
                value: next,
                span: item_span,
            },
        );
        let one = self.lay_i64("1", base.span);
        let next_pos = self.fresh();
        self.lay(Instr::Set {
            dest: next_pos,
            op: Op::Binary {
                op: BinOp::Add,
                left: at_reg,
                right: one,
            },
            span: base.span,
        });
        self.set_reg_ty(
            next_pos,
            Ty::Int(IntWidth::signed(64)),
        );
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: whole,
        });
        if !matches!(head, SearchHead::Arg(_)) {
            self.ownership_scopes.extend(move_walk);
        }
        match (&rule, head) {
            (Rule::Value(target_reg), _) => {
                let same = self.fresh();
                self.lay(Instr::Set {
                    dest: same,
                    op: Op::Binary {
                        op: BinOp::Eq,
                        left: next,
                        right: *target_reg,
                    },
                    span: whole,
                });
                self.seal_with(End::Branch {
                    cond: same,
                    then: hit,
                    other: miss,
                });
            }
            (Rule::Range { start, end }, _) => {
                let lower = self.fresh();
                self.lay(Instr::Set {
                    dest: lower,
                    op: Op::Binary {
                        op: BinOp::Ge,
                        left: next,
                        right: *start,
                    },
                    span: whole,
                });
                match end {
                    Some(end) => {
                        let upper_block = self.opened();
                        self.seal_with(End::Branch {
                            cond: lower,
                            then: upper_block,
                            other: miss,
                        });
                        self.switch_to(upper_block);
                        let upper = self.fresh();
                        self.lay(Instr::Set {
                            dest: upper,
                            op: Op::Binary {
                                op: BinOp::Lt,
                                left: next,
                                right: *end,
                            },
                            span: whole,
                        });
                        self.seal_with(End::Branch {
                            cond: upper,
                            then: hit,
                            other: miss,
                        });
                    }
                    None => {
                        self.seal_with(End::Branch {
                            cond: lower,
                            then: hit,
                            other: miss,
                        });
                    }
                }
            }
            (Rule::Predicate { callee, takes_ref, arg_span }, _) => {
                let elem = self.read_minted(item, &item_name,
                item_span);
                let passed = if *takes_ref {
                    let ref_span = Span::new(
                        arg_span.file,
                        arg_span.end,
                        arg_span.end,
                    );
                    let r = self.fresh();
                    self.lay(Instr::Set {
                        dest: r,
                        op: Op::MethodCall {
                            base: elem,
                            name: "ref".to_string(),
                            args: Vec::new(),
                        },
                        span: ref_span,
                    });
                    r
                } else {
                    elem
                };
                let matched = self.fresh();
                self.lay(Instr::Set {
                    dest: matched,
                    op: Op::Call {
                        callee: callee.clone(),
                        args: vec![passed],
                    },
                    span: op_span,
                });
                self.set_reg_ty(matched, Ty::Bool);
                self.seal_with(End::Branch {
                    cond: matched,
                    then: hit,
                    other: miss,
                });
            }
            (Rule::Pattern, SearchHead::Pattern { pattern, span }) => {
                self.test_pattern(next, pattern, hit, miss, *span)?;
            }
            (
                Rule::Cond,
                SearchHead::Bind {
                    pattern,
                    pattern_span,
                    cond,
                },
            ) => {
                if let Some(meta) = &mut self.mir_meta {
                    for (name, span) in pattern.bindings() {
                        if let Some(id) = self.resolution.declared_at(span, &name) {
                            meta.looking.insert(id);
                        }
                    }
                }
                if matches!(pattern, Pattern::Bind { .. }) {
                    self.walks.push(walk.clone());
                    let got = self.lowered(cond)?;
                    self.walks.pop();
                    self.seal_with(End::Branch {
                        cond: got,
                        then: hit,
                        other: miss,
                    });
                } else {
                    let check_ok = self.opened();
                    self.test_pattern(
                        next,
                        pattern,
                        check_ok,
                        miss,
                        *pattern_span,
                    )?;
                    self.switch_to(check_ok);
                    let elem_val =
                        self.read_minted(item, &item_name, item_span);
                    self.bind_pattern(elem_val, pattern)?;
                    self.walks.push(walk.clone());
                    let got = self.lowered(cond)?;
                    self.walks.pop();
                    self.seal_with(End::Branch {
                        cond: got,
                        then: hit,
                        other: miss,
                    });
                }
            }
            (Rule::Pattern | Rule::Cond, _) => {
                return Err(Untranslated(whole));
            }
        }
        if !matches!(head, SearchHead::Arg(_)) && move_walk.is_some() {
            self.ownership_scopes.pop();
        }
        self.switch_to(miss);
        self.seal_with(End::Goto(again));
        self.switch_to(hit);
        if op != SearchOp::Count {
            self.walk_more(&walk)?;
        }
        match op {
            SearchOp::Find => {
                if let Some((id, name, span)) = target {
                    let got =
                        self.read_minted(item, &item_name, item_span);
                    let stored = self.wrap_for_binding(got, id, span);
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: stored,
                        span,
                    });
                    self.stepped(id, stored, Layer::Produced, whole);
                }
                self.seal_with(End::Goto(after));
            }
            SearchOp::Any => {
                if let Some((id, name, span)) = target {
                    let yes = self.fresh();
                    self.lay(Instr::Set {
                        dest: yes,
                        op: Op::Const("true".to_string()),
                        span,
                    });
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: yes,
                        span,
                    });
                    self.stepped(id, yes, Layer::Produced, whole);
                }
                self.seal_with(End::Goto(after));
            }
            SearchOp::Count => {
                if let Some((id, name, span)) = target {
                    let had = self.fresh();
                    self.lay(Instr::Set {
                        dest: had,
                        op: Op::Load {
                            binding: id,
                            name: name.to_string(),
                        },
                        span,
                    });
                    let one = self.fresh();
                    self.lay(Instr::Set {
                        dest: one,
                        op: Op::Const("1".to_string()),
                        span,
                    });
                    let plus = self.fresh();
                    self.lay(Instr::Set {
                        dest: plus,
                        op: Op::Binary {
                            op: BinOp::Add,
                            left: had,
                            right: one,
                        },
                        span,
                    });
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: plus,
                        span,
                    });
                }
                self.seal_with(End::Goto(again));
            }
        }
        self.switch_to(after);
        Ok(())
    }

}
