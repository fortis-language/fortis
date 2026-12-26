use super::*;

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
        let prev_bound = self.bound_create;
        if op == ChainOp::Then {
            self.bound_create = Self::create_expr_span(base);
        }
        let held = self.lowered(base)?;
        self.bound_create = prev_bound;
        if let Some(src) = self.moved_cell_source(base) {
            if self.resolution.is_optional_cell_owner(src) {
                self.drop_cell_anywhere(src);
            }
        }
        let mut cell_param = None;
        for (param, at) in &block.params {
            let id = self
                .resolution
                .declared_at(*at, param)
                .ok_or(Untranslated(*at))?;
            self.store_inside(held, id, param, *at);
            if op == ChainOp::Then &&
            self.resolution.is_cell_owner(id) {
                cell_param = Some((id, param.clone(), *at));
            }
        }
        if let Some(typed) = self.typed {
            let key = (whole.file, whole.start, whole.end);
            if let Some(ty) = typed
                .checked
                .injections
                .get(&key)
                .or_else(|| typed.checked.types.get(&key))
                .map(|t| fortis_check::substituted(t, typed.bound))
            {
                if !self.binding_types.contains_key(&binding) {
                    self.set_binding_ty(binding, ty);
                }
            }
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
            let carried = self.carry_empty_for_binding(held, binding, span);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: carried,
                span,
            });
            self.stepped(binding, carried, Layer::Carried, whole);
        }
        let frame = op == ChainOp::OrElse
            && self.open_reason(held, block.body.span);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        let (then, other) = if op == ChainOp::OrElse {
            (after, run)
        } else {
            (run, after)
        };
        self.seal_with(End::Branch {
            cond: has,
            then,
            other,
        });
        self.switch_to(run);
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
            self.lay_empty(empty, op_span, Some(binding), None);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: empty,
                span,
            });
            self.stepped(binding, empty, Layer::Carried, whole);
        } else {
            let value = self.lowered(tail)?;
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
        let held = self.lowered(receiver)?;
        self.bound_create = prev_bound;
        if owns_cell {
            if let Some(src) = self.moved_cell_source(receiver) {
                if self.resolution.is_optional_cell_owner(src) {
                    self.drop_cell_anywhere(src);
                }
            }
        }
        self.store_inside(held, id, param, *at);
        let frame = match other {
            Some(block) => self.open_reason(held, block.body.span),
            None => false,
        };
        let has = self.has_value(held, receiver.span);
        let run = self.opened();
        let rest = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: run,
            other: rest,
        });
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        self.switch_to(run);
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
        self.switch_to(after);
        Ok(())
    }

    /// Lowers `x?.f`: field access propagating emptiness.
    ///
    /// If empty, forwards the original emptiness and reason without reading the field.
    /// If present, stores the field value. Places are re-read in the branch while
    /// computed bases are parked.
    pub(super) fn maybe_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        whole: Span,
        base: &Expr,
        field: &str,
    ) -> Result<(), Untranslated> {
        let held = self.lowered(base)?;
        let kept = if self.is_place(base) {
            None
        } else {
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: PARKED.to_string(),
                value: held,
                span: base.span,
            });
            Some(id)
        };
        if let Some(typed) = self.typed {
            let key = (whole.file, whole.start, whole.end);
            if let Some(ty) = typed
                .checked
                .injections
                .get(&key)
                .or_else(|| typed.checked.types.get(&key))
                .map(|t| fortis_check::substituted(t, typed.bound))
            {
                if !self.binding_types.contains_key(&binding) {
                    self.set_binding_ty(binding, ty);
                }
            }
        }
        let carried = self.carry_empty_for_binding(held, binding, span);
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: carried,
            span,
        });
        self.stepped(binding, carried, Layer::Carried, whole);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: run,
            other: after,
        });
        self.switch_to(run);
        let here = self.again(base, kept, PARKED)?;
        let inside = self.fresh();
        self.lay(Instr::Set {
            dest: inside,
            op: Op::Inside(here),
            span: base.span,
        });
        let got = self.fresh();
        self.lay(Instr::Set {
            dest: got,
            op: Op::Field {
                base: inside,
                name: field.to_string(),
            },
            span,
        });
        let got = self.wrap_for_binding(got, binding, span);
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: got,
            span,
        });
        self.stepped(binding, got, Layer::Produced, whole);
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    /// Lowers statement-form `x.or_else { ... };`; the block runs when empty and
    /// receives the emptiness reason as its parameter.
    pub(super) fn or_else_stmt(
        &mut self,
        base: &Expr,
        block: &InlineBlock,
    ) -> Result<(), Untranslated> {
        let held = self.lowered(base)?;
        let frame = self.open_reason(held, block.body.span);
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
        if let (Some((id, _, _)), Some(typed)) = (target, self.typed) {
            let key = (whole.file, whole.start, whole.end);
            if let Some(ty) = typed
                .checked
                .injections
                .get(&key)
                .or_else(|| typed.checked.types.get(&key))
                .map(|t| fortis_check::substituted(t, typed.bound))
            {
                if !self.binding_types.contains_key(&id) {
                    self.set_binding_ty(id, ty);
                }
            }
        }
        let mut park = |expr: &Expr| {
            let value = self.lowered(expr)?;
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
            self.seal_with(End::Branch {
                cond,
                then: full,
                other: empty,
            });
            if let Some((id, name, span)) = target {
                self.switch_to(empty);
                let value = self.read_minted(kept, PARKED, expr.span);
                let value = self.carry_empty_for_binding(value, id, span);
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
            self.store_inside(held, id, param, *at);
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
    ) -> Result<(), Untranslated> {
        let held = if self.is_place(base) {
            None
        } else {
            let value = self.lowered(base)?;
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
            match text {
                Some(t) => self.lay(Instr::Set {
                    dest: init,
                    op: Op::Const(t.to_string()),
                    span: at,
                }),
                None => self.lay_empty(init, at, Some(id), Some(whole)),
            }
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
                    if
                    self.resolution.predicate_at(arg.span).is_some() =>
                {
                    let takes_ref = self
                        .resolution
                        .predicate_at(arg.span)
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
                pattern: Pattern::Bind { name, span },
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
            },
            span: elem_span,
        });
        self.lay(Instr::Store {
            binding: item,
            name: item_name.clone(),
            value: next,
            span: item_span,
        });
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
            fortis_check::Ty::Int(fortis_check::IntWidth::signed(64)),
        );
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: whole,
        });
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

    /// Lowers `.or_return()`: returns the receiver's emptiness if absent, otherwise
    /// continues.
    ///
    /// Runs armed rollbacks before returning and preserves the original reason and
    /// origin site.
    pub(super) fn left_unless(
        &mut self,
        has: Reg,
        kept: Option<(BindingId, Span)>,
    ) -> Result<(), Untranslated> {
        let exit = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: exit,
        });
        self.switch_to(exit);
        self.leave_walks(0)?;
        self.run_armed(kept)?;
        self.close_cells(0);
        let leaving = kept.map(|(id, at)| {
            let held = self.read_minted(id, "held", at);
            self.method_op(held, "leave~", vec![], at)
        });
        self.seal_with(End::Return(leaving));
        self.switch_to(after);
        Ok(())
    }
}
