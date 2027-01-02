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


enum SearchRule {
    Value(Reg),
    Range { start: Option<Reg>, end: Option<Reg> },
    RangeValue { range: Reg },
    Predicate {
        callee: String,
        takes_ref: bool,
        arg_span: Span,
    },
    PredicateValue {
        callee: Reg,
        takes_ref: bool,
        arg_span: Span,
    },
    Pattern,
    Cond,
}

struct SearchAction<'a> {
    op: SearchOp,
    head: &'a SearchHead,
    op_span: Span,
    whole: Span,
    value_in: Option<Ty>,
    item_out: Option<Ty>,
    item: Ty,
}

impl<'a> Lower<'a> {
    fn whole_moves_ty(&self, ty: &Ty) -> bool {
        fn moves(ty: &Ty, program: Option<&Program>) -> bool {
            match ty {
                Ty::Optional(inner, faults) => {
                    moves(inner, program)
                        || faults.types().any(|t| moves(&t, program))
                }
                Ty::Data(name, _) => program
                    .and_then(|p| p.types.iter().find(|d| d.name == *name))
                    .is_none_or(|d| d.kind != fortis_tree::TypeKind::Cell),
                Ty::Enum(name) => program
                    .and_then(|p| p.enums.iter().find(|e| e.name == *name))
                    .is_some_and(|e| {
                        e.variants.iter().any(|v| !v.fields.is_empty())
                    }),
                Ty::Fn(sig) => sig.may_capture(),
                Ty::Str
                | Ty::List(_)
                | Ty::Map(_, _, _)
                | Ty::Var(_)
                | Ty::Cell(_)
                | Ty::Ptr(_)
                | Ty::MutPtr(_) => true,
                _ => false,
            }
        }
        moves(ty, self.typed.and_then(|t| t.program))
    }

    fn through_ty(&self, source: &Ty, item: Ty) -> Ty {
        if !self.whole_moves_ty(&item) {
            return item;
        }
        match source {
            Ty::MutRef(_) => Ty::MutRef(Box::new(item)),
            _ => Ty::Ref(Box::new(item)),
        }
    }

    fn source_item_types(
        &self,
        source: Option<&Ty>,
    ) -> (Option<Ty>, Option<Ty>) {
        let Some(source) = source else {
            return (None, None);
        };
        match source {
            Ty::Range(w) => (Some(Ty::Int(*w)), None),
            Ty::List(t) => (Some((**t).clone()), None),
            Ty::Ref(inner) | Ty::MutRef(inner) => match &**inner {
                Ty::List(t) => {
                    (Some(self.through_ty(source, (**t).clone())), None)
                }
                Ty::Map(k, v, _) => (
                    Some(self.through_ty(
                        &Ty::Ref(k.clone()),
                        (**k).clone(),
                    )),
                    Some(self.through_ty(
                        &Ty::Ref(v.clone()),
                        (**v).clone(),
                    )),
                ),
                _ => (None, None),
            },
            _ => (None, None),
        }
    }

    fn search_cond_type(&self, head: &SearchHead) -> Ty {
        if let SearchHead::Bind { cond, .. } = head {
            self.expr_type(cond)
                .or_else(|| self.effective_at(cond.span))
                .unwrap_or(Ty::Unit)
        } else {
            Ty::Unit
        }
    }

    fn search_rule(
        &mut self,
        head: &SearchHead,
        item: Option<&Ty>,
    ) -> Result<SearchRule, Untranslated> {
        let item = item.map(Ty::behind);
        Ok(match head {
            SearchHead::Arg(arg) => {
                if let Some(takes_ref) =
                    self.meta.predicate_at(arg.id)
                {
                    if let ExprKind::Name(callee) = &arg.kind
                        && self.resolution.use_at(arg.span).is_none()
                    {
                        return Ok(SearchRule::Predicate {
                            callee: callee.clone(),
                            takes_ref,
                            arg_span: arg.span,
                        });
                    }
                    let callee = self.lowered(arg)?;
                    return Ok(SearchRule::PredicateValue {
                        callee,
                        takes_ref,
                        arg_span: arg.span,
                    });
                }
                if let ExprKind::Range { start, end } = &arg.kind
                    && matches!(item, Some(Ty::Int(_)))
                {
                    let start = match start {
                        Some(start) => Some(self.lowered(start)?),
                        None => None,
                    };
                    let end = match end {
                        Some(end) => Some(self.lowered(end)?),
                        None => None,
                    };
                    SearchRule::Range { start, end }
                } else if matches!(item, Some(Ty::Int(_)))
                    && matches!(
                        self.expr_type(arg).as_ref().map(Ty::behind),
                        Some(Ty::Range(_))
                    )
                {
                    let range = self.lowered(arg)?;
                    SearchRule::RangeValue { range }
                } else {
                    SearchRule::Value(self.lowered(arg)?)
                }
            }
            SearchHead::Pattern { .. } => SearchRule::Pattern,
            SearchHead::Bind { .. } => SearchRule::Cond,
        })
    }

    fn search_push(&mut self, list: BindingId, value: Reg, span: Span) {
        let base = self.read_minted(list, "kept", span);
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::MethodCall {
                base,
                name: "push".to_string(),
                args: vec![value],
            },
            span,
        });
        self.set_reg_ty(dest, Ty::Unit);
    }

    fn mark_pattern_looking(&mut self, pattern: &Pattern) {
        if let Some(meta) = &mut self.mir_meta {
            for (name, span) in pattern.bindings() {
                if let Some(id) = self.resolution.declared_at(span, &name) {
                    meta.looking.insert(id);
                }
            }
        }
    }

    fn bind_search_views(
        &mut self,
        head: &SearchHead,
        owner: BindingId,
        item_ty: &Ty,
        value_owner: Option<BindingId>,
        value_ty: Option<&Ty>,
        skip: BlockId,
        view: bool,
    ) -> Result<(), Untranslated> {
        let SearchHead::Bind {
            pattern,
            pattern_span,
            value,
            ..
        } = head
        else {
            return Ok(());
        };
        if view {
            self.mark_pattern_looking(pattern);
        }
        match pattern {
            Pattern::Bind { name, span, .. } => {
                let uid = self
                    .resolution
                    .declared_at(*span, name)
                    .ok_or(Untranslated(*span))?;
                if !self.binding_types.contains_key(&uid) {
                    self.set_binding_ty(uid, item_ty.clone());
                }
                if uid != owner {
                    let loaded = self.read_minted(owner, name, *span);
                    self.set_reg_ty(loaded, item_ty.clone());
                    self.lay(Instr::Store {
                        binding: uid,
                        name: if view {
                            crate::SEARCH_VIEW.to_string()
                        } else {
                            name.clone()
                        },
                        value: loaded,
                        span: *span,
                    });
                }
            }
            Pattern::Wildcard => {}
            _ => {
                let test = self.read_minted(owner, "walk", *pattern_span);
                self.set_reg_ty(test, item_ty.clone());
                let ok = self.opened();
                self.test_pattern(
                    test,
                    pattern,
                    ok,
                    skip,
                    *pattern_span,
                )?;
                self.switch_to(ok);
                let loaded =
                    self.read_minted(owner, "walk", *pattern_span);
                self.set_reg_ty(loaded, item_ty.clone());
                self.bind_pattern(loaded, pattern)?;
            }
        }
        if let Some(v) = value
            && v.name != "_"
            && let Some(vo) = value_owner
        {
            let vid = self
                .resolution
                .declared_at(v.span, &v.name)
                .ok_or(Untranslated(v.span))?;
            if view && let Some(meta) = &mut self.mir_meta {
                meta.looking.insert(vid);
            }
            let ty = value_ty.cloned().unwrap_or(Ty::Unit);
            let loaded = self.read_minted(vo, &v.name, v.span);
            self.set_reg_ty(loaded, ty.clone());
            self.lay(Instr::Store {
                binding: vid,
                name: if view {
                    crate::SEARCH_VIEW.to_string()
                } else {
                    v.name.clone()
                },
                value: loaded,
                span: v.span,
            });
            if !self.binding_types.contains_key(&vid) {
                self.set_binding_ty(vid, ty);
            }
        }
        Ok(())
    }

    fn claim_map_name(
        &mut self,
        head: &SearchHead,
        owner: BindingId,
        item_ty: &Ty,
    ) -> Result<BindingId, Untranslated> {
        let SearchHead::Bind {
            pattern: Pattern::Bind { name, span, .. },
            ..
        } = head
        else {
            return Ok(owner);
        };
        let uid = self
            .resolution
            .declared_at(*span, name)
            .ok_or(Untranslated(*span))?;
        if uid != owner {
            let moved = self.read_minted(owner, "moved", *span);
            self.set_reg_ty(moved, item_ty.clone());
            self.place_use(moved, Access::Give, *span);
            self.lay(Instr::Store {
                binding: uid,
                name: name.clone(),
                value: moved,
                span: *span,
            });
            if !self.binding_types.contains_key(&uid) {
                self.set_binding_ty(uid, item_ty.clone());
            }
        }
        Ok(uid)
    }

    /// Evaluates an action head for one element. Returns a boolean register,
    /// or `None` when a pattern test already branched to `yes`/`no`.
    fn search_condition(
        &mut self,
        head: &SearchHead,
        rule: &SearchRule,
        owner: BindingId,
        item_ty: &Ty,
        yes: BlockId,
        no: BlockId,
        whole: Span,
        walk: &Walk,
        op_span: Span,
    ) -> Result<Option<Reg>, Untranslated> {
        Ok(match (head, rule) {
            (SearchHead::Bind { cond, .. }, SearchRule::Cond) => {
                self.walks.push(walk.clone());
                let got = self.lowered(cond);
                self.walks.pop();
                Some(got?)
            }
            (
                SearchHead::Arg(arg),
                SearchRule::Value(target_reg),
            ) => {
                let elem =
                    self.read_minted(owner, "walk", arg.span);
                self.set_reg_ty(elem, item_ty.clone());
                let same = self.fresh();
                self.lay(Instr::Set {
                    dest: same,
                    op: Op::Binary {
                        op: BinOp::Eq,
                        left: elem,
                        right: *target_reg,
                    },
                    span: whole,
                });
                Some(same)
            }
            (
                SearchHead::Arg(arg),
                SearchRule::Range { start, end },
            ) => {
                let elem =
                    self.read_minted(owner, "walk", arg.span);
                self.set_reg_ty(elem, item_ty.clone());
                let mut lower = None;
                if let Some(start) = start {
                    let lo = self.fresh();
                    self.lay(Instr::Set {
                        dest: lo,
                        op: Op::Binary {
                            op: BinOp::Ge,
                            left: elem,
                            right: *start,
                        },
                        span: whole,
                    });
                    lower = Some(lo);
                }
                if let Some(end) = end {
                    let up = self.fresh();
                    self.lay(Instr::Set {
                        dest: up,
                        op: Op::Binary {
                            op: BinOp::Lt,
                            left: elem,
                            right: *end,
                        },
                        span: whole,
                    });
                    match lower {
                        Some(lower) => {
                            let both = self.fresh();
                            self.lay(Instr::Set {
                                dest: both,
                                op: Op::Binary {
                                    op: BinOp::And,
                                    left: lower,
                                    right: up,
                                },
                                span: whole,
                            });
                            Some(both)
                        }
                        None => Some(up),
                    }
                } else {
                    lower
                }
            }
            (
                SearchHead::Arg(arg),
                SearchRule::RangeValue { range },
            ) => {
                let elem =
                    self.read_minted(owner, "walk", arg.span);
                self.set_reg_ty(elem, item_ty.clone());
                let inside = self.fresh();
                self.lay(Instr::Set {
                    dest: inside,
                    op: Op::Within {
                        at: elem,
                        list: *range,
                    },
                    span: whole,
                });
                self.set_reg_ty(inside, Ty::Bool);
                Some(inside)
            }
            (
                SearchHead::Arg(arg),
                SearchRule::PredicateValue {
                    callee,
                    takes_ref,
                    arg_span,
                },
            ) => {
                let elem =
                    self.read_minted(owner, "walk", arg.span);
                self.set_reg_ty(elem, item_ty.clone());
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
                if self.mir_meta.is_some() {
                    let sig = match self.meta.types.get(arg.id) {
                        Some(Ty::Fn(sig)) => Some(sig.clone()),
                        _ => None,
                    };
                    let binding = self.resolution.use_at(arg.span);
                    self.pending_call_value = Some(CallValueMeta {
                        binding,
                        sig,
                    });
                }
                self.lay(Instr::Set {
                    dest: matched,
                    op: Op::CallValue {
                        callee: *callee,
                        args: vec![passed],
                    },
                    span: op_span,
                });
                self.set_reg_ty(matched, Ty::Bool);
                Some(matched)
            }
            (
                SearchHead::Arg(arg),
                SearchRule::Predicate {
                    callee,
                    takes_ref,
                    arg_span,
                },
            ) => {
                let elem =
                    self.read_minted(owner, "walk", arg.span);
                self.set_reg_ty(elem, item_ty.clone());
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
                Some(matched)
            }
            (SearchHead::Pattern { pattern, span }, SearchRule::Pattern) => {
                let elem = self.read_minted(owner, "walk", *span);
                self.set_reg_ty(elem, item_ty.clone());
                self.test_pattern(elem, pattern, yes, no, *span)?;
                None
            }
            _ => return Err(Untranslated(whole)),
        })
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
            let seen = (op == ChainOp::When)
                .then(|| self.seen_through(held, binding, span))
                .flatten();
            let carried = seen.unwrap_or_else(|| {
                self.carry_empty_for_binding(held, binding, span, whole)
            });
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

    /// Lowers `sort` and `sort_descending` in place with one state loop.
    fn sort_into(
        &mut self,
        base: &Expr,
        op: SearchOp,
        head: &SearchHead,
        op_span: Span,
        whole: Span,
    ) -> Result<(), Untranslated> {
        let SearchHead::Bind {
            pattern: Pattern::Bind { id, name, span },
            cond,
            ..
        } = head
        else {
            return Err(Untranslated(whole));
        };
        let base_ty = self
            .expr_type(base)
            .ok_or(Untranslated(whole))?;
        let Ty::List(raw_item) = base_ty.behind().clone() else {
            return Err(Untranslated(whole));
        };
        let item_ty = self
            .node_type(*id)
            .unwrap_or_else(|| (*raw_item).clone());
        let key_ty = self
            .expr_type(cond)
            .unwrap_or_else(|| Ty::Int(IntWidth::signed(64)));
        let list = self.lowered_as(base, Access::Write)?;
        let uid = self
            .resolution
            .declared_at(*span, name)
            .ok_or(Untranslated(*span))?;
        if !self.binding_types.contains_key(&uid) {
            self.set_binding_ty(uid, item_ty.clone());
        }
        let place = self.minted();
        self.set_binding_ty(place, Ty::Int(IntWidth::signed(64)));
        let minus = self.lay_i64("-1", op_span);
        self.lay(Instr::Store {
            binding: place,
            name: "place".to_string(),
            value: minus,
            span: op_span,
        });
        let second = self.minted();
        self.set_binding_ty(second, Ty::Bool);
        let before = self.minted();
        self.set_binding_ty(before, Ty::Bool);
        let left = self.minted();
        self.set_binding_ty(left, key_ty.clone());
        let false0 = self.bool_const("false", op_span);
        self.lay(Instr::Store {
            binding: second,
            name: "second".to_string(),
            value: false0,
            span: op_span,
        });
        self.lay(Instr::Store {
            binding: before,
            name: "before".to_string(),
            value: false0,
            span: op_span,
        });
        if let Some(meta) = &mut self.mir_meta {
            meta.looking.insert(uid);
            meta.looking.insert(left);
        }

        let again = self.opened();
        let body = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let place_read = self.read_minted(place, "place", whole);
        self.set_reg_ty(
            place_read,
            Ty::Int(IntWidth::signed(64)),
        );
        let before_read = self.read_minted(before, "before", whole);
        self.set_reg_ty(before_read, Ty::Bool);
        let idx = self.fresh();
        self.lay(Instr::Set {
            dest: idx,
            op: Op::SortNext {
                list,
                at: place_read,
                before: before_read,
            },
            span: op_span,
        });
        self.set_reg_ty(idx, Ty::Int(IntWidth::signed(64)));
        self.lay(Instr::Store {
            binding: place,
            name: "place".to_string(),
            value: idx,
            span: whole,
        });
        let zero = self.lay_i64("0", whole);
        let done = self.fresh();
        self.lay(Instr::Set {
            dest: done,
            op: Op::Binary {
                op: BinOp::Lt,
                left: idx,
                right: zero,
            },
            span: whole,
        });
        self.set_reg_ty(done, Ty::Bool);
        self.seal_with(End::Branch {
            cond: done,
            then: after,
            other: body,
        });

        self.switch_to(body);
        let elem = self.fresh();
        self.lay(Instr::Set {
            dest: elem,
            op: Op::Index { base: list, at: idx },
            span: whole,
        });
        self.set_reg_ty(elem, item_ty.clone());
        self.lay(Instr::Store {
            binding: uid,
            name: crate::SEARCH_VIEW.to_string(),
            value: elem,
            span: *span,
        });
        self.set_reg_ty(elem, item_ty.clone());
        let key = self.lowered(cond)?;
        self.set_reg_ty(key, key_ty.clone());
        let second_read = self.read_minted(second, "second", whole);
        self.set_reg_ty(second_read, Ty::Bool);
        let keep_first = self.opened();
        let keep_second = self.opened();
        self.seal_with(End::Branch {
            cond: second_read,
            then: keep_second,
            other: keep_first,
        });
        self.switch_to(keep_first);
        self.lay(Instr::Store {
            binding: left,
            name: crate::SEARCH_VIEW.to_string(),
            value: key,
            span: whole,
        });
        let yes = self.bool_const("true", whole);
        self.lay(Instr::Store {
            binding: second,
            name: "second".to_string(),
            value: yes,
            span: whole,
        });
        self.seal_with(End::Goto(again));
        self.switch_to(keep_second);
        let left_read = self.read_minted(left, "left", whole);
        self.set_reg_ty(left_read, key_ty.clone());
        let cmp = self.fresh();
        self.lay(Instr::Set {
            dest: cmp,
            op: Op::Binary {
                op: if op == SearchOp::SortDescending {
                    BinOp::Gt
                } else {
                    BinOp::Lt
                },
                left: left_read,
                right: key,
            },
            span: whole,
        });
        self.set_reg_ty(cmp, Ty::Bool);
        self.lay(Instr::Store {
            binding: before,
            name: "before".to_string(),
            value: cmp,
            span: whole,
        });
        let no = self.bool_const("false", whole);
        self.lay(Instr::Store {
            binding: second,
            name: "second".to_string(),
            value: no,
            span: whole,
        });
        self.seal_with(End::Goto(again));
        self.switch_to(after);
        Ok(())
    }

    fn bool_const(&mut self, text: &str, span: Span) -> Reg {
        let reg = self.fresh();
        self.lay(Instr::Set {
            dest: reg,
            op: Op::Const(text.to_string()),
            span,
        });
        self.set_reg_ty(reg, Ty::Bool);
        reg
    }

    /// Lowers actions `find`, `any`, `count`, `keep`, `map`, `sum`, including
    /// a chain of `keep`/`map` stages in one loop.
    pub(super) fn search_into(
        &mut self,
        call_id: NodeId,
        target: Option<(BindingId, &str, Span)>,
        base: &Expr,
        op: SearchOp,
        head: &SearchHead,
        (op_span, whole): (Span, Span),
        _test: Option<Ty>,
    ) -> Result<(), Untranslated> {
        if let SearchHead::Arg(arg) = head {
            let owner = self.expr_type(base);
            let method = matches!(
                owner.as_ref().map(|t| t.behind().clone()),
                Some(Ty::Data(..) | Ty::Cell(_) | Ty::Addr(_))
            );
            if method {
                let synthetic = Expr {
                    id: call_id,
                    span: whole,
                    kind: ExprKind::MethodCall {
                        base: Box::new(base.clone()),
                        name: op.name().to_string(),
                        name_span: op_span,
                        args: vec![arg.clone()],
                    },
                };
                let got = self.lowered_as(&synthetic, Access::Give)?;
                if let Some((binding, name, span)) = target {
                    self.lay_store_as(
                        StoreRole::Bind { inherits: false },
                        Instr::Store {
                            binding,
                            name: name.to_string(),
                            value: got,
                            span,
                        },
                    );
                }
                return Ok(());
            }
        }
        if matches!(op, SearchOp::Sort | SearchOp::SortDescending) {
            return self.sort_into(base, op, head, op_span, whole);
        }
        let mut inner_raw: Vec<(SearchOp, &SearchHead, Span, Span)> =
            Vec::new();
        let mut source = base;
        while let ExprKind::SearchCall {
            base: inner_base,
            op: inner_op,
            op_span: inner_span,
            head: inner_head,
        } = &source.kind
        {
            if matches!(inner_op, SearchOp::Keep | SearchOp::Map) {
                inner_raw.push((
                    *inner_op,
                    inner_head,
                    *inner_span,
                    source.span,
                ));
                source = inner_base;
            } else {
                break;
            }
        }
        inner_raw.reverse();
        let first_op =
            inner_raw.first().map(|x| x.0).unwrap_or(op);
        let first_head =
            inner_raw.first().map(|x| x.1).unwrap_or(head);
        let first_pair = matches!(
            first_head,
            SearchHead::Bind { value: Some(_), .. }
        );
        let source_ty = self.expr_type(source);
        let (item_opt, value_opt) =
            self.source_item_types(source_ty.as_ref());
        let base_item = item_opt.unwrap_or(Ty::Unit);
        let value_ty = if first_pair { value_opt } else { None };

        let mut actions: Vec<SearchAction> = Vec::new();
        let mut cur_item = base_item.clone();
        for (i, (sop, shead, sop_span, s_whole)) in
            inner_raw.iter().enumerate()
        {
            let out = match sop {
                SearchOp::Keep => Some(cur_item.clone()),
                SearchOp::Map => Some(self.search_cond_type(shead)),
                _ => None,
            };
            actions.push(SearchAction {
                op: *sop,
                head: shead,
                op_span: *sop_span,
                whole: *s_whole,
                value_in: if i == 0 { value_ty.clone() } else { None },
                item_out: out.clone(),
                item: cur_item.clone(),
            });
            if let Some(out) = out {
                cur_item = out;
            }
        }
        let final_out = match op {
            SearchOp::Keep => Some(cur_item.clone()),
            SearchOp::Map | SearchOp::Sum => {
                Some(self.search_cond_type(head))
            }
            _ => None,
        };
        let final_value_in = if inner_raw.is_empty() {
            value_ty.clone()
        } else {
            None
        };
        let final_is_stage = matches!(op, SearchOp::Keep | SearchOp::Map);

        let deref = matches!(
            &source.kind,
            ExprKind::Unary {
                op: fortis_tree::UnOp::Deref,
                ..
            }
        );
        let takes = !deref
            && matches!(
                first_op,
                SearchOp::Find | SearchOp::Keep | SearchOp::Map
            );
        let access = if takes {
            Access::Walk
        } else {
            Access::Search
        };
        let copy_item = matches!(
            base_item,
            Ty::Int(_) | Ty::Float(_) | Ty::Decimal | Ty::Char | Ty::Bool | Ty::Range(_)
        );
        let source_moves = takes
            && !deref
            && !copy_item
            && matches!(
                self.expr_type(source),
                Some(Ty::List(_))
            );
        let mut move_walk = None;
        let held = if self.is_place(source) {
            if self.mir_meta.is_some() {
                let value = self.lowered_as(source, Access::Project)?;
                self.use_with_type(value, access, source.span, None);
                move_walk = Some(value);
            }
            None
        } else {
            let value = self.lowered_as(source, Access::Project)?;
            if self.mir_meta.is_some() {
                self.use_with_type(value, access, source.span, None);
                move_walk = Some(value);
            }
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "walk".to_string(),
                value,
                span: source.span,
            });
            Some(id)
        };

        let mut inner_rules = Vec::with_capacity(actions.len());
        for action in &actions {
            inner_rules.push(
                self.search_rule(action.head, Some(&action.item))?,
            );
        }
        let final_rule =
            self.search_rule(head, Some(&cur_item))?;

        let mut result_list = None;
        let mut sum_acc = None;
        match op {
            SearchOp::Keep | SearchOp::Map => {
                let out_ty = final_out.clone().unwrap_or(Ty::Unit);
                let list_ty = Ty::List(Box::new(out_ty));
                let list = self.minted();
                self.set_binding_ty(list, list_ty.clone());
                let init = self.fresh();
                self.lay(Instr::Set {
                    dest: init,
                    op: Op::List(Vec::new()),
                    span: whole,
                });
                self.set_reg_ty(init, list_ty);
                self.lay(Instr::Store {
                    binding: list,
                    name: "kept".to_string(),
                    value: init,
                    span: whole,
                });
                result_list = Some(list);
            }
            SearchOp::Sum => {
                let ty = final_out.clone().unwrap_or(Ty::Int(
                    IntWidth::signed(64),
                ));
                let acc = self.minted();
                self.set_binding_ty(acc, ty.clone());
                let zero = self.fresh();
                self.lay(Instr::Set {
                    dest: zero,
                    op: Op::Const("0".to_string()),
                    span: whole,
                });
                self.set_reg_ty(zero, ty);
                self.lay(Instr::Store {
                    binding: acc,
                    name: "sum".to_string(),
                    value: zero,
                    span: whole,
                });
                sum_acc = Some(acc);
            }
            _ => {
                if let Some((id, name, span)) = target {
                    let (text, layer, at) = match op {
                        SearchOp::Find => (None, Layer::Carried, op_span),
                        SearchOp::Any => {
                            (Some("false"), Layer::Produced, span)
                        }
                        SearchOp::Count => {
                            (Some("0"), Layer::Produced, span)
                        }
                        _ => return Err(Untranslated(whole)),
                    };
                    let init = self.fresh();
                    let init = match text {
                        Some(t) => {
                            self.lay(Instr::Set {
                                dest: init,
                                op: Op::Const(t.to_string()),
                                span: at,
                            });
                            if op == SearchOp::Count {
                                self.set_reg_ty(
                                    init,
                                    Ty::Int(IntWidth::signed(64)),
                                );
                            }
                            init
                        }
                        None => {
                            if !self.binding_types.contains_key(&id)
                                && let Some(ty) =
                                    self.effective_at(whole)
                            {
                                self.set_binding_ty(id, ty);
                            }
                            self.lay_step_empty(
                                init, at, id, span, whole,
                            )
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
            }
        }

        let pos_id = self.minted();
        let zero = self.lay_i64("0", source.span);
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: zero,
            span: source.span,
        });
        let again = self.opened();
        let body = self.opened();
        let skip = self.opened();
        let after = self.opened();
        let hit = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let walk = Walk {
            source: source.clone(),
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
        let source_reg = self.again(source, held, "walk")?;
        let at_reg = self.read_minted(pos_id, "place", whole);
        let first_elem_span = match first_head {
            SearchHead::Bind { pattern_span, .. } => *pattern_span,
            SearchHead::Pattern { span, .. } => *span,
            SearchHead::Arg(arg) => match &arg.kind {
                ExprKind::Range { start: Some(start), .. } => {
                    start.span
                }
                _ => arg.span,
            },
        };
        let key_owner = {
            let id = self.minted();
            self.set_binding_ty(id, base_item.clone());
            id
        };
        if !self.binding_types.contains_key(&key_owner) {
            self.set_binding_ty(key_owner, base_item.clone());
        }
        let next_key = self.fresh();
        self.lay(Instr::Set {
            dest: next_key,
            op: Op::Next {
                source: source_reg,
                at: at_reg,
                value: false,
            },
            span: first_elem_span,
        });
        self.set_reg_ty(next_key, base_item.clone());
        self.lay_store_as(
            StoreRole::Bind { inherits: false },
            Instr::Store {
                binding: key_owner,
                name: if source_moves {
                    "element".to_string()
                } else {
                    crate::SEARCH_VIEW.to_string()
                },
                value: next_key,
                span: first_elem_span,
            },
        );
        let mut value_owner = None;
        if first_pair
            && let Some(vty) = value_ty.clone()
        {
            let vo = self.minted();
            self.set_binding_ty(vo, vty.clone());
            let next_val = self.fresh();
            let val_span = match first_head {
                SearchHead::Bind { value: Some(v), .. } => v.span,
                _ => first_elem_span,
            };
            self.lay(Instr::Set {
                dest: next_val,
                op: Op::Next {
                    source: source_reg,
                    at: at_reg,
                    value: true,
                },
                span: val_span,
            });
            self.set_reg_ty(next_val, vty.clone());
            self.lay_store_as(
                StoreRole::Bind { inherits: false },
                Instr::Store {
                    binding: vo,
                    name: if source_moves {
                        "value".to_string()
                    } else {
                        crate::SEARCH_VIEW.to_string()
                    },
                    value: next_val,
                    span: val_span,
                },
            );
            value_owner = Some(vo);
        }
        let one = self.lay_i64("1", source.span);
        let next_pos = self.fresh();
        self.lay(Instr::Set {
            dest: next_pos,
            op: Op::Binary {
                op: BinOp::Add,
                left: at_reg,
                right: one,
            },
            span: source.span,
        });
        self.set_reg_ty(next_pos, Ty::Int(IntWidth::signed(64)));
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: whole,
        });

        let pushed_scope = move_walk.is_some();
        if pushed_scope {
            self.ownership_scopes.extend(move_walk);
        }

        let mut current_owner = key_owner;
        let mut current_item = base_item.clone();
        let current_value_owner = value_owner;

        for (idx, action) in actions.iter().enumerate() {
            let rule = &inner_rules[idx];
            match action.op {
                SearchOp::Keep => {
                    self.bind_search_views(
                        action.head,
                        current_owner,
                        &current_item,
                        if idx == 0 {
                            current_value_owner
                        } else {
                            None
                        },
                        action.value_in.as_ref(),
                        skip,
                        true,
                    )?;
                    let pass = self.opened();
                    let branched = self.search_condition(
                        action.head,
                        rule,
                        current_owner,
                        &current_item,
                        pass,
                        skip,
                        action.whole,
                        &walk,
                        action.op_span,
                    )?;
                    if let Some(cond_reg) = branched {
                        self.seal_with(End::Branch {
                            cond: cond_reg,
                            then: pass,
                            other: skip,
                        });
                    }
                    self.switch_to(pass);
                }
                SearchOp::Map => {
                    current_owner = self.claim_map_name(
                        action.head,
                        current_owner,
                        &current_item,
                    )?;
                    self.bind_search_views(
                        action.head,
                        current_owner,
                        &current_item,
                        if idx == 0 {
                            current_value_owner
                        } else {
                            None
                        },
                        action.value_in.as_ref(),
                        skip,
                        false,
                    )?;
                    let SearchHead::Bind { cond, .. } = action.head
                    else {
                        return Err(Untranslated(action.whole));
                    };
                    self.walks.push(walk.clone());
                    let got = self.lowered_as(cond, Access::Give);
                    self.walks.pop();
                    let got = got?;
                    let out = action
                        .item_out
                        .clone()
                        .unwrap_or(Ty::Unit);
                    let next_owner = self.minted();
                    self.set_binding_ty(next_owner, out.clone());
                    self.lay(Instr::Store {
                        binding: next_owner,
                        name: "mapped".to_string(),
                        value: got,
                        span: action.whole,
                    });
                    current_owner = next_owner;
                    current_item = out;
                }
                _ => return Err(Untranslated(action.whole)),
            }
        }

        if final_is_stage {
            match op {
                SearchOp::Map => {
                    current_owner = self.claim_map_name(
                        head,
                        current_owner,
                        &current_item,
                    )?;
                    self.bind_search_views(
                        head,
                        current_owner,
                        &current_item,
                        if actions.is_empty() {
                            current_value_owner
                        } else {
                            None
                        },
                        final_value_in.as_ref(),
                        skip,
                        false,
                    )?;
                    let SearchHead::Bind { cond, .. } = head else {
                        return Err(Untranslated(whole));
                    };
                    self.walks.push(walk.clone());
                    let got = self.lowered_as(cond, Access::Give);
                    self.walks.pop();
                    let got = got?;
                    let list = result_list.ok_or(Untranslated(whole))?;
                    self.search_push(list, got, whole);
                    self.seal_with(End::Goto(again));
                }
                SearchOp::Keep => {
                    self.bind_search_views(
                        head,
                        current_owner,
                        &current_item,
                        if actions.is_empty() {
                            current_value_owner
                        } else {
                            None
                        },
                        final_value_in.as_ref(),
                        skip,
                        true,
                    )?;
                    let pass = self.opened();
                    let branched = self.search_condition(
                        head,
                        &final_rule,
                        current_owner,
                        &current_item,
                        pass,
                        skip,
                        whole,
                        &walk,
                        op_span,
                    )?;
                    if let Some(cond_reg) = branched {
                        self.seal_with(End::Branch {
                            cond: cond_reg,
                            then: pass,
                            other: skip,
                        });
                    }
                    self.switch_to(pass);
                    let list = result_list.ok_or(Untranslated(whole))?;
                    let elem = self.read_minted(
                        current_owner,
                        "kept",
                        whole,
                    );
                    self.set_reg_ty(elem, current_item.clone());
                    self.place_use(elem, Access::Give, whole);
                    self.search_push(list, elem, whole);
                    self.seal_with(End::Goto(again));
                }
                _ => return Err(Untranslated(whole)),
            }
        } else {
            match op {
                SearchOp::Sum => {
                    self.bind_search_views(
                        head,
                        current_owner,
                        &current_item,
                        if actions.is_empty() {
                            current_value_owner
                        } else {
                            None
                        },
                        final_value_in.as_ref(),
                        skip,
                        true,
                    )?;
                    let SearchHead::Bind { cond, .. } = head else {
                        return Err(Untranslated(whole));
                    };
                    self.walks.push(walk.clone());
                    let got = self.lowered(cond);
                    self.walks.pop();
                    let got = got?;
                    let sum_ty = final_out.clone().unwrap_or(Ty::Int(
                        IntWidth::signed(64),
                    ));
                    let acc = sum_acc.ok_or(Untranslated(whole))?;
                    let had = self.read_minted(acc, "sum", whole);
                    self.set_reg_ty(had, sum_ty.clone());
                    let plus = self.fresh();
                    self.lay(Instr::Set {
                        dest: plus,
                        op: Op::Binary {
                            op: BinOp::Add,
                            left: had,
                            right: got,
                        },
                        span: whole,
                    });
                    self.set_reg_ty(plus, sum_ty.clone());
                    self.lay(Instr::Store {
                        binding: acc,
                        name: "sum".to_string(),
                        value: plus,
                        span: whole,
                    });
                    self.seal_with(End::Goto(again));
                }
                SearchOp::Find | SearchOp::Any | SearchOp::Count => {
                    self.bind_search_views(
                        head,
                        current_owner,
                        &current_item,
                        if actions.is_empty() {
                            current_value_owner
                        } else {
                            None
                        },
                        final_value_in.as_ref(),
                        skip,
                        true,
                    )?;
                    let branched = self.search_condition(
                        head,
                        &final_rule,
                        current_owner,
                        &current_item,
                        hit,
                        skip,
                        whole,
                        &walk,
                        op_span,
                    )?;
                    if let Some(cond_reg) = branched {
                        self.seal_with(End::Branch {
                            cond: cond_reg,
                            then: hit,
                            other: skip,
                        });
                    }
                }
                _ => return Err(Untranslated(whole)),
            }
        }

        if pushed_scope {
            self.ownership_scopes.pop();
        }
        self.switch_to(skip);
        self.seal_with(End::Goto(again));

        if matches!(op, SearchOp::Find | SearchOp::Any | SearchOp::Count) {
            self.switch_to(hit);
            if op != SearchOp::Count {
                self.walk_more(&walk)?;
            }
            if let Some((id, name, span)) = target {
                match op {
                    SearchOp::Find => {
                        let got = self.read_minted(
                            current_owner,
                            "found",
                            span,
                        );
                        self.set_reg_ty(got, current_item.clone());
                        self.place_use(got, Access::Give, span);
                        let stored = self.wrap_for_binding(got, id, span);
                        self.lay(Instr::Store {
                            binding: id,
                            name: name.to_string(),
                            value: stored,
                            span,
                        });
                        self.stepped(id, stored, Layer::Produced, whole);
                    }
                    SearchOp::Any => {
                        let yes = self.fresh();
                        self.lay(Instr::Set {
                            dest: yes,
                            op: Op::Const("true".to_string()),
                            span,
                        });
                        self.set_reg_ty(yes, Ty::Bool);
                        self.lay(Instr::Store {
                            binding: id,
                            name: name.to_string(),
                            value: yes,
                            span,
                        });
                        self.stepped(id, yes, Layer::Produced, whole);
                    }
                    SearchOp::Count => {
                        self.search_count_inc(id, name, span);
                    }
                    _ => {}
                }
            }
            self.seal_with(End::Goto(if op == SearchOp::Count {
                again
            } else {
                after
            }));
        }

        self.switch_to(after);
        if let Some((id, name, span)) = target {
            match op {
                SearchOp::Keep | SearchOp::Map => {
                    if let Some(list) = result_list {
                        let got =
                            self.read_minted(list, "kept", span);
                        self.place_use(got, Access::Give, span);
                        let stored =
                            self.wrap_for_binding(got, id, span);
                        self.lay(Instr::Store {
                            binding: id,
                            name: name.to_string(),
                            value: stored,
                            span,
                        });
                        self.stepped(
                            id,
                            stored,
                            Layer::Produced,
                            whole,
                        );
                    }
                }
                SearchOp::Sum => {
                    if let Some(acc) = sum_acc {
                        let got = self.read_minted(acc, "sum", span);
                        self.place_use(got, Access::Give, span);
                        let stored =
                            self.wrap_for_binding(got, id, span);
                        self.lay(Instr::Store {
                            binding: id,
                            name: name.to_string(),
                            value: stored,
                            span,
                        });
                        self.stepped(
                            id,
                            stored,
                            Layer::Produced,
                            whole,
                        );
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn search_count_inc(
        &mut self,
        id: BindingId,
        name: &str,
        span: Span,
    ) {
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
        self.set_reg_ty(one, Ty::Int(IntWidth::signed(64)));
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
        self.set_reg_ty(plus, Ty::Int(IntWidth::signed(64)));
        self.lay(Instr::Store {
            binding: id,
            name: name.to_string(),
            value: plus,
            span,
        });
    }
}
