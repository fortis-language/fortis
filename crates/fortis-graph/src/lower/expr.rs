use super::*;

impl<'a> Lower<'a> {
    /// Lowers an expression into a register.
    ///
    /// Internal forks (short-circuit operators, chained comparisons, `match`, chain
    /// steps) merge through a synthetic binding read back after the fork.
    pub(super) fn lowered(&mut self, e: &Expr) -> Result<Reg, Untranslated> {
        self.lowered_as(e, Access::Read)
    }

    pub(super) fn lowered_as(&mut self, e: &Expr, access: Access) -> Result<Reg, Untranslated> {
        if is_fork(e, &self.meta) {
            let name = fork_name(e);
            let id = self.minted();
            self.lower_into_as(id, name, e.span, e, access)?;
            let value = self.read_minted(id, name, e.span);
            let views_answer = match &e.kind {
                ExprKind::SearchCall { op: SearchOp::Find, .. } => true,
                ExprKind::ChainCall { op: ChainOp::When, base, .. } => !source_place(base),
                _ => false,
            };
            if !views_answer && let Some(meta) = &mut self.mir_meta {
                meta.owned_answers.insert(value);
            }
            return Ok(value);
        }
        let op = match &e.kind {
            ExprKind::Char(c) => Op::Const(format!("{c:?}")),
            ExprKind::Int(text)
            | ExprKind::Dec(text)
            | ExprKind::Float(text) => Op::Const(text.clone()),
            ExprKind::Bool(yes) => Op::Const(
                if *yes { "true" } else { "false" }.to_string(),
            ),
            ExprKind::Name(name) if self.resolution.function_name(name, e.span) => {
                Op::FnValue { name: name.clone(), captured: Vec::new() }
            }
            ExprKind::Name(name)
                if self
                    .resolution
                    .use_at(e.span)
                    .is_some_and(|id| self.lifted.contains_key(&id)) =>
            {
                let id = self
                    .resolution
                    .use_at(e.span)
                    .expect("checked just above");
                Op::FnValue {
                    name: self.lifted[&id].clone(),
                    captured: Vec::new(),
                }
            }
            ExprKind::Name(name) => {
                let binding = self
                    .resolution
                    .use_at(e.span)
                    .ok_or(Untranslated(e.span))?;
                let binding = self
                    .params_at_call
                    .get(&binding)
                    .copied()
                    .unwrap_or(binding);
                let constant = self
                    .resolution
                    .binding(binding)
                    .is_some_and(|b| b.kind == BindingKind::Constant);
                if constant {
                    Op::BeforeRun { name: name.clone() }
                } else {
                    Op::Load {
                        binding,
                        name: name.clone(),
                    }
                }
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } if matches!(value.kind, ExprKind::Int(_)) => {
                let ExprKind::Int(text) = &value.kind else {
                    return Err(Untranslated(e.span));
                };
                Op::Const(format!("-{text}"))
            }
            ExprKind::Unary { op, value } => {
                let mode = match op {
                    UnOp::Addr | UnOp::AddrMut | UnOp::Deref => Access::Project,
                    _ => Access::Read,
                };
                let inner = self.lowered_as(value, mode)?;
                if matches!(op, UnOp::Addr | UnOp::AddrMut) {
                    let mode = if *op == UnOp::AddrMut { Access::MutBorrow } else { Access::Borrow };
                    self.place_use(inner, mode, e.span);
                }
                Op::Unary { op: *op, value: inner }
            }
            ExprKind::Binary { op, left, right }
                if !matches!(op, BinOp::And | BinOp::Or) =>
            {
                let got = self.operands_as(&[left, right], |_| Access::Read, true)?;
                Op::Binary {
                    op: *op,
                    left: got[0],
                    right: got[1],
                }
            }
            ExprKind::CallValue { callee, args } => self.call_value(callee, args)?,
            ExprKind::Fn(f) => {
                let mut captured = Vec::new();
                for c in &f.captures {
                    let name = Expr::with_id(c.id, ExprKind::Name(c.name.clone()), c.name_span);
                    let value = self.lowered_as(
                        &name, if c.copy { Access::Read } else { Access::Capture },
                    )?;
                    if c.copy {
                        let dest = self.fresh();
                        self.lay(Instr::Set {
                            dest,
                            op: Op::MethodCall {
                                base: value,
                                name: copy_name(self.meta.types.get(c.id)).to_string(),
                                args: Vec::new(),
                            },
                            span: c.span,
                        });
                        captured.push(dest);
                    } else {
                        captured.push(value);
                    }
                }
                Op::FnValue {
                    name: self.lift(&f.lifted(), f.captures.clone()),
                    captured,
                }
            }
            ExprKind::Call { callee, args, .. } => {
                let head = Expr::call_head(callee, e.span);
                let lifted = self
                    .resolution
                    .use_at(head.span)
                    .and_then(|id| self.lifted.get(&id))
                    .cloned();
                if let Some(name) = lifted {
                    Op::Call { callee: name, args: self.call_args(args, callee)? }
                } else if let Some(head) =
                    self.resolution.local_call(callee, e.span)
                {
                    self.call_value(&head, args)?
                } else {
                    Op::Call { callee: callee.clone(), args: self.call_args(args, callee)? }
                }
            }

            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            } if (name == "push~" || name == "put~")
                && self.in_compensation > 0 =>
            {
                let plain = name.trim_end_matches('~');
                let expr = Expr::with_id(
                    e.id,
                    ExprKind::MethodCall {
                        base: base.clone(),
                        name: plain.to_string(),
                        name_span: *name_span,
                        args: args.clone(),
                    },
                    e.span,
                );
                return self.lowered_as(&expr, access);
            }
            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            } if name == "push~" || name == "put~" => {
                return self.undoable_change(e, *name_span, base, name, args);
            }
            ExprKind::MethodCall {
                base,
                name,
                args,
                ..
            } if name == "has"
                && args.len() == 1
                && self
                    .meta
                    .types
                    .get(base.id)
                    .is_some_and(|t| matches!(t.behind(), Ty::Map(..))) =>
            {
                let got = self.operands_as(
                    &[base, &args[0]],
                    |i| if i == 0 { Access::Project } else { Access::Read },
                    true,
                )?;
                Op::Within {
                    at: got[1],
                    list: got[0],
                }
            }
            ExprKind::MethodCall {
                base, name, args, ..
            } => {
                let mut all: Vec<&Expr> = vec![base];
                all.extend(args.iter());
                let receiver = self.meta.types.get(base.id);
                let owned = matches!(receiver, Some(Ty::Data(..) | Ty::Enum(_) | Ty::Cell(_) | Ty::Addr(_)));
                let behind = receiver.map(Ty::behind);
                let query = matches!(
                    (behind, name.as_str()),
                    (Some(Ty::List(_)), "first" | "last" | "at")
                    | (Some(Ty::Map(..)), "get")
                    | (Some(Ty::Optional(..)), "or" | "or_stop")
                );
                let given = matches!(access, Access::Give | Access::ReturnCell | Access::Capture | Access::Letter | Access::Take);
                let test = self.meta.types.get(e.id).cloned();
                let takes = matches!((behind, name.as_str()), (Some(Ty::Map(..)), "remove"));
                let mir_name = if takes {
                    "take~"
                } else if name == "copy" {
                    copy_name(receiver)
                } else {
                    name.as_str()
                };
                let base_mode = match (behind, name.as_str()) {
                    (_, "mut_ref") => Access::Write,
                    (Some(Ty::List(_) | Ty::Map(..)), "pop" | "remove") => Access::Pop,
                    (Some(Ty::List(_)), "push") => Access::Push,
                    (Some(Ty::Map(..)), "put") => Access::Update,
                    (Some(Ty::Data(t, _)), method) if self.mutating_method(t, method) => Access::Write,
                    _ if given && query && test.as_ref().is_some_and(can_move) => Access::Take,
                    _ => Access::Read,
                };
                let arg_mode = if matches!(receiver, Some(Ty::Cell(_) | Ty::Addr(_))) {
                    Access::Letter
                } else if owned || matches!(name.as_str(), "push" | "put")
                    || (given && name == "or" && matches!(behind, Some(Ty::Optional(..))))
                {
                    Access::Give
                } else {
                    Access::Read
                };
                let modes = |i| if i != 0 {
                    arg_mode
                } else if base_mode == Access::Take && !source_place(base) {
                    Access::Give
                } else {
                    Access::Project
                };
                let mut got = self.operands_with_receiver(&all, modes, true, Some((base_mode, test)))?;
                let base_reg = got.remove(0);
                if !matches!(base_mode, Access::Take) && !args.is_empty() {
                    let finish = match base_mode {
                        Access::Write | Access::Update | Access::Push | Access::Pop => Access::FinishWrite,
                        _ => Access::FinishRead,
                    };
                    self.place_use(base_reg, finish, base.span);
                }
                let base = base_reg;
                Op::MethodCall {
                    base,
                    name: mir_name.to_string(),
                    args: got,
                }
            }
            ExprKind::Index { base, at } => {
                let whole = self.part_access(e, base, access);
                let got = self.operands_as(
                    &[base, at], |i| if i == 0 { whole } else { Access::Read }, true,
                )?;
                if let Some(&binding) =
                    self.index_values.get(&at.id.0)
                {
                    self.lay(Instr::Store {
                        binding,
                        name: "index".to_string(),
                        value: got[1],
                        span: at.span,
                    });
                }
                Op::Index {
                    base: got[0],
                    at: got[1],
                }
            }
            ExprKind::ListLit(items) => Op::List(self.each(items)?),
            ExprKind::Create { name, args } => Op::Create {
                name: name.clone(),
                args: self.each(args)?,
            },
            ExprKind::Ask(inner) => self.letter(Letter::Ask, inner)?,
            ExprKind::Range { start, end } => {
                let Some(start) = start.as_deref() else {
                    return Err(Untranslated(e.span));
                };
                let mut all: Vec<&Expr> = vec![start];
                all.extend(end.as_deref());
                let got = self.operands(&all)?;
                Op::Range {
                    start: got[0],
                    end: got.get(1).copied(),
                }
            }
            ExprKind::Member { base, name, .. }
                if matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none() =>
            {
                Op::Variant {
                    name: self.variant_name(base, name)?,
                    fields: Vec::new(),
                }
            }
            ExprKind::Member { base, name, .. } => Op::Field {
                base: self.lowered_as(base, self.part_access(e, base, access))?,
                name: name.clone(),
            },
            ExprKind::VariantLit {
                base,
                variant,
                fields,
                ..
            } => {
                let name = self.variant_name(base, variant)?;
                Op::Variant {
                    name,
                    fields: self.named(fields)?,
                }
            }
            ExprKind::StructLit { name, fields, .. } => Op::Record {
                name: name.clone(),
                fields: self.named(fields)?,
            },
            ExprKind::Str(parts)
                if parts
                    .iter()
                    .all(|p| matches!(p, StrPart::Text(_)))
                    && self.meta.types.get(e.id) != Some(&Ty::Text) =>
            {
                let mut text = String::from("\"");
                for p in parts {
                    if let StrPart::Text(t) = p {
                        text.push_str(t);
                    }
                }
                text.push('"');
                Op::Const(text)
            }
            ExprKind::Str(parts) => {
                let inner: Vec<&Expr> = parts
                    .iter()
                    .filter_map(|p| match p {
                        StrPart::Expr(x) => Some(x),
                        StrPart::Text(_) | StrPart::Why(_) => None,
                    })
                    .collect();
                let texts: Vec<Option<Expr>> = (0..inner.len())
                    .map(|at| {
                        let early = text_at_its_turn(&inner, at, self.resolution, self.meta.types);
                        early.then(|| {
                            let slot = inner[at].clone();
                            let span = slot.span;
                            Expr::new(ExprKind::Str(vec![StrPart::Expr(slot)]), span)
                        })
                    })
                    .collect();
                let inner: Vec<&Expr> = inner
                    .iter()
                    .zip(&texts)
                    .map(|(slot, text)| text.as_ref().unwrap_or(slot))
                    .collect();
                let mut values = self
                    .operands_as(&inner, |_| Access::Read, true)?
                    .into_iter();
                let mut pieces = Vec::with_capacity(parts.len());
                for p in parts {
                    match p {
                        StrPart::Text(t) => {
                            pieces.push(Piece::Text(t.clone()));
                        }
                        StrPart::Expr(_) => {
                            let r = values
                                .next()
                                .expect("every interpolation has a value");
                            pieces.push(Piece::Value(r));
                        }
                        StrPart::Why(at) => {
                            let id = *self
                                .reasons
                                .last()
                                .ok_or(Untranslated(*at))?;
                            let r = self.read_minted(id, PARKED, *at);
                            pieces.push(Piece::Value(r));
                        }
                    }
                }
                Op::Join(pieces)
            }
            ExprKind::Empty => self.empty_op(e.span),
            ExprKind::Fault(inner) => {
                let value = self.lowered_as(inner, Access::Give)?;
                let cause = if let Some(arm) =
                    self.meta.passed_fault(e.id)
                {
                    let binding = *self
                        .arm_reasons
                        .get(&arm)
                        .ok_or(Untranslated(e.span))?;
                    let held =
                        self.read_minted(binding, PARKED, e.span);
                    Some(self.method_op(
                        held,
                        "cause~",
                        Vec::new(),
                        e.span,
                    ))
                } else {
                    None
                };
                let site = if cause.is_some() {
                    crate::ir::UNPLACED
                } else {
                    self.site_at(e.span)
                };
                Op::Fault { value, cause, site }
            }
            _ => return Err(Untranslated(e.span)),
        };
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op,
            span: e.span,
        });
        if matches!(e.kind, ExprKind::Create { .. })
            && self.bound_create != Some(e.span)
        {
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "$cell".to_string(),
                value: dest,
                span: e.span,
            });
            let decl = self.here();
            if let Some(frame) = self.cell_frames.last_mut() {
                frame.push(CellOwner {
                    binding: id,
                    name: "$cell".to_string(),
                    span: e.span,
                    optional: false,
                    decl,
                    alive: None,
                });
            }
        }
        if let Some(meta) = &mut self.mir_meta
            && let Some(ty) = self.meta.types.get(e.id)
        {
            meta.source_types.insert(dest, ty.clone());
        }
        if !matches!(access, Access::Project | Access::Replay)
            && matches!(e.kind, ExprKind::Name(_) | ExprKind::Member { .. }
                | ExprKind::Index { .. } | ExprKind::Unary { op: UnOp::Deref, .. })
        {
            self.place_use(dest, access, e.span);
        }
        let dest = self.wrap_if_injected(dest, e.span);
        Ok(dest)
    }

    fn cache_place_part(
        &mut self,
        e: &Expr,
        access: Access,
        saved: &mut std::collections::HashMap<u32, BindingId>,
        replay: bool,
    ) -> Result<Reg, Untranslated> {
        if replay {
            let id = *saved
                .get(&e.id.0)
                .ok_or(Untranslated(e.span))?;
            return Ok(self.read_minted(id, PARKED, e.span));
        }
        let value = self.lowered_as(e, access)?;
        let id = self.minted();
        self.lay(Instr::Store {
            binding: id,
            name: PARKED.to_string(),
            value,
            span: e.span,
        });
        saved.insert(e.id.0, id);
        Ok(value)
    }

    /// Lowers a place base once or replays it in another block.
    ///
    /// Dynamic index and pointer operands are saved at their first
    /// evaluation, so replaying the place never evaluates them twice.
    pub(super) fn lower_place_cached(
        &mut self,
        e: &Expr,
        saved: &mut std::collections::HashMap<u32, BindingId>,
        replay: bool,
    ) -> Result<Reg, Untranslated> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let inner = if source_place(value) {
                    self.lower_place_cached(value, saved, replay)?
                } else {
                    self.cache_place_part(
                        value,
                        Access::Project,
                        saved,
                        replay,
                    )?
                };
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Unary {
                        op: UnOp::Deref,
                        value: inner,
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                Ok(self.wrap_if_injected(dest, e.span))
            }
            ExprKind::Member { base, name, .. }
                if !(matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none()) =>
            {
                let inner =
                    self.lower_place_cached(base, saved, replay)?;
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Field {
                        base: inner,
                        name: name.clone(),
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                Ok(self.wrap_if_injected(dest, e.span))
            }
            ExprKind::Index { base, at } => {
                let inner =
                    self.lower_place_cached(base, saved, replay)?;
                let at_reg = self.cache_place_part(
                    at,
                    Access::Read,
                    saved,
                    replay,
                )?;
                if let Some(meta) = &mut self.mir_meta {
                    meta.operands.insert(inner, Access::Project);
                    meta.operands.insert(at_reg, Access::Read);
                }
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Index {
                        base: inner,
                        at: at_reg,
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                Ok(self.wrap_if_injected(dest, e.span))
            }
            _ => self.lowered_as(e, Access::Project),
        }
    }

    fn cached_result_type(&mut self, dest: Reg, e: &Expr) {
        if let Some(meta) = &mut self.mir_meta
            && let Some(ty) = self.meta.types.get(e.id)
        {
            meta.source_types.insert(dest, ty.clone());
        }
    }

    /// Lowers a place through prepared evaluation-cache bindings.
    ///
    /// On the first pass (`replay = false`) index and pointer operands are
    /// evaluated and stored into the bindings preallocated for this rollback
    /// action. On replay those stored values are read instead, so a mutated
    /// index variable cannot retarget the rollback.
    pub(super) fn lower_place_prepared(
        &mut self,
        e: &Expr,
        saved: &mut HashMap<u32, BindingId>,
        replay: bool,
        access: Access,
    ) -> Result<Reg, Untranslated> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let inner = if source_place(value) {
                    self.lower_place_prepared(
                        value,
                        saved,
                        replay,
                        Access::Project,
                    )?
                } else {
                    self.cached_prepared_part(
                        value,
                        Access::Project,
                        saved,
                        replay,
                    )?
                };
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Unary {
                        op: UnOp::Deref,
                        value: inner,
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                let dest = self.wrap_if_injected(dest, e.span);
                if !matches!(access, Access::Project | Access::Replay) {
                    self.place_use(dest, access, e.span);
                }
                Ok(dest)
            }
            ExprKind::Member { base, name, .. }
                if !(matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none()) =>
            {
                let inner = self.lower_place_prepared(
                    base,
                    saved,
                    replay,
                    Access::Project,
                )?;
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Field {
                        base: inner,
                        name: name.clone(),
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                let dest = self.wrap_if_injected(dest, e.span);
                if !matches!(access, Access::Project | Access::Replay) {
                    self.place_use(dest, access, e.span);
                }
                Ok(dest)
            }
            ExprKind::Index { base, at } => {
                let inner = self.lower_place_prepared(
                    base,
                    saved,
                    replay,
                    Access::Project,
                )?;
                let at_reg = self.cached_prepared_part(
                    at,
                    Access::Read,
                    saved,
                    replay,
                )?;
                if let Some(meta) = &mut self.mir_meta {
                    meta.operands.insert(inner, Access::Project);
                    meta.operands.insert(at_reg, Access::Read);
                }
                let dest = self.fresh();
                self.lay(Instr::Set {
                    dest,
                    op: Op::Index {
                        base: inner,
                        at: at_reg,
                    },
                    span: e.span,
                });
                self.cached_result_type(dest, e);
                let dest = self.wrap_if_injected(dest, e.span);
                if !matches!(access, Access::Project | Access::Replay) {
                    self.place_use(dest, access, e.span);
                }
                Ok(dest)
            }
            _ => self.lowered_as(e, access),
        }
    }

    fn cached_prepared_part(
        &mut self,
        e: &Expr,
        access: Access,
        saved: &mut HashMap<u32, BindingId>,
        replay: bool,
    ) -> Result<Reg, Untranslated> {
        let Some(&id) = saved.get(&e.id.0) else {
            return self.lowered_as(e, access);
        };
        if replay {
            return Ok(self.read_minted(id, "index", e.span));
        }
        let value = self.lowered_as(e, access)?;
        self.lay(Instr::Store {
            binding: id,
            name: "index".to_string(),
            value,
            span: e.span,
        });
        Ok(value)
    }

    /// Lowers `list.push(args...)` on a receiver already evaluated through a
    /// prepared place, keeping the operand metadata of a plain method call.
    /// `arm` runs between the arguments and the push and may branch.
    pub(super) fn push_prepared(
        &mut self,
        base: &Expr,
        list: Reg,
        args: &[Expr],
        at: Span,
        arm: impl FnOnce(&mut Self) -> Result<(), Untranslated>,
    ) -> Result<Reg, Untranslated> {
        self.use_with_type(list, Access::Push, base.span, None);
        if let Some(meta) = &mut self.mir_meta {
            meta.operands.insert(list, Access::Project);
        }
        let park = |low: &mut Self, value, span| {
            let id = low.minted();
            low.lay(Instr::Store { binding: id, name: PARKED.to_string(), value, span });
            id
        };
        let parked = park(self, list, base.span);
        let exprs: Vec<&Expr> = args.iter().collect();
        let given: Vec<_> = self
            .operands_with_receiver(&exprs, |_| Access::Give, true, None)?
            .into_iter()
            .zip(args)
            .map(|(value, arg)| (park(self, value, arg.span), arg.span))
            .collect();
        arm(self)?;
        let arg_regs = given
            .into_iter()
            .map(|(id, span)| self.read_minted(id, PARKED, span))
            .collect();
        let list = self.read_minted(parked, PARKED, base.span);
        if !args.is_empty() {
            self.place_use(list, Access::FinishWrite, base.span);
        }
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::MethodCall {
                base: list,
                name: "push".to_string(),
                args: arg_regs,
            },
            span: at,
        });
        Ok(self.wrap_if_injected(dest, at))
    }

    /// Lowers a sequence of expressions in order, each into a register.
    pub(super) fn each(
        &mut self,
        args: &[Expr],
    ) -> Result<Vec<Reg>, Untranslated> {
        let all: Vec<&Expr> = args.iter().collect();
        self.operands_as(&all, |_| Access::Give, false)
    }

    pub(super) fn call_args(&mut self, args: &[Expr], callee: &str) -> Result<Vec<Reg>, Untranslated> {
        let all: Vec<_> = args.iter().collect();
        self.operands_as(&all, |i| {
            if crate::builtin_reads(callee, i) { Access::Read } else { Access::Give }
        }, true)
    }

    fn mutating_method(&self, ty: &str, method: &str) -> bool {
        self.typed.and_then(|ctx| ctx.program).is_some_and(|program| {
            program.types.iter().find(|d| d.name == ty).is_some_and(|d| {
                d.methods.iter().find(|m| m.name == method).is_some_and(|m| m.writes)
            })
        })
    }

    /// Lowers named record or variant fields in order as `(name, register)` pairs.
    pub(super) fn named(
        &mut self,
        fields: &[(String, Span, Expr)],
    ) -> Result<Vec<(String, Reg)>, Untranslated> {
        let values: Vec<&Expr> = fields.iter().map(|f| &f.2).collect();
        let got = self.operands_as(&values, |_| Access::Give, false)?;
        Ok(fields.iter().map(|f| f.0.clone()).zip(got).collect())
    }

    /// Lowers call arguments from left to right.
    ///
    /// Arguments that survive across a subsequent fork are saved in `parked` bindings
    /// because registers cannot cross block boundaries and source slots may mutate.
    pub(super) fn operands(
        &mut self,
        exprs: &[&Expr],
    ) -> Result<Vec<Reg>, Untranslated> {
        self.operands_as(exprs, |_| Access::Read, false)
    }

    pub(super) fn operands_as(
        &mut self, exprs: &[&Expr], mode: impl Fn(usize) -> Access, retain: bool,
    ) -> Result<Vec<Reg>, Untranslated> {
        self.operands_with_receiver(exprs, mode, retain, None)
    }

    pub(super) fn operands_with_receiver(
        &mut self, exprs: &[&Expr], mode: impl Fn(usize) -> Access, retain: bool,
        receiver: Option<(Access, Option<Ty>)>,
    ) -> Result<Vec<Reg>, Untranslated> {
        enum Wait {
            Here(Reg),
            Named(BindingId, Span),
        }
        let mut waits = Vec::new();
        for (i, e) in exprs.iter().enumerate() {
            let later = exprs[i + 1..].iter()
                .any(|x| forks(x, &self.meta));
            let access = mode(i);
            let value = self.lowered_as(e, access)?;
            if i == 0 && let Some((use_as, test)) = &receiver {
                self.use_with_type(value, *use_as, e.span, test.clone());
            }
            if retain && let Some(meta) = &mut self.mir_meta {
                let changes = matches!(
                    &receiver,
                    Some((Access::Write | Access::Update | Access::Push | Access::Pop, _))
                );
                let held = if access == Access::Project && !changes { Access::FinishRead } else { access };
                meta.operands.insert(value, held);
            }
            if later {
                let id = self.minted();
                self.lay(Instr::Store {
                    binding: id,
                    name: PARKED.to_string(),
                    value,
                    span: e.span,
                });
                waits.push(Wait::Named(id, e.span));
            } else {
                waits.push(Wait::Here(value));
            }
        }
        let mut out = Vec::new();
        for w in waits {
            out.push(match w {
                Wait::Here(r) => r,
                Wait::Named(id, at) => {
                    self.read_minted(id, PARKED, at)
                }
            });
        }
        Ok(out)
    }

    /// Unwraps a `~T` value into a binding before branching.
    ///
    /// Because registers cannot cross block boundaries, the binding is written before
    /// the check; name resolution ensures only the present branch reads it.
    pub(super) fn store_inside(
        &mut self,
        held: Reg,
        binding: BindingId,
        name: &str,
        span: Span,
    ) -> Reg {
        let inside = self.fresh();
        self.lay(Instr::Set {
            dest: inside,
            op: Op::Inside(held),
            span,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: inside,
            span,
        });
        inside
    }

    /// Records a chain-step write annotation; `step` is the full step span for type
    /// lookup.
    pub(super) fn stepped(
        &mut self,
        binding: BindingId,
        value: Reg,
        layer: Layer,
        step: Span,
    ) {
        self.stepped.push(Stepped {
            binding,
            value,
            layer,
            step,
            condition_calls: self.in_condition.clone(),
        });
    }

    /// Emits a `Present` check for `held` into a new register.
    pub(super) fn has_value(&mut self, held: Reg, span: Span) -> Reg {
        let has = self.fresh();
        self.lay(Instr::Set {
            dest: has,
            op: Op::Present(held),
            span,
        });
        has
    }

    /// Lowers an expression into a target binding: directly for straight-line code,
    /// or through a fork merge for branching expressions.
    ///
    /// Because registers cannot cross block boundaries, merging paths always write to
    /// a binding. A self-referential fork such as `best = c.or_else { best }` merges
    /// into a temporary first so the second branch still reads the prior value of
    /// `best`. So does any fork assigned to an existing binding: `break`, `return`,
    /// or a fault inside it leaves the assignment undone.
    pub(super) fn lower_into(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        e: &Expr,
    ) -> Result<(), Untranslated> {
        self.lower_into_as(binding, name, span, e, Access::Give)
    }

    pub(super) fn lower_into_as(
        &mut self, binding: BindingId, name: &str, span: Span, e: &Expr, access: Access,
    ) -> Result<(), Untranslated> {
        let giving = matches!(access, Access::Give | Access::ReturnCell | Access::Take | Access::Capture | Access::Letter);
        let test = self.meta.types.get(e.id).filter(|t| giving && can_move(t)).cloned();
        let assigned = matches!(self.store_target, Some((id, StoreRole::Assign)) if id == binding);
        if is_fork(e, &self.meta)
            && (assigned || self.resolution.reads_within(e.span, binding))
        {
            let own = fork_name(e);
            let id = self.minted();
            self.lower_into_as(id, own, e.span, e, access)?;
            let got = self.read_minted(id, own, e.span);
            let got = self.wrap_for_binding(got, binding, span);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: got,
                span,
            });
            return Ok(());
        }
        match &e.kind {
            ExprKind::MethodCall { base, name: method, args, .. }
                if method == "or_stop"
                    && args.len() == 1
                    && self.meta.is_lazy_stop(args[0].id) =>
            {
                self.stop_into((binding, name, span), e, base, args, test)?
            }
            ExprKind::Call { callee, args, .. }
                if self.resolution.checks_entry(callee, e.span) =>
            {
                self.guarded_into((binding, name, span), e,
                callee, args)?
            }
            ExprKind::Match(m) => {
                if let ExprKind::Block(b) = &m.scrutinee.kind {
                    self.match_block_into(
                        Some((binding, name, span)),
                        e,
                        m,
                        b,
                    )?
                } else {
                    self.match_into(Some((binding, name, span)), m)?
                }
            }
            ExprKind::Arena(a) => {
                self.arena_into(Some((binding, name, span)), a)?
            }
            ExprKind::Block(b) => {
                self.block_into(Some((binding, name, span)), b)?
            }
            ExprKind::Try { base, fault, .. } => self.try_into(
                (binding, name, span),
                e.span,
                base,
                fault.as_deref(),
            )?,
            ExprKind::Chain { first, rest } => {
                self.comparisons_into(
                    binding, name, span, first, rest,
                )?
            }
            ExprKind::ChainCall {
                base,
                op,
                op_span,
                block,
            } => self.chain_into(
                (binding, name, span),
                base,
                (*op, *op_span, e.span),
                block,
                test,
            )?,
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_into(
                e.id,
                Some((binding, name, span)),
                base,
                *op,
                head,
                (*op_span, e.span),
                test,
            )?,
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
            } => {
                let target = self.binding_types.get(&binding).cloned()
                    .or_else(|| self.effective_at(span));
                if matches!(target, Some(Ty::Optional(..))) {
                    let id = self.minted();
                    self.set_binding_ty(id, Ty::Bool);
                    self.lower_into(id, fork_name(e), e.span, e)?;
                    let got = self.read_minted(id, fork_name(e), e.span);
                    let got = self.wrap_for_binding(got, binding, span);
                    self.lay(Instr::Store {
                        binding,
                        name: name.to_string(),
                        value: got,
                        span,
                    });
                    return Ok(());
                }
                self.lower_into(binding, name, span, left)?;
                let got = self.fresh();
                self.lay(Instr::Set {
                    dest: got,
                    op: Op::Load {
                        binding,
                        name: name.to_string(),
                    },
                    span: left.span,
                });
                let rest = self.opened();
                let after = self.opened();
                let (then, other) = if *op == BinOp::And {
                    (rest, after)
                } else {
                    (after, rest)
                };
                let branch = self.here();
                if let Some(meta) = &mut self.mir_meta {
                    meta.logical.insert(branch, *op);
                }
                self.seal_with(End::Branch {
                    cond: got,
                    then,
                    other,
                });
                self.switch_to(rest);
                self.lower_into(binding, name, span, right)?;
                self.seal_with(End::Goto(after));
                self.switch_to(after);
            }
            _ => {
                let value = self.lowered_as(e, access)?;
                let value = self.wrap_for_binding(value, binding, span);
                self.lay(Instr::Store {
                    binding,
                    name: name.to_string(),
                    value,
                    span,
                });
            }
        }
        Ok(())
    }

    pub(super) fn lower_query_base(&mut self, base: &Expr, test: Option<Ty>) -> Result<Reg, Untranslated> {
        if test.is_none() {
            return self.lowered(base);
        }
        if !source_place(base) {
            return self.lowered_as(base, Access::Give);
        }
        let held = self.lowered_as(base, Access::Project)?;
        self.use_with_type(held, Access::Take, base.span, test);
        Ok(held)
    }

    /// Lowers a chained comparison like `a < b <= c` with short-circuiting.
    ///
    /// Each link writes its boolean result into the target; `false` jumps to the end
    /// and `true` proceeds to the next link, keeping computed middle operands parked
    /// for reuse.
    pub(super) fn comparisons_into(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        first: &Expr,
        rest: &[(BinOp, Expr)],
    ) -> Result<(), Untranslated> {
        let after = self.opened();
        let mut left = self.lowered(first)?;
        let mut at = first.span;
        for (i, (op, next)) in rest.iter().enumerate() {
            if let Some(meta) = &mut self.mir_meta {
                meta.operands.insert(left, Access::Read);
            }
            let parked = forks(next, &self.meta).then(|| {
                let id = self.minted();
                self.lay(Instr::Store {
                    binding: id,
                    name: PARKED.to_string(),
                    value: left,
                    span: at,
                });
                id
            });
            let right = self.lowered(next)?;
            if let Some(id) = parked {
                left = self.read_minted(id, PARKED, at);
            }
            let more = i + 1 < rest.len();
            let kept = if more && !self.is_place(next) {
                let id = self.minted();
                self.lay(Instr::Store {
                    binding: id,
                    name: PARKED.to_string(),
                    value: right,
                    span: next.span,
                });
                Some(id)
            } else {
                None
            };
            let cond = self.fresh();
            self.lay(Instr::Set {
                dest: cond,
                op: Op::Binary {
                    op: *op,
                    left,
                    right,
                },
                span: next.span,
            });
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: cond,
                span,
            });
            if !more {
                break;
            }
            let rest_block = self.opened();
            self.seal_with(End::Branch {
                cond,
                then: rest_block,
                other: after,
            });
            self.switch_to(rest_block);
            left = match kept {
                Some(id) => self.read_minted(id, PARKED, next.span),
                None => self.lowered(next)?,
            };
            at = next.span;
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    /// Lowers `arena(..) { |a| .. }` inside its own nested memory region.
    ///
    /// The result is written into the target binding from inside the region because
    /// registers cannot cross block boundaries. `return`, `break`, and outer stores
    /// lower normally as edges to outer regions.
    pub(super) fn arena_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        arena: &ArenaExpr,
    ) -> Result<(), Untranslated> {
        let own = self
            .resolution
            .declared_at(arena.binding_span, &arena.binding)
            .ok_or(Untranslated(arena.binding_span))?;

        let got = self.operands(&[&arena.cap, &arena.site])?;
        let made = self.fresh();
        self.lay(Instr::Set {
            dest: made,
            op: Op::Arena {
                cap: got[0],
                site: got[1],
            },
            span: arena.binding_span,
        });
        self.lay_store_as(
            StoreRole::Bind { inherits: false },
            Instr::Store {
                binding: own,
                name: arena.binding.clone(),
                value: made,
                span: arena.binding_span,
            },
        );
        let after = self.opened();

        let outer = self.region;
        self.region = self.opened_region();
        let body = self.opened();
        self.seal_with(End::Goto(body));
        self.switch_to(body);

        match target {
            Some((binding, name, span)) => {
                self.cell_frames.push(Vec::new());
                let res = (|| {
                    let value = self.lower_arena_body(&arena.body)?;
                    let value = self.wrap_for_binding(value, binding, span);
                    self.lay(Instr::Store {
                        binding,
                        name: name.to_string(),
                        value,
                        span,
                    });
                    if !self.is_closed() {
                        let depth = self.cell_frames.len() - 1;
                        self.close_cells(depth);
                    }
                    Ok(())
                })();
                self.cell_frames.pop();
                res?;
            }
            None => self.lower_block(&arena.body)?,
        }
        self.seal_with(End::Goto(after));

        self.region = outer;
        self.switch_to(after);
        Ok(())
    }

    /// Lowers an arena body's statements followed by its trailing result expression.
    pub(super) fn lower_arena_body(
        &mut self,
        body: &TreeBlock,
    ) -> Result<Reg, Untranslated> {
        if !body.tail {
            self.lower_block(body)?;
            let unit = self.fresh();
            self.lay(Instr::Set {
                dest: unit,
                op: Op::Const("unit".to_string()),
                span: body.span,
            });
            return Ok(unit);
        }
        let Some((last, head)) = body.statements.split_last() else {
            return Err(Untranslated(body.span));
        };
        for s in head {
            self.lower_stmt(s)?;
        }
        let Stmt::Expr(e) = last else {
            return Err(Untranslated(body.span));
        };
        self.lowered(e)
    }

    /// Access to `base` when its part `e` is used as `access`. A part given
    /// away out of a computed value, as in `a.or(b)::name`, takes that value
    /// along: nothing else names the rest of it.
    fn part_access(&self, e: &Expr, base: &Expr, access: Access) -> Access {
        let given = matches!(access, Access::Give | Access::ReturnCell | Access::Capture | Access::Letter | Access::Take);
        let owned = |e: &Expr| self.meta.types.get(e.id).is_some_and(can_move);
        if given && owned(e) && owned(base) && !source_place(base) {
            Access::Give
        } else {
            Access::Project
        }
    }
}

/// A copy of a value whose type is a parameter is always the flat copy that
/// `copyable` promises, even if the substituted type has a method `copy`.
fn copy_name(ty: Option<&Ty>) -> &'static str {
    let ty = match ty.map(Ty::behind) {
        Some(Ty::Optional(inner, _)) => Some(inner.as_ref()),
        ty => ty,
    };
    if matches!(ty, Some(Ty::Var(_))) { "copy~" } else { "copy" }
}

/// Whether slot `at` of a string names a place that a later slot changes with
/// a method of a list or map. Such a slot becomes text at its own turn: the
/// value is shown as it is then, and no copy of it is made.
pub fn text_at_its_turn(slots: &[&Expr], at: usize, names: &Resolution, types: &fortis_tree::NodeTable<Ty>) -> bool {
    let Some(place) = place_key(slots[at], names) else { return false };
    let mut found = false;
    for later in &slots[at + 1..] {
        fortis_tree::walk::expression_with(later, &mut |e| {
            let ExprKind::MethodCall { base, name, .. } = &e.kind else { return };
            let changes = matches!(
                (types.get(base.id).map(Ty::behind), name.trim_end_matches('~')),
                (Some(Ty::List(_)), "push" | "pop") | (Some(Ty::Map(..)), "put" | "remove")
            );
            // A slot that names a part of the changed collection is refused.
            found |= changes && place_key(base, names)
                .is_some_and(|p| p.steps.len() >= place.steps.len() && p.overlaps(&place));
        });
    }
    found
}

/// The place `e` names; a dereferenced pointer stands for what it points to.
fn place_key(e: &Expr, names: &Resolution) -> Option<PlaceKey> {
    let (base, step) = match &e.kind {
        ExprKind::Name(_) => return names.use_at(e.span).map(PlaceKey::root),
        ExprKind::Unary { op: UnOp::Deref, value } => return place_key(value, names),
        ExprKind::Member { base, name, .. } => (base, PlaceStep::Field(name.clone())),
        ExprKind::Index { base, at } => (base, match const_index_text(at) {
            Some(text) => PlaceStep::ConstIndex(text),
            None => PlaceStep::DynIndex(at.id.0),
        }),
        _ => return None,
    };
    Some(place_key(base, names)?.with_step(step))
}
