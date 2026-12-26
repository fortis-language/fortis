use super::*;

impl<'a> Lower<'a> {
    /// Lowers an expression into a register.
    ///
    /// Internal forks (short-circuit operators, chained comparisons, `match`, chain
    /// steps) merge through a synthetic binding read back after the fork.
    pub(super) fn lowered(&mut self, e: &Expr) -> Result<Reg, Untranslated> {
        if is_fork(e, self.resolution) {
            let name = fork_name(e);
            let id = self.minted();
            self.lower_into(id, name, e.span, e)?;
            return Ok(self.read_minted(id, name, e.span));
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
            ExprKind::Unary { op, value } => Op::Unary {
                op: *op,
                value: self.lowered(value)?,
            },
            ExprKind::Binary { op, left, right }
                if !matches!(op, BinOp::And | BinOp::Or) =>
            {
                let got = self.operands(&[left, right])?;
                Op::Binary {
                    op: *op,
                    left: got[0],
                    right: got[1],
                }
            }
            ExprKind::Within { at, list } => {
                let got = self.operands(&[at, list])?;
                Op::Within {
                    at: got[0],
                    list: got[1],
                }
            }
            ExprKind::CallValue { callee, args } => self.call_value(callee, args)?,
            ExprKind::Fn(f) => {
                let mut captured = Vec::new();
                for c in &f.captures {
                    let name = Expr {
                        kind: ExprKind::Name(c.name.clone()),
                        span: c.name_span,
                    };
                    let value = self.lowered(&name)?;
                    if c.copy {
                        let dest = self.fresh();
                        self.lay(Instr::Set {
                            dest,
                            op: Op::MethodCall {
                                base: value,
                                name: "copy".to_string(),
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
                    Op::Call { callee: name, args: self.each(args)? }
                } else if let Some(head) =
                    self.resolution.local_call(callee, e.span)
                {
                    self.call_value(&head, args)?
                } else {
                    Op::Call { callee: callee.clone(), args: self.each(args)? }
                }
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
                base, name, args, ..
            } => {
                let mut all: Vec<&Expr> = vec![base];
                all.extend(args.iter());
                let mut got = self.operands(&all)?;
                let base = got.remove(0);
                Op::MethodCall {
                    base,
                    name: name.clone(),
                    args: got,
                }
            }
            ExprKind::Index { base, at } => {
                let got = self.operands(&[base, at])?;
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
                base: self.lowered(base)?,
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
                    .all(|p| matches!(p, StrPart::Text(_))) =>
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
                let mut values = self.operands(&inner)?.into_iter();
                let mut pieces = Vec::with_capacity(parts.len());
                for p in parts {
                    match p {
                        StrPart::Text(t) => {
                            pieces.push(Piece::Text(t.clone()));
                        }
                        StrPart::Expr(_) => {
                            let r = values
                                .next()
                                .expect("значение подстановки есть");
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
        let dest = self.wrap_if_injected(dest, e.span);
        Ok(dest)
    }

    /// Lowers a sequence of expressions in order, each into a register.
    pub(super) fn each(
        &mut self,
        args: &[Expr],
    ) -> Result<Vec<Reg>, Untranslated> {
        let all: Vec<&Expr> = args.iter().collect();
        self.operands(&all)
    }

    /// Lowers named record or variant fields in order as `(name, register)` pairs.
    pub(super) fn named(
        &mut self,
        fields: &[(String, Span, Expr)],
    ) -> Result<Vec<(String, Reg)>, Untranslated> {
        let values: Vec<&Expr> = fields.iter().map(|f| &f.2).collect();
        let got = self.operands(&values)?;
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
        enum Wait {
            Here(Reg),
            Named(BindingId, Span),
        }
        let mut waits = Vec::new();
        for (i, e) in exprs.iter().enumerate() {
            let later = exprs[i + 1..].iter()
                .any(|x| forks(x, self.resolution));
            let value = self.lowered(e)?;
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
    /// `best`.
    pub(super) fn lower_into(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        e: &Expr,
    ) -> Result<(), Untranslated> {
        let reads = self.resolution.reads_within(e.span, binding);
        if is_fork(e, self.resolution) && reads {
            let own = fork_name(e);
            let id = self.minted();
            self.lower_into(id, own, e.span, e)?;
            let got = self.read_minted(id, own, e.span);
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
                    && self.resolution.is_lazy_stop(args[0].span) =>
            {
                self.stop_into((binding, name, span), e, base, args)?
            }
            ExprKind::Call { callee, args, .. }
                if self.resolution.checks_entry(callee, e.span) =>
            {
                self.guarded_into((binding, name, span), e.span,
                callee, args)?
            }
            ExprKind::Match(m) => {
                self.match_into(Some((binding, name, span)), m)?
            }
            ExprKind::Arena(a) => {
                self.arena_into(Some((binding, name, span)), a)?
            }
            ExprKind::Block(b) => {
                self.block_into(Some((binding, name, span)), b)?
            }
            ExprKind::Maybe {
                base,
                name: field,
                ..
            } => self.maybe_into(
                (binding, name, span),
                e.span,
                base,
                field,
            )?,
            ExprKind::Chain { first, rest } => {
                self.comparisons_into(
                    binding, name, span, first, rest,
                )?
            }
            ExprKind::OrReturn { base } => {
                let held = self.lowered(base)?;
                let temp_id = self.minted();
                self.lay(Instr::Store {
                    binding: temp_id,
                    name: "held".to_string(),
                    value: held,
                    span: base.span,
                });
                let has = self.has_value(held, base.span);
                self.left_unless(has, Some((temp_id, base.span)))?;
                let held_in_cont = self.read_minted(
                    temp_id,
                    "held",
                    base.span,
                );
                if let Some(typed) = self.typed {
                    let key = (e.span.file, e.span.start, e.span.end);
                    if let Some(ty) = typed
                        .checked
                        .injections
                        .get(&key)
                        .or_else(|| typed.checked.types.get(&key))
                        .map(|t| fortis_check::substituted(t, typed.bound))
                        && !self.binding_types.contains_key(&binding)
                    {
                        self.set_binding_ty(binding, ty);
                    }
                }
                let inside = self.fresh();
                self.lay(Instr::Set {
                    dest: inside,
                    op: Op::Inside(held_in_cont),
                    span,
                });
                let got = self.wrap_for_binding(inside, binding, span);
                self.lay(Instr::Store {
                    binding,
                    name: name.to_string(),
                    value: got,
                    span,
                });
                self.stepped(binding, got, Layer::Produced, e.span);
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
            )?,
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_into(
                Some((binding, name, span)),
                base,
                *op,
                head,
                (*op_span, e.span),
            )?,
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
            } => {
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
                let value = self.lowered(e)?;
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
        for (i, (op, next)) in rest.iter().enumerate() {
            let right = self.lowered(next)?;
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
        self.lay(Instr::Store {
            binding: own,
            name: arena.binding.clone(),
            value: made,
            span: arena.binding_span,
        });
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
}
