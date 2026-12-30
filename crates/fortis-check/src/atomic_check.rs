use super::*;

/// Active protected first block (`match { b }`) while scanning an atomic body.
#[derive(Clone)]
struct Protected {
    in_compensation: bool,
}

impl<'a> Checker<'a> {
    /// Checks `atomic` protected first-block rules for one cell handler.
    pub(crate) fn check_atomic_protected(
        &mut self,
        body_key: &str,
        body: &[Stmt],
    ) {
        let mut stack: Vec<Protected> = Vec::new();
        self.protected_stmts(body, &mut stack, false, body_key);
    }

    fn protected_stmts(
        &mut self,
        statements: &[Stmt],
        stack: &mut Vec<Protected>,
        top_of_frame: bool,
        body_key: &str,
    ) {
        for (i, s) in statements.iter().enumerate() {
            let pair_undo = if top_of_frame
                && let Some(Stmt::Undo(b)) = statements.get(i + 1)
            {
                Some(b)
            } else {
                None
            };
            match s {
                Stmt::Let(l) => self.protected_expr(
                    &l.value,
                    stack,
                    None,
                    body_key,
                ),
                Stmt::Expr(e) => {
                    self.protected_expr(
                        e,
                        stack,
                        pair_undo,
                        body_key,
                    );
                }
                Stmt::Discard(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => {
                    self.protected_expr(e, stack, None, body_key)
                }
                Stmt::Post(e) | Stmt::Drain(e) => {
                    if let ExprKind::MethodCall {
                        base, args, ..
                    } = &e.kind
                    {
                        self.protected_expr(
                            base, stack, None, body_key,
                        );
                        for a in args {
                            self.protected_expr(
                                a, stack, None, body_key,
                            );
                        }
                    } else {
                        self.protected_expr(
                            e, stack, None, body_key,
                        );
                    }
                }
                Stmt::Emit(e) => {
                    if !stack.is_empty() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E6007,
                                "not allowed in a deal: `emit` inside a \
                                 matched block",
                                e.span,
                            )
                            .with_note(
                                "the message would survive a local \
                                 rollback that the snapshot cannot see",
                            )
                            .with_help(
                                "send it after the `match`",
                            ),
                        );
                    }
                    if let ExprKind::MethodCall {
                        base, args, ..
                    } = &e.kind
                    {
                        self.protected_expr(
                            base, stack, None, body_key,
                        );
                        for a in args {
                            self.protected_expr(
                                a, stack, None, body_key,
                            );
                        }
                    } else {
                        self.protected_expr(
                            e, stack, None, body_key,
                        );
                    }
                }
                Stmt::Assign(a) => {
                    if let Some(key) = self.place_key_assign(a)
                        && self.is_state_key(&key)
                    {
                        let label = self.place_label(&key);
                        let provable = !key.steps.iter().any(|s| {
                            matches!(s, PlaceStep::DynIndex(_))
                        });
                        let target = if provable {
                            Some(&key)
                        } else {
                            None
                        };
                        self.protected_write_with(
                            target,
                            &label,
                            a.name_span,
                            stack,
                            if provable { top_of_frame } else { false },
                            pair_undo,
                            None,
                        );
                    }
                    for step in &a.path {
                        if let Step::Index(e) = step {
                            self.protected_expr(
                                e, stack, None, body_key,
                            );
                        }
                    }
                    if let Some(ptr) = &a.deref {
                        self.protected_expr(
                            ptr, stack, None, body_key,
                        );
                    }
                    self.protected_expr(
                        &a.value,
                        stack,
                        None,
                        body_key,
                    );
                }
                Stmt::If(it) => {
                    self.protected_expr(
                        &it.cond,
                        stack,
                        None,
                        body_key,
                    );
                    self.protected_stmts(
                        &it.then_block.statements,
                        stack,
                        false,
                        body_key,
                    );
                    if let Some(b) = &it.else_block {
                        self.protected_stmts(
                            &b.statements,
                            stack,
                            false,
                            body_key,
                        );
                    }
                }
                Stmt::While(w) => {
                    self.protected_expr(
                        &w.cond,
                        stack,
                        None,
                        body_key,
                    );
                    self.protected_stmts(
                        &w.body.statements,
                        stack,
                        false,
                        body_key,
                    );
                }
                Stmt::For(f) => {
                    self.protected_expr(
                        &f.source,
                        stack,
                        None,
                        body_key,
                    );
                    self.protected_stmts(
                        &f.body.statements,
                        stack,
                        false,
                        body_key,
                    );
                }
                Stmt::Return(r) => {
                    if let Some(e) = &r.value {
                        self.protected_expr(
                            e, stack, None, body_key,
                        );
                    }
                }
                Stmt::Undo(b) => {
                    let owned = !stack.is_empty()
                        && top_of_frame;
                    if owned {
                        let last = stack.len() - 1;
                        stack[last].in_compensation = true;
                        self.protected_stmts(
                            &b.statements,
                            stack,
                            false,
                            body_key,
                        );
                        stack[last].in_compensation = false;
                    } else {
                        self.protected_stmts(
                            &b.statements,
                            stack,
                            false,
                            body_key,
                        );
                    }
                }
                Stmt::Fn(_)
                | Stmt::Break(_)
                | Stmt::Continue(_) => {}
            }
        }
    }

    fn protected_expr(
        &mut self,
        e: &Expr,
        stack: &mut Vec<Protected>,
        pair_undo: Option<&Block>,
        body_key: &str,
    ) {
        match &e.kind {
            ExprKind::Match(m) => {
                if let ExprKind::Block(b) = &m.scrutinee.kind {
                    stack.push(Protected {
                        in_compensation: false,
                    });
                    self.protected_stmts(
                        &b.statements,
                        stack,
                        true,
                        body_key,
                    );
                    stack.pop();
                    for arm in &m.arms {
                        self.protected_expr(
                            &arm.value,
                            stack,
                            None,
                            body_key,
                        );
                    }
                } else {
                    self.protected_expr(
                        &m.scrutinee,
                        stack,
                        None,
                        body_key,
                    );
                    for arm in &m.arms {
                        self.protected_expr(
                            &arm.value,
                            stack,
                            None,
                            body_key,
                        );
                    }
                }
                return;
            }
            ExprKind::MethodCall {
                base,
                name,
                args,
                ..
            } => {
                let raw = name.strip_suffix('~').unwrap_or(name);
                let mutating = self.mutating_method_expr(base, raw);
                let place = self.state_expr_place(base);
                let direct_state_write = place.is_some()
                    && mutating
                    && !matches!(name.as_str(), "push~" | "put~");
                if let Some(key) = &place
                    && direct_state_write
                {
                    let label = self.place_label(key);
                    let provable = !key.steps.iter().any(|s| {
                        matches!(s, PlaceStep::DynIndex(_))
                    });
                    let top_ok = pair_undo.is_some();
                    let map_key =
                        self.map_method_key(base, raw, args);
                    self.protected_write_with(
                        if provable { Some(key) } else { None },
                        &label,
                        e.span,
                        stack,
                        top_ok && provable,
                        pair_undo,
                        map_key,
                    );
                }
                if !matches!(name.as_str(), "push~" | "put~")
                    && !direct_state_write
                {
                    self.record_protected_call(
                        e.span, stack, body_key,
                    );
                }
                self.protected_expr(base, stack, None, body_key);
                for arg in args {
                    self.protected_expr(
                        arg, stack, None, body_key,
                    );
                }
                return;
            }
            ExprKind::Call { callee, args, .. } => {
                if callee != "print" {
                    self.record_protected_call(
                        e.span, stack, body_key,
                    );
                }
                for arg in args {
                    self.protected_expr(
                        arg, stack, None, body_key,
                    );
                }
                return;
            }
            ExprKind::Create { args, .. } => {
                for arg in args {
                    self.protected_expr(
                        arg, stack, None, body_key,
                    );
                }
                return;
            }
            ExprKind::Ask(inner) => {
                if let ExprKind::MethodCall { base, args, .. } =
                    &inner.kind
                {
                    self.protected_expr(
                        base, stack, None, body_key,
                    );
                    for arg in args {
                        self.protected_expr(
                            arg, stack, None, body_key,
                        );
                    }
                } else {
                    self.protected_expr(
                        inner, stack, None, body_key,
                    );
                }
                return;
            }
            ExprKind::CallValue { callee, args } => {
                self.record_protected_call(e.span, stack, body_key);
                self.protected_expr(callee, stack, None, body_key);
                for arg in args {
                    self.protected_expr(
                        arg, stack, None, body_key,
                    );
                }
                return;
            }
            _ => {}
        }
        self.protected_expr_children(e, stack, body_key);
    }

    fn protected_expr_children(
        &mut self,
        e: &Expr,
        stack: &mut Vec<Protected>,
        body_key: &str,
    ) {
        match &e.kind {
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(x) = part {
                        self.protected_expr(
                            x, stack, None, body_key,
                        );
                    }
                }
            }
            ExprKind::Unary { value, .. }
            | ExprKind::Ask(value)
            | ExprKind::Fault(value) => {
                self.protected_expr(
                    value, stack, None, body_key,
                )
            }
            ExprKind::Member { base, .. } => {
                self.protected_expr(
                    base, stack, None, body_key,
                )
            }
            ExprKind::Binary { left, right, .. } => {
                self.protected_expr(
                    left, stack, None, body_key,
                );
                self.protected_expr(
                    right, stack, None, body_key,
                );
            }
            ExprKind::Within { at, list } => {
                self.protected_expr(at, stack, None, body_key);
                self.protected_expr(
                    list, stack, None, body_key,
                );
            }
            ExprKind::Index { base, at } => {
                self.protected_expr(
                    base, stack, None, body_key,
                );
                self.protected_expr(at, stack, None, body_key);
            }
            ExprKind::Chain { first, rest } => {
                self.protected_expr(
                    first, stack, None, body_key,
                );
                for (_, x) in rest {
                    self.protected_expr(
                        x, stack, None, body_key,
                    );
                }
            }
            ExprKind::ListLit(args) => {
                for x in args {
                    self.protected_expr(
                        x, stack, None, body_key,
                    );
                }
            }
            ExprKind::Range { start, end } => {
                self.protected_expr(
                    start, stack, None, body_key,
                );
                if let Some(end) = end {
                    self.protected_expr(
                        end, stack, None, body_key,
                    );
                }
            }
            ExprKind::Try { base, fault, .. } => {
                self.protected_expr(
                    base, stack, None, body_key,
                );
                if let Some(fault) = fault {
                    self.protected_expr(
                        fault, stack, None, body_key,
                    );
                }
            }
            ExprKind::VariantLit { base, fields, .. } => {
                self.protected_expr(
                    base, stack, None, body_key,
                );
                for (_, _, x) in fields {
                    self.protected_expr(
                        x, stack, None, body_key,
                    );
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, _, x) in fields {
                    self.protected_expr(
                        x, stack, None, body_key,
                    );
                }
            }
            ExprKind::Arena(a) => {
                self.protected_expr(
                    &a.cap, stack, None, body_key,
                );
                self.protected_expr(
                    &a.site, stack, None, body_key,
                );
                self.protected_stmts(
                    &a.body.statements,
                    stack,
                    false,
                    body_key,
                );
            }
            ExprKind::Block(b) => self.protected_stmts(
                &b.statements,
                stack,
                false,
                body_key,
            ),
            ExprKind::ChainCall { base, block, .. } => {
                self.protected_expr(
                    base, stack, None, body_key,
                );
                self.protected_stmts(
                    &block.body.statements,
                    stack,
                    false,
                    body_key,
                );
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.protected_expr(
                    base, stack, None, body_key,
                );
                match &**head {
                    SearchHead::Arg(x) => self.protected_expr(
                        x, stack, None, body_key,
                    ),
                    SearchHead::Pattern { .. } => {}
                    SearchHead::Bind { cond, .. } => {
                        self.protected_expr(
                            cond, stack, None, body_key,
                        )
                    }
                }
            }
            ExprKind::Fn(_)
            | ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Name(_)
            | ExprKind::Empty
            | ExprKind::Match(_)
            | ExprKind::MethodCall { .. }
            | ExprKind::Call { .. }
            | ExprKind::CallValue { .. }
            | ExprKind::Create { .. } => {}
        }
    }

    fn record_protected_call(
        &mut self,
        span: Span,
        stack: &[Protected],
        body_key: &str,
    ) {
        if stack.iter().any(|f| !f.in_compensation) {
            self.notes
                .atomic_calls
                .entry(body_key.to_string())
                .or_default()
                .push(span);
        }
    }

    fn protected_write_with(
        &mut self,
        place: Option<&PlaceKey>,
        label: &str,
        span: Span,
        stack: &[Protected],
        can_pair: bool,
        pair_undo: Option<&Block>,
        key: Option<&Expr>,
    ) {
        if stack.is_empty() {
            return;
        }
        let paired = can_pair
            && place.is_some_and(|place| {
                pair_undo.is_some_and(|b| {
                    self.undo_writes_place(b, place, key)
                })
            });
        let allowed = stack.iter().enumerate().all(|(idx, f)| {
            f.in_compensation
                || (can_pair
                    && idx + 1 == stack.len()
                    && paired)
        });
        if allowed {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E6007,
                format!(
                    "not allowed in a deal: unpaired write to \
                     `{label}` inside a matched block"
                ),
                span,
            )
            .with_note(
                "the atomic snapshot sees only the whole handler \
                 result, not a caught local rollback",
            )
            .with_help(
                "follow the write with a `~{ ... }` that restores \
                 the same place, or use `push~`/`put~`",
            ),
        );
    }

    /// Map key expression of a `put`/`remove` call, when the receiver is a map.
    fn map_method_key<'b>(
        &self,
        base: &Expr,
        raw: &str,
        args: &'b [Expr],
    ) -> Option<&'b Expr> {
        if !matches!(raw, "put" | "remove") || args.is_empty() {
            return None;
        }
        let ty = self.typed.get(base.id)?.behind();
        matches!(ty, Ty::Map(..)).then_some(&args[0])
    }

    /// Whether two map keys are provably the same place: equal constant
    /// or the same immutable binding.
    fn same_map_key(&self, a: &Expr, b: &Expr) -> bool {
        if let (Some(x), Some(y)) =
            (fortis_tree::const_index_text(a), fortis_tree::const_index_text(b))
        {
            return x == y;
        }
        if let (
            ExprKind::Name(_),
            ExprKind::Name(_),
        ) = (&a.kind, &b.kind)
            && let (Some(ia), Some(ib)) = (
                self.resolution.use_at(a.span),
                self.resolution.use_at(b.span),
            )
            && ia == ib
            && let Some(info) = self.resolution.binding(ia)
        {
            return !info.is_mut;
        }
        false
    }

    fn undo_writes_place(
        &self,
        b: &Block,
        place: &PlaceKey,
        key: Option<&Expr>,
    ) -> bool {
        fn stmts(
            checker: &Checker<'_>,
            statements: &[Stmt],
            place: &PlaceKey,
            key: Option<&Expr>,
        ) -> bool {
            statements.iter().any(|s| match s {
                Stmt::Let(l) => {
                    expr(checker, &l.value, place, key)
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Post(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => {
                    expr(checker, e, place, key)
                }
                Stmt::Assign(a) => {
                    if checker.place_key_assign(a)
                        .is_some_and(|key| &key == place)
                    {
                        return true;
                    }
                    a.path.iter().any(|step| match step {
                        Step::Index(x) => {
                            expr(checker, x, place, key)
                        }
                        _ => false,
                    }) || expr(checker, &a.value, place, key)
                }
                // A write inside a conditional, loop, or match is not a
                // guaranteed restoring write for an `atomic` compensation.
                Stmt::If(_) | Stmt::While(_) | Stmt::For(_) => false,
                Stmt::Return(r) => r
                    .value
                    .as_ref()
                    .is_some_and(|e| expr(checker, e, place, key)),
                Stmt::Undo(_) | Stmt::Fn(_) => false,
                Stmt::Break(_) | Stmt::Continue(_) => false,
            })
        }

        fn expr(
            checker: &Checker<'_>,
            e: &Expr,
            place: &PlaceKey,
            key: Option<&Expr>,
        ) -> bool {
            match &e.kind {
                ExprKind::MethodCall {
                    base,
                    name,
                    args,
                    ..
                } => {
                    let raw =
                        name.strip_suffix('~').unwrap_or(name);
                    if checker.mutating_method_expr(base, raw)
                        && checker
                            .state_expr_place(base)
                            .is_some_and(|p| &p == place)
                    {
                        let inner_key =
                            checker.map_method_key(base, raw, args);
                        let keys_match = match (key, inner_key) {
                            (Some(a), Some(b)) => {
                                checker.same_map_key(a, b)
                            }
                            (None, None) => true,
                            _ => false,
                        };
                        if keys_match {
                            return true;
                        }
                    }
                    expr(checker, base, place, key)
                        || args
                            .iter()
                            .any(|a| expr(checker, a, place, key))
                }
                ExprKind::Call { args, .. }
                | ExprKind::Create { args, .. }
                | ExprKind::ListLit(args) => {
                    args.iter().any(|a| expr(checker, a, place, key))
                }
                ExprKind::CallValue { callee, args } => {
                    expr(checker, callee, place, key)
                        || args
                            .iter()
                            .any(|a| expr(checker, a, place, key))
                }
                ExprKind::Unary { value, .. }
                | ExprKind::Ask(value)
                | ExprKind::Fault(value)
                | ExprKind::Member { base: value, .. } => {
                    expr(checker, value, place, key)
                }
                ExprKind::Binary { left, right, .. } => {
                    expr(checker, left, place, key)
                        || expr(checker, right, place, key)
                }
                ExprKind::Within { at, list } => {
                    expr(checker, at, place, key)
                        || expr(checker, list, place, key)
                }
                ExprKind::Index { base, at } => {
                    expr(checker, base, place, key)
                        || expr(checker, at, place, key)
                }
                ExprKind::Chain { first, rest } => {
                    expr(checker, first, place, key)
                        || rest.iter().any(|(_, x)| {
                            expr(checker, x, place, key)
                        })
                }
                ExprKind::Range { start, end } => {
                    expr(checker, start, place, key)
                        || end.as_deref().is_some_and(|x| {
                            expr(checker, x, place, key)
                        })
                }
                ExprKind::Try { base, fault, .. } => {
                    expr(checker, base, place, key)
                        || fault.as_deref().is_some_and(|f| {
                            expr(checker, f, place, key)
                        })
                }
                ExprKind::VariantLit { base, fields, .. } => {
                    expr(checker, base, place, key)
                        || fields.iter().any(|(_, _, x)| {
                            expr(checker, x, place, key)
                        })
                }
                ExprKind::StructLit { fields, .. } => {
                    fields.iter().any(|(_, _, x)| {
                        expr(checker, x, place, key)
                    })
                }
                ExprKind::Arena(a) => {
                    expr(checker, &a.cap, place, key)
                        || expr(checker, &a.site, place, key)
                        || stmts(
                            checker,
                            &a.body.statements,
                            place,
                            key,
                        )
                }
                ExprKind::Block(b) => {
                    stmts(checker, &b.statements, place, key)
                }
                ExprKind::ChainCall { base, block, .. } => {
                    expr(checker, base, place, key)
                        || stmts(
                            checker,
                            &block.body.statements,
                            place,
                            key,
                        )
                }
                ExprKind::SearchCall { base, head, .. } => {
                    expr(checker, base, place, key)
                        || match &**head {
                            SearchHead::Arg(x) => {
                                expr(checker, x, place, key)
                            }
                            SearchHead::Pattern { .. } => false,
                            SearchHead::Bind { cond, .. } => {
                                expr(checker, cond, place, key)
                            }
                        }
                }
                ExprKind::Match(_) => false,
                ExprKind::Str(parts) => parts.iter().any(|p| {
                    matches!(p, StrPart::Expr(x) if expr(checker, x, place, key))
                }),
                ExprKind::Fn(_)
                | ExprKind::Int(_)
                | ExprKind::Dec(_)
                | ExprKind::Float(_)
                | ExprKind::Bool(_)
                | ExprKind::Char(_)
                | ExprKind::Name(_)
                | ExprKind::Empty => false,
            }
        }

        stmts(self, &b.statements, place, key)
    }

    fn state_expr_place(&self, e: &Expr) -> Option<PlaceKey> {
        let key = self.place_key_expr(e)?;
        self.is_state_key(&key).then_some(key)
    }

    fn mutating_method_expr(&self, base: &Expr, name: &str) -> bool {
        if matches!(name, "push~" | "put~") {
            return false;
        }
        let Some(ty) = self.typed.get(base.id).cloned() else {
            return false;
        };
        match ty.behind() {
            Ty::List(_) => matches!(name, "push" | "pop"),
            Ty::Map(_, _, _) => matches!(name, "put" | "remove"),
            Ty::Span(_) | Ty::MutSpan(_) => name == "set",
            Ty::Data(n, _) => self
                .types
                .get(n.as_str())
                .and_then(|i| i.methods.get(name))
                .is_some_and(|m| m.writes),
            _ => false,
        }
    }
}
