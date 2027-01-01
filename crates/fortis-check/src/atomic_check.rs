use super::*;

/// Active protected first block (`match { b }`) while scanning an atomic body.
#[derive(Clone)]
struct Protected {
    in_compensation: bool,
}

/// Whether the place is the same each time it is written: no computed index.
fn provable(key: &PlaceKey) -> bool {
    !key.steps.iter().any(|s| matches!(s, PlaceStep::DynIndex(_)))
}

/// `pop` and `remove`: an absent answer means that nothing has changed.
fn takes_or_leaves(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::MethodCall { name, .. }
        if matches!(name.as_str(), "pop" | "remove"))
}

/// Whether evaluating the expression can neither fail nor write.
fn literal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Str(parts) => {
            !parts.iter().any(|part| matches!(part, StrPart::Expr(_)))
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_) => true,
        _ => false,
    }
}

/// Reports changes of `state` that a fault of an `atomic` handler, or one caught
/// by a transactional `match` in it, would leave behind.
pub(crate) fn check_state_writes(
    notes: &Notes,
    writes: &write_analysis::WriteAnalysis,
    sink: &mut Sink,
) {
    let changes = |callee: Option<&str>| match callee {
        Some("<value>") => "a function value may change `state`".to_string(),
        Some(callee) => {
            let name = callee.split('@').next().unwrap_or(callee);
            format!("`{name}` may change `state`")
        }
        None => "`state` changes".to_string(),
    };
    let mut found: Vec<(Span, String, bool)> = Vec::new();
    for (key, undone) in &notes.atomic_undone {
        let calls = notes.atomic_calls.get(key).map_or(&[][..], Vec::as_slice);
        let calls = writes.cell_state_call_writes(key, calls);
        found.extend(calls.iter().map(|(at, callee)| (*at, changes(Some(callee)), true)));
        let unseen = writes.unseen_state_writes(key, undone);
        found.extend(unseen.into_iter().map(|at| (at, changes(None), true)));
        for (at, callee) in writes.lasting_state_writes(key, undone) {
            if !found.iter().any(|(seen, ..)| *seen == at) {
                found.push((at, changes(callee), false));
            }
        }
    }
    found.sort_by_key(|(at, ..)| (at.file, at.start));
    for (at, what, matched) in found {
        let (place, note, help) = if matched {
            (
                "inside a matched block",
                "a fault caught by this `match` undoes only what its first \
                 block says how to undo",
                "use `push~`/`put~`, a paired write and `~{ ... }`, or call \
                 it after the `match`",
            )
        } else {
            (
                "here, and a later fault does not undo it",
                "a fault of an `atomic` handler undoes only what the handler \
                 says how to undo",
                "use `push~`/`put~`, follow the write with a `~{ ... }` that \
                 restores the same place, or change `state` after the last \
                 check that may fail",
            )
        };
        sink.push(
            Diagnostic::error(
                codes::E6007,
                format!("not allowed in a transaction: {what} {place}"),
                at,
            )
            .with_note(note)
            .with_help(help),
        );
    }
}

impl<'a> Checker<'a> {
    /// Checks `atomic` protected first-block rules for one cell handler.
    pub(crate) fn check_atomic_protected(
        &mut self,
        body_key: &str,
        body: &[Stmt],
    ) {
        self.notes.atomic_undone.insert(body_key.to_string(), Undone::default());
        let mut stack: Vec<Protected> = Vec::new();
        self.protected_stmts(body, &mut stack, true, body_key);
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
                    pair_undo,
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
                Stmt::Discard(e) => {
                    if self.notes.resets.get(e.id).is_some()
                        && let Some(key) = self.state_expr_place(e)
                        && let Some((_, _, at, _)) = fortis_tree::as_place_or_deref(e)
                    {
                        let label = self.place_label(&key);
                        let provable = provable(&key);
                        self.protected_write_with(
                            provable.then_some(&key),
                            &label,
                            at,
                            stack,
                            top_of_frame && provable,
                            pair_undo,
                            None,
                            body_key,
                        );
                    }
                    self.protected_expr(e, stack, pair_undo, body_key)
                }
                Stmt::Assert(e)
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
                                "not allowed in a transaction: `emit` inside \
                                 a matched block",
                                e.span,
                            )
                            .with_note(
                                "the message would survive a fault caught by \
                                 this `match`",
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
                        let provable = provable(&key);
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
                            body_key,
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
                    if stack.is_empty() && top_of_frame {
                        self.undone(body_key).blocks.push(b.clone());
                    }
                    let owned = !stack.is_empty()
                        && top_of_frame;
                    if owned {
                        self.undone(body_key).undos.push(b.span);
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
                    self.undone(body_key).matched.push(b.span);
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
            ExprKind::SearchCall { base, op, op_span, .. }
                if matches!(op, SearchOp::Sort | SearchOp::SortDescending) =>
            {
                if let Some(key) = self.state_expr_place(base) {
                    let label = self.place_label(&key);
                    let provable = provable(&key);
                    self.protected_write_with(
                        provable.then_some(&key),
                        &label,
                        *op_span,
                        stack,
                        pair_undo.is_some() && provable,
                        pair_undo,
                        None,
                        body_key,
                    );
                }
            }
            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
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
                    let provable = provable(key);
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
                        body_key,
                    );
                }
                if matches!(name.as_str(), "push~" | "put~") {
                    let own = stack.is_empty();
                    let undone = self.undone(body_key);
                    // `put~` is lowered at its name, `push~` as a whole.
                    for at in [e.span, *name_span] {
                        undone.judged.push(at);
                        if own {
                            undone.writes.push(at);
                        }
                    }
                }
                if !matches!(name.as_str(), "push~" | "put~")
                    && !direct_state_write
                {
                    self.record_protected_call(
                        e.span, stack, body_key,
                    );
                }
                // `.or("...")` and `.or_stop("...")` leave no way to fail
                // between a write in the receiver and the undo after it.
                let settled = matches!(raw, "or" | "or_stop")
                    && args.iter().all(|a| literal(a));
                self.protected_expr(
                    base,
                    stack,
                    pair_undo.filter(|_| settled),
                    body_key,
                );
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
            // `?` leaves only when `pop` or `remove` has changed nothing.
            ExprKind::Try { base, fault, .. } if takes_or_leaves(base) => {
                self.protected_expr(base, stack, pair_undo, body_key);
                if let Some(x) = fault {
                    self.protected_expr(x, stack, None, body_key);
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
                if let Some(start) = start {
                    self.protected_expr(
                        start, stack, None, body_key,
                    );
                }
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
        body_key: &str,
    ) {
        self.undone(body_key).judged.push(span);
        if stack.is_empty() {
            let undone = place.is_some_and(|place| {
                // An earlier block runs once for any number of writes after it,
                // so it has to set the place, not to take one step back.
                let armed = &self.notes.atomic_undone[body_key].blocks;
                pair_undo.is_some_and(|b| {
                    self.undo_writes_place(b, place, key, false)
                }) || armed
                    .iter()
                    .any(|b| self.undo_writes_place(b, place, key, true))
            });
            if undone {
                self.undone(body_key).writes.push(span);
            }
            return;
        }
        let paired = can_pair
            && place.is_some_and(|place| {
                pair_undo.is_some_and(|b| {
                    self.undo_writes_place(b, place, key, false)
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
        // Reported here, so the handler does not report it again.
        self.undone(body_key).writes.push(span);
        self.sink.push(
            Diagnostic::error(
                codes::E6007,
                format!(
                    "not allowed in a transaction: unpaired write to \
                     `{label}` inside a matched block"
                ),
                span,
            )
            .with_note(
                "a fault caught by this `match` undoes only what its \
                 first block says how to undo",
            )
            .with_help(
                "follow the write with a `~{ ... }` that restores \
                 the same place, or use `push~`/`put~`",
            ),
        );
    }

    fn undone(&mut self, body_key: &str) -> &mut Undone {
        self.notes.atomic_undone.entry(body_key.to_string()).or_default()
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
        sets: bool,
    ) -> bool {
        fn stmts(
            checker: &Checker<'_>,
            statements: &[Stmt],
            place: &PlaceKey,
            key: Option<&Expr>,
            sets: bool,
        ) -> bool {
            statements.iter().any(|s| match s {
                Stmt::Let(l) => {
                    expr(checker, &l.value, place, key, sets)
                }
                Stmt::Discard(e)
                    if checker.notes.resets.get(e.id).is_some() =>
                {
                    checker.place_key_expr(e).is_some_and(|key| &key == place)
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Post(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => {
                    expr(checker, e, place, key, sets)
                }
                Stmt::Assign(a) => {
                    if checker.place_key_assign(a)
                        .is_some_and(|key| &key == place)
                    {
                        return true;
                    }
                    a.path.iter().any(|step| match step {
                        Step::Index(x) => {
                            expr(checker, x, place, key, sets)
                        }
                        _ => false,
                    }) || expr(checker, &a.value, place, key, sets)
                }
                // Every branch must write; a loop body may not run at all.
                Stmt::If(i) => {
                    expr(checker, &i.cond, place, key, sets)
                        || i.else_block.as_ref().is_some_and(|other| {
                            [&i.then_block, other].iter().all(|b| {
                                stmts(checker, &b.statements, place, key, sets)
                            })
                        })
                }
                Stmt::While(_) | Stmt::For(_) => false,
                Stmt::Return(r) => r
                    .value
                    .as_ref()
                    .is_some_and(|e| expr(checker, e, place, key, sets)),
                Stmt::Undo(_) | Stmt::Fn(_) => false,
                Stmt::Break(_) | Stmt::Continue(_) => false,
            })
        }

        fn expr(
            checker: &Checker<'_>,
            e: &Expr,
            place: &PlaceKey,
            key: Option<&Expr>,
            sets: bool,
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
                    if (!sets || raw == "put")
                        && checker.mutating_method_expr(base, raw)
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
                    expr(checker, base, place, key, sets)
                        || args
                            .iter()
                            .any(|a| expr(checker, a, place, key, sets))
                }
                ExprKind::Call { args, .. }
                | ExprKind::Create { args, .. }
                | ExprKind::ListLit(args) => {
                    args.iter().any(|a| expr(checker, a, place, key, sets))
                }
                ExprKind::CallValue { callee, args } => {
                    expr(checker, callee, place, key, sets)
                        || args
                            .iter()
                            .any(|a| expr(checker, a, place, key, sets))
                }
                ExprKind::Unary { value, .. }
                | ExprKind::Ask(value)
                | ExprKind::Fault(value)
                | ExprKind::Member { base: value, .. } => {
                    expr(checker, value, place, key, sets)
                }
                ExprKind::Binary { op, left, right } => {
                    expr(checker, left, place, key, sets)
                        || !matches!(op, BinOp::And | BinOp::Or)
                            && expr(checker, right, place, key, sets)
                }
                ExprKind::Index { base, at } => {
                    expr(checker, base, place, key, sets)
                        || expr(checker, at, place, key, sets)
                }
                ExprKind::Chain { first, rest } => {
                    expr(checker, first, place, key, sets)
                        || rest.iter().any(|(_, x)| {
                            expr(checker, x, place, key, sets)
                        })
                }
                ExprKind::Range { start, end } => {
                    start.as_deref().is_some_and(|x| {
                        expr(checker, x, place, key, sets)
                    }) || end.as_deref().is_some_and(|x| {
                        expr(checker, x, place, key, sets)
                    })
                }
                ExprKind::Try { base, fault, .. } => {
                    expr(checker, base, place, key, sets)
                        || fault.as_deref().is_some_and(|f| {
                            expr(checker, f, place, key, sets)
                        })
                }
                ExprKind::VariantLit { base, fields, .. } => {
                    expr(checker, base, place, key, sets)
                        || fields.iter().any(|(_, _, x)| {
                            expr(checker, x, place, key, sets)
                        })
                }
                ExprKind::StructLit { fields, .. } => {
                    fields.iter().any(|(_, _, x)| {
                        expr(checker, x, place, key, sets)
                    })
                }
                ExprKind::Arena(a) => {
                    expr(checker, &a.cap, place, key, sets)
                        || expr(checker, &a.site, place, key, sets)
                        || stmts(
                            checker,
                            &a.body.statements,
                            place,
                            key,
                            sets,
                        )
                }
                ExprKind::Block(b) => {
                    stmts(checker, &b.statements, place, key, sets)
                }
                // The block of a step and the condition of a search may not
                // run at all.
                ExprKind::ChainCall { base, .. } => {
                    expr(checker, base, place, key, sets)
                }
                ExprKind::SearchCall { base, head, .. } => {
                    expr(checker, base, place, key, sets)
                        || matches!(&**head, SearchHead::Arg(x)
                            if expr(checker, x, place, key, sets))
                }
                ExprKind::Match(m) => {
                    expr(checker, &m.scrutinee, place, key, sets)
                        || !m.arms.is_empty()
                            && m.arms.iter().all(|arm| {
                                expr(checker, &arm.value, place, key, sets)
                            })
                }
                ExprKind::Str(parts) => parts.iter().any(|p| {
                    matches!(p, StrPart::Expr(x) if expr(checker, x, place, key, sets))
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

        stmts(self, &b.statements, place, key, sets)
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
            Ty::List(_) => matches!(name, "push" | "pop" | "sort" | "sort_descending"),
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
