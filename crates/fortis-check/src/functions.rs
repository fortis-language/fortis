use super::*;
use fortis_graph::ensures::Contract;

impl<'a> Checker<'a> {
    /// Collects spans of top-level rollback blocks in a body.
    pub(crate) fn top_level_undos(statements: &[Stmt]) -> BTreeSet<(u32, u32, u32)> {
        statements
            .iter()
            .filter_map(|s| match s {
                Stmt::Undo(b) => {
                    let at = b.span;
                    Some((at.file, at.start, at.end))
                }
                _ => None,
            })
            .collect()
    }

    /// Checks parameter names, types, and mutability, binding them into the current scope.
    /// Shared by functions, constructors, and methods.
    pub(crate) fn bind_params(&mut self, params: &[Param]) {
        let mut seen: Vec<&str> = Vec::new();
        for p in params {
            let wildcard = p.name == "_";
            if !wildcard
                && (p.name == "state" || p.name == "State")
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3006,
                        format!(
                            "`{}` is reserved: an argument cannot \
                             take its name",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_label("this name is reserved")
                    .with_note("give this argument another name"),
                );
                continue;
            }
            if !wildcard && seen.contains(&p.name.as_str()) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "argument `{}` is named twice",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_label("this argument is declared twice")
                    .with_note(
                        "inside a body one name must stand for one \
                         value",
                    ),
                );
                continue;
            }
            if !wildcard {
                seen.push(&p.name);
            }
            let Some(ty) = resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) else {
                self.sink.error(
                    codes::E4002,
                    format!("unknown type `{}`", p.ty),
                    p.ty.span,
                );
                continue;
            };
            pointer_mut_refused(
                p.is_mut,
                &ty,
                &p.name,
                p.name_span,
                self.sink,
            );
            if wildcard {
                continue;
            }
            self.scopes.last_mut().expect("scope exists").insert(
                p.name.clone(),
                Binding {
                    ty,
                    is_mut: p.is_mut,
                    kind: BindKind::Param,
                    fault_arm: None,
                },
            );
        }
    }

    pub(crate) fn function(&mut self, f: &Function) {
        self.generics =
            type_names(&f.generics);
        self.caps = capabilities::caps_of(&f.generics);
        self.effect_scope = effect_scope(&f.generics, f.name_span);
        self.scopes.push(HashMap::new());
        self.bind_params(&f.params);
        for c in &f.requires {
            self.entry_condition(c);
        }
        self.postconditions(f);
        self.top_undos = Self::top_level_undos(&f.body.statements);
        self.undoable.clear();
        self.block(&f.body.statements);
        self.top_undos.clear();
        self.undoable.clear();
        self.scopes.pop();

        if needs_return(self.result.as_ref())
            && !always_returns(&f.body.statements)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "function `{}` does not return a value on \
                             every path",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(missing_return_note(&f.body.statements)),
            );
        }
    }

    /// Checks a nested function: block-scoped name, own frame, and no implicit captures.
    ///
    /// The body sees its own parameters, itself (allowing direct recursion), and module
    /// items. Outer local bindings are hidden and must be passed explicitly as arguments.
    pub(crate) fn nested_function(&mut self, f: &Function) {
        let module = self.functions.contains_key(f.name.as_str())
            || self.builtins.contains_key(f.name.as_str());
        if module || self.lookup(&f.name).is_some() {
            let here = self.taken_here(&f.name);
            let says = if here {
                format!(
                    "name `{}` is already taken in this scope",
                    f.name
                )
            } else if module {
                format!("name `{}` is already taken in this \
                         module", f.name)
            } else {
                format!("name `{}` shadows an outer one", f.name)
            };
            self.sink.push(
                Diagnostic::error(codes::E3004, says, f.name_span)
                    .with_label("this name is already in scope")
                    .with_note(
                        "a nested function cannot use `shadow`; \
                         choose another name",
                    ),
            );
        }
        let mut params = Vec::new();
        let mut typed = true;
        for p in &f.params {
            match resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => params.push(ty),
                None => typed = false,
            }
        }
        let result = match &f.result {
            None => Some(None),
            Some(written) => {
                match resolve_in(
                    written,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                ) {
                    Some(ty) => Some(Some(ty)),
                    None => {
                        typed = false;
                        None
                    }
                }
            }
        };
        let Some(result) = result else {
            self.sink.error(
                codes::E4002,
                format!(
                    "unknown type `{}`",
                    f.result
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_default()
                ),
                f.result.as_ref().map_or(f.name_span, |t| t.span),
            );
            self.bind_params(&f.params);
            self.body_of_nested(f, false, &[], &[]);
            return;
        };
        if typed {
            let mut spec = ContractSpec::from_effects(
                f.effects.as_deref(),
                &self.effect_scope,
            );
            spec.no_capture = true;
            let ty = Ty::Fn(FnType::new(
                params.clone(),
                result.clone().map(Box::new),
                spec,
            ));
            self.scopes.last_mut().expect("scope exists").insert(
                f.name.clone(),
                Binding {
                    ty,
                    is_mut: false,
                    kind: BindKind::Function,
                    fault_arm: None,
                },
            );
            let writes =
                params.iter().any(|ty| self.may_write(ty, &self.caps));
            self.notes.ensures.0.insert(
                crate::nested_key(f),
                Contract { writes, ..Contract::default() },
            );
            self.notes.nested.insert(f.id, (params, result.clone()));
        }
        self.body_of_nested(f, false, &[], &[]);
        if needs_return(result.as_ref())
            && !always_returns(&f.body.statements)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "nested function `{}` does not return a value \
                         on every path",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(missing_return_note(&f.body.statements)),
            );
        }
    }

    /// Checks an anonymous function literal: computes its function type and checks its body.
    ///
    /// Captured bindings resolve in the enclosing scope and become read-only inside
    /// the body. The resulting type carries `(no_capture)` only when the capture list
    /// is empty, because capturing closures own heap-allocated environment state.
    pub(crate) fn anonymous_function(
        &mut self,
        f: &Anonymous,
        at: Span,
    ) -> Option<Ty> {
        let lifted = f.lifted();
        let mut params = Vec::new();
        let mut typed = true;
        for p in &lifted.params {
            match resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => params.push(ty),
                None => {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", p.ty),
                        p.ty.span,
                    );
                    typed = false;
                }
            }
        }
        let result = match &lifted.result {
            None => Some(None),
            Some(written) => match resolve_in(
                written,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => Some(Some(ty)),
                None => {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{written}`"),
                        written.span,
                    );
                    typed = false;
                    None
                }
            },
        };
        let mut captures: Vec<(String, Ty)> = Vec::new();
        let mut refused: Vec<String> = Vec::new();
        for c in &f.captures {
            let Some(binding) = self.lookup(&c.name).cloned() else {
                if self.hidden_outer(&c.name) {
                    self.hidden_name(&c.name, c.name_span);
                } else {
                    self.undeclared(&c.name, c.name_span);
                }
                typed = false;
                refused.push(c.name.clone());
                continue;
            };
            if binding.kind == BindKind::ReturnName {
                self.return_name_used(&c.name, c.name_span);
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            let source = binding.ty;
            if source == Ty::Text {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5033,
                        "`Text` cannot be captured: it is only shown or \
                         passed on",
                        c.span,
                    )
                    .with_note(
                        "a closure captures values, not text shown in \
                         place",
                    ),
                );
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            if carried(&source, &self.tables()) == Carries::View {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "`{}` is a view: a closure captures values, \
                             not places",
                            source.name()
                        ),
                        c.span,
                    )
                    .with_note(
                        "a view does not outlive the place it looks at; \
                         capture the value itself",
                    ),
                );
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            if holds_cell(&source) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "cell owner `{}` cannot be captured: it \
                             lives and closes with its block",
                            source.name()
                        ),
                        c.span,
                    )
                    .with_note(
                        "capture `&c` as `Addr<...>` instead: the \
                         address outlives the block",
                    ),
                );
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            let ty = if c.copy {
                let Some(copied) = self.capture_copy(c, &source) else {
                    typed = false;
                    refused.push(c.name.clone());
                    continue;
                };
                if self.has_own_copy(&source) {
                    self.notes
                        .sites
                        .note(c.span, Reason::StackLimitExceeded);
                }
                copied
            } else {
                source.clone()
            };
            self.typed.insert(c.id, ty.clone());
            captures.push((c.name.clone(), ty));
        }
        for p in &lifted.params {
            if captures.iter().any(|(name, _)| name == &p.name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!(
                            "argument `{}` is named like a captured \
                             name",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_note(
                        "a captured name is a local of the closure; \
                         give the argument another name",
                    ),
                );
                typed = false;
            }
        }
        let Some(result) = result else {
            self.body_of_nested(&lifted, true, &captures, &refused);
            return None;
        };
        self.notes
            .nested
            .insert(f.function.id, (params.clone(), result.clone()));
        self.body_of_nested(&lifted, true, &captures, &refused);
        if needs_return(result.as_ref())
            && !always_returns(&lifted.body.statements)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    "anonymous function does not return a value on \
                     every path",
                    at,
                )
                .with_note(missing_return_note(&lifted.body.statements)),
            );
        }
        typed.then(|| {
            let mut spec = ContractSpec::from_effects(
                lifted.effects.as_deref(),
                &self.effect_scope,
            );
            spec.no_capture = f.captures.is_empty();
            Ty::Fn(FnType::new(
                params,
                result.map(Box::new),
                spec,
            ))
        })
    }

    /// Checks the value type of `capture(c.copy())` using the same `method_on` rules
    /// as a regular `.copy()` call. Capturing closures cannot be copied here either.
    pub(crate) fn capture_copy(
        &mut self,
        c: &fortis_tree::Capture,
        ty: &Ty,
    ) -> Option<Ty> {
        let own = match ty {
            Ty::Optional(inner, _) => inner.as_ref(),
            other => other,
        };
        if matches!(own, Ty::Fn(sig) if sig.may_capture()) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    "a closure with captures has no `.copy()`: one \
                     word would not copy its environment",
                    c.span,
                )
                .with_note(
                    "the name is captured as it is: `.copy()` copies \
                     only values without an environment",
                ),
            );
            return None;
        }
        let base = Expr::with_id(c.id, ExprKind::Name(c.name.clone()), c.name_span);
        self.method_on(ty, &base, "copy", c.span, &[], None)
    }

    /// Returns whether a type defines its own `copy` method, which takes precedence
    /// over the built-in shallow copy.
    pub(crate) fn has_own_copy(&self, ty: &Ty) -> bool {
        let own = match ty {
            Ty::Optional(inner, _) => inner.as_ref(),
            other => other,
        };
        matches!(
            own,
            Ty::Data(name, _)
                if self
                    .types
                    .get(name)
                    .is_some_and(|i| i.methods.contains_key("copy"))
        )
    }

    /// Checks the body of a nested function with its own scope floor, loop depth, and undo set.
    pub(crate) fn body_of_nested(
        &mut self,
        f: &Function,
        anonymous: bool,
        captures: &[(String, Ty)],
        refused: &[String],
    ) {
        let binding = self
            .scopes
            .last()
            .and_then(|s| s.get(&f.name))
            .cloned();
        let saved_result = self.result.clone();
        let saved_place = self.result_place.clone();
        let saved_loops = std::mem::replace(&mut self.loops, 0);
        let saved_loop_scopes = std::mem::take(&mut self.loop_scopes);
        let saved_frames = std::mem::take(&mut self.frames);
        let saved_undoable = std::mem::take(&mut self.undoable);
        let saved_aliases = std::mem::take(&mut self.mut_aliases);
        let saved_alias_bases =
            std::mem::take(&mut self.mut_alias_bases);
        let saved_making = self.making.take();
        let saved_answering =
            std::mem::replace(&mut self.answering, false);
        let saved_arena = std::mem::replace(&mut self.in_arena, 0);
        let saved_body = self.arena_body.take();
        let saved_atomic = std::mem::replace(&mut self.in_atomic, false);
        let saved_frames_local = std::mem::take(&mut self.undo_frames);
        let saved_undos = std::mem::replace(
            &mut self.top_undos,
            f.body
                .statements
                .iter()
                .filter_map(|s| match s {
                    Stmt::Undo(b) => Some((
                        b.span.file,
                        b.span.start,
                        b.span.end,
                    )),
                    _ => None,
                })
                .collect(),
        );
        self.result = match &f.result {
            None => None,
            Some(written) => resolve_in(
                written,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ),
        };
        self.result_place = f.result.clone();
        self.scopes.push(HashMap::new());
        self.floors.push((self.scopes.len() - 1, anonymous));
        for name in refused {
            if name == "_" {
                continue;
            }
            self.scopes.last_mut().expect("scope exists").insert(
                name.clone(),
                Binding {
                    ty: Ty::Unit,
                    is_mut: false,
                    kind: BindKind::Refused,
                    fault_arm: None,
                },
            );
        }
        for (name, ty) in captures {
            if name == "_" {
                continue;
            }
            self.scopes.last_mut().expect("scope exists").insert(
                name.clone(),
                Binding {
                    ty: ty.clone(),
                    is_mut: false,
                    kind: BindKind::Capture,
                    fault_arm: None,
                },
            );
        }
        if let Some(binding) = binding {
            self.scopes
                .last_mut()
                .expect("scope exists")
                .insert(f.name.clone(), binding);
        }
        self.bind_params(&f.params);
        self.block(&f.body.statements);
        self.floors.pop();
        self.scopes.pop();
        self.result = saved_result;
        self.result_place = saved_place;
        self.loops = saved_loops;
        self.loop_scopes = saved_loop_scopes;
        self.frames = saved_frames;
        self.undoable = saved_undoable;
        self.mut_aliases = saved_aliases;
        self.mut_alias_bases = saved_alias_bases;
        self.making = saved_making;
        self.answering = saved_answering;
        self.in_arena = saved_arena;
        self.arena_body = saved_body;
        self.in_atomic = saved_atomic;
        self.top_undos = saved_undos;
        self.undo_frames = saved_frames_local;
    }

    /// Checks an undo block (`~{ ... }`).
    ///
    /// Allowed only at the top level of a function body returning `~T` so every
    /// exit path shares one undo stack. Runs when returning empty and cannot itself
    /// propagate emptiness out of the function.
    pub(crate) fn undo_stmt(&mut self, b: &Block) {
        let at = (b.span.file, b.span.start, b.span.end);
        if !self.top_undos.contains(&at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5023,
                    "a rollback is armed only at the top of the body",
                    b.span,
                )
                .with_note(
                    "inside a branch or a loop it would be armed on some \
                     paths and not on others",
                )
                .with_help(
                    "move it out, right after what it undoes, or put \
                     the branch into its own function with a `~` \
                     answer",
                ),
            );
        }
        if self.undo_frames.is_empty()
            && !matches!(self.result, Some(Ty::Optional(..)))
        {
            let shown = self
                .result
                .as_ref()
                .map(|t| format!("`{}`", t.name()))
                .unwrap_or_else(|| "nothing".to_string());
            self.sink.push(
                Diagnostic::error(
                    codes::E5026,
                    format!(
                        "a rollback runs on an absence, but the function \
                         answers {shown}"
                    ),
                    b.span,
                )
                .with_help("the answer of the function is `~T`"),
            );
        }
        self.undo_scan_stmts(&b.statements, 0);
        let mut loops: Vec<Span> = Vec::new();
        let mut jumps: Vec<Span> = Vec::new();
        walk_body(&b.statements, &mut |node| {
            match node {
                BodyNode::Stmt(Stmt::While(w)) => loops.push(w.body.span),
                BodyNode::Stmt(Stmt::For(f)) => loops.push(f.body.span),
                BodyNode::Stmt(Stmt::Break(span) | Stmt::Continue(span)) => {
                    jumps.push(*span)
                }
                _ => {}
            }
            None
        });
        if let Some(span) = jumps.into_iter().find(|jump| {
            !loops.iter().any(|body| {
                body.file == jump.file
                    && body.start <= jump.start
                    && jump.end <= body.end
            })
        }) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5023,
                    "a rollback does not jump to an outer loop",
                    span,
                )
                .with_note(
                    "a rollback runs only when the function leaves with \
                     an absence, not on a loop exit",
                ),
            );
        }
        self.frames.push(Ok((b.id, b.span)));
        self.scopes.push(HashMap::new());
        self.block(&b.statements);
        self.scopes.pop();
        self.frames.pop();
    }

    /// Scans a rollback body for exits that leave the rollback or its frame.
    ///
    /// `bodies` counts enclosing transactional `match` first blocks lexically
    /// inside the rollback body: `?` and local fault exits may target those,
    /// while `return` always leaves the function.
    fn undo_scan_stmts(&mut self, statements: &[Stmt], bodies: usize) {
        for s in statements {
            match s {
                Stmt::Let(l) => self.undo_scan_expr(&l.value, bodies),
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Post(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => self.undo_scan_expr(e, bodies),
                Stmt::If(i) => {
                    self.undo_scan_expr(&i.cond, bodies);
                    self.undo_scan_stmts(&i.then_block.statements, bodies);
                    if let Some(b) = &i.else_block {
                        self.undo_scan_stmts(&b.statements, bodies);
                    }
                }
                Stmt::While(w) => {
                    self.undo_scan_expr(&w.cond, bodies);
                    self.undo_scan_stmts(&w.body.statements, bodies);
                }
                Stmt::For(f) => {
                    self.undo_scan_expr(&f.source, bodies);
                    self.undo_scan_stmts(&f.body.statements, bodies);
                }
                Stmt::Assign(a) => {
                    if let Some(ptr) = &a.deref {
                        self.undo_scan_expr(ptr, bodies);
                    }
                    for step in &a.path {
                        if let Step::Index(e) = step {
                            self.undo_scan_expr(e, bodies);
                        }
                    }
                    self.undo_scan_expr(&a.value, bodies);
                }
                Stmt::Return(r) => {
                    if !r.local || bodies == 0 {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E5023,
                                "a rollback does not leave the function",
                                r.span,
                            )
                            .with_note(
                                "it runs while the function leaves with \
                                 an absence already",
                            ),
                        );
                    }
                    if let Some(e) = &r.value {
                        self.undo_scan_expr(e, bodies);
                    }
                }
                Stmt::Undo(b) => self.undo_scan_stmts(&b.statements, bodies),
                Stmt::Fn(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    fn undo_scan_expr(&mut self, e: &Expr, bodies: usize) {
        match &e.kind {
            ExprKind::Try { base, fault, .. } => {
                if bodies == 0 {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E5023,
                            "a rollback does not leave the function",
                            e.span,
                        )
                        .with_note(
                            "it runs while the function leaves with an \
                             absence already",
                        ),
                    );
                }
                self.undo_scan_expr(base, bodies);
                if let Some(fault) = fault {
                    self.undo_scan_expr(fault, bodies);
                }
                return;
            }
            ExprKind::Match(m) => {
                if let ExprKind::Block(b) = &m.scrutinee.kind {
                    self.undo_scan_stmts(&b.statements, bodies + 1);
                } else {
                    self.undo_scan_expr(&m.scrutinee, bodies);
                }
                for arm in &m.arms {
                    arm.pattern.visit_exprs(&mut |x| {
                        self.undo_scan_expr(x, bodies)
                    });
                    self.undo_scan_expr(&arm.value, bodies);
                }
                return;
            }
            ExprKind::Block(b) => {
                self.undo_scan_stmts(&b.statements, bodies);
                return;
            }
            ExprKind::Fn(_) => return,
            _ => {}
        }
        match &e.kind {
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(x) = part {
                        self.undo_scan_expr(x, bodies);
                    }
                }
            }
            ExprKind::Unary { value, .. }
            | ExprKind::Ask(value)
            | ExprKind::Fault(value) => self.undo_scan_expr(value, bodies),
            ExprKind::Member { base, .. } => {
                self.undo_scan_expr(base, bodies)
            }
            ExprKind::Binary { left, right, .. } => {
                self.undo_scan_expr(left, bodies);
                self.undo_scan_expr(right, bodies);
            }
            ExprKind::Index { base, at } => {
                self.undo_scan_expr(base, bodies);
                self.undo_scan_expr(at, bodies);
            }
            ExprKind::Chain { first, rest } => {
                self.undo_scan_expr(first, bodies);
                for (_, x) in rest {
                    self.undo_scan_expr(x, bodies);
                }
            }
            ExprKind::Call { args, .. }
            | ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => {
                for x in args {
                    self.undo_scan_expr(x, bodies);
                }
            }
            ExprKind::Range { start, end } => {
                if let Some(start) = start {
                    self.undo_scan_expr(start, bodies);
                }
                if let Some(end) = end {
                    self.undo_scan_expr(end, bodies);
                }
            }
            ExprKind::CallValue { callee, args }
            | ExprKind::MethodCall {
                base: callee,
                args,
                ..
            } => {
                self.undo_scan_expr(callee, bodies);
                for x in args {
                    self.undo_scan_expr(x, bodies);
                }
            }
            ExprKind::VariantLit { base, fields, .. } => {
                self.undo_scan_expr(base, bodies);
                for (_, _, x) in fields {
                    self.undo_scan_expr(x, bodies);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, _, x) in fields {
                    self.undo_scan_expr(x, bodies);
                }
            }
            ExprKind::Arena(a) => {
                self.undo_scan_expr(&a.cap, bodies);
                self.undo_scan_expr(&a.site, bodies);
                self.undo_scan_stmts(&a.body.statements, bodies);
            }
            ExprKind::ChainCall { base, block, .. } => {
                self.undo_scan_expr(base, bodies);
                self.undo_scan_stmts(&block.body.statements, bodies);
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.undo_scan_expr(base, bodies);
                match &**head {
                    SearchHead::Arg(x) => {
                        self.undo_scan_expr(x, bodies)
                    }
                    SearchHead::Pattern { .. } => {}
                    SearchHead::Bind { cond, .. } => {
                        self.undo_scan_expr(cond, bodies)
                    }
                }
            }
            _ => {}
        }
    }

    /// Checks a `return` statement against the enclosing function's declared return type.
    ///
    /// `return;` is the success of `() ~ Δ`: the unit value fills the layer.
    pub(crate) fn return_stmt(&mut self, r: &ReturnStmt) {
        let empty = r.value.as_ref()
            .is_some_and(|v| matches!(v.kind, ExprKind::Empty));
        if r.local && !self.undo_frames.is_empty() {
            if let Some(v) = &r.value {
                if empty {
                    self.note_sites(v);
                    let frame_idx = self.undo_frames.len() - 1;
                    let added = Faults::unnamed();
                    let frame =
                        &mut self.undo_frames[frame_idx];
                    frame.faults = frame.faults.union(&added);
                    frame.fault_exprs.push(v.id);
                    self.typed.insert(
                        v.id,
                        Ty::Optional(Box::new(Ty::Unit), added),
                    );
                } else if let ExprKind::Fault(inner) = &v.kind {
                    let direct = r.span.file == v.span.file
                        && r.span.start == v.span.start;
                    let was_fresh = self.fresh_fault;
                    if direct {
                        self.fresh_fault = true;
                    }
                    let frame_idx = self.undo_frames.len() - 1;
                    let got = self.local_fault_value(
                        v, inner, frame_idx,
                    );
                    self.fresh_fault = was_fresh;
                    if got.is_none() {
                        return;
                    }
                }
            }
            return;
        }
        let result = self.result.clone();
        match (result.as_ref(), &r.value) {
            (None, None) => {}
            (None, Some(v)) => {
                if !empty {
                    self.expr(v, None);
                }
                let (said, note) = if self.in_check {
                    (
                        "a check gives no result",
                        "drop the value: `return;`",
                    )
                } else {
                    (
                        "the function declared no result",
                        "write the type after `as` or drop the value",
                    )
                };
                self.sink.push(
                    Diagnostic::error(codes::E4029, said, v.span)
                        .with_note(note),
                );
            }
            (Some(want), None) => {
                if !matches!(want, Ty::Optional(inner, _) if **inner == Ty::Unit)
                {
                    let mut said = Diagnostic::error(
                        codes::E4001,
                        format!("the function must return \
                                 `{}`", want.name()),
                        r.span,
                    );
                    if matches!(want, Ty::Optional(..)) {
                        said = said.with_help("write `return ~;`");
                    }
                    self.sink.push(said);
                }
            }
            (Some(want), Some(v)) if empty && !matches!(want, Ty::Optional(..)) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!("the function must return `{}`", want.name()),
                        v.span,
                    )
                    .with_help("declare the result as `~T`"),
                );
            }
            (Some(want), Some(v)) if empty => {
                self.note_sites(v);
                let Ty::Optional(_, faults) = want else {
                    unreachable!("checked optional just above")
                };
                if !faults.has_unnamed() {
                    let direct = r.span.file == v.span.file
                        && r.span.start == v.span.start
                        && r.span.end == v.span.end;
                    let what = if direct { "`~?;`" } else { "`return ~;`" };
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "{what} names the unnamed fault, but \
                                 `{}` has none",
                                want.name()
                            ),
                            v.span,
                        )
                        .with_label("there is no `~` in the result")
                        .with_help(
                            "name the fault: `return ~Card { ... };` \
                             or add `| ~`",
                        ),
                    );
                }
                self.typed.insert(v.id, want.clone());
            }
            (Some(want), Some(v)) => {
                let want = want.clone();
                self.answering = self.making.is_some()
                    && matches!(v.kind, ExprKind::StructLit { .. });
                let direct = r.span.file == v.span.file
                    && r.span.start == v.span.start;
                let was_fresh = self.fresh_fault;
                if direct {
                    self.fresh_fault = true;
                }
                let got = self.expr(v, Some(&want));
                self.fresh_fault = was_fresh;
                self.answering = false;
                if let Some(actual) = got {
                    self.leaves_arena(&actual, "return", v.span);
                    let place = self.result_place.clone();
                    let declared = place.as_ref();
                    if !self.takes_declared(
                        &actual, &want, v.id, v.span, declared,
                    ) {
                        if holds_ref(&actual, &self.tables())
                            && !is_fallible_view(&actual, &self.tables())
                        {
                            self.ref_left(&actual, v.span);
                        } else {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "declared result `{}`, but `{}` \
                                             is returned",
                                        want.name(),
                                        actual.name()
                                    ),
                                    v.span,
                                )
                                .with_note(
                                    "the language has no implicit \
                                            conversions",
                                ),
                            );
                        }
                    }
                }
            }
        }
    }

    /// Resolves a module function name as a first-class function value.
    /// User declarations are checked before built-ins; declaration checks prevent collisions.
    pub(crate) fn function_value(&mut self, name: &str, at: Span) -> Option<Ty> {
        let sig = &self.functions[name];
        if sig.refused {
            return None;
        }
        let why = if !sig.requires.is_empty() {
            Some(
                "a function with `requires` cannot be taken \
                 as a value",
            )
        } else if !sig.generics.is_empty() || !sig.scope.is_empty() {
            Some("a generic function cannot be taken as a value")
        } else {
            None
        };
        if let Some(why) = why {
            self.sink.error(codes::E4001, why, at);
            return None;
        }
        if sig.result.as_ref().is_some_and(|r| holds_ref(r, &self.tables())) {
            self.sink.error(
                codes::E5018,
                "a function whose fault carries a view is called directly",
                at,
            );
            return None;
        }
        let mut spec = sig.spec.clone();
        spec.no_capture = true;
        spec.ensures = false;
        Some(Ty::Fn(FnType::new(
            sig.params.clone(),
            sig.result.clone().map(Box::new),
            spec,
        )))
    }

    pub(crate) fn call_value(&mut self, callee: &Expr, args: &[Expr], at: Span) -> Option<Ty> {
        let ty = self.expr(callee, None)?;
        let Ty::Fn(sig) = ty else {
            self.sink.error(
                codes::E4001,
                format!("a value of type `{}` is not a \
                         function", ty.name()),
                callee.span,
            );
            return None;
        };
        self.notes.sites.note(at, Reason::StackLimitExceeded);
        if args.len() != sig.params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for function value: \
                     expected {}, passed {}",
                    sig.params.len(), args.len()
                ),
                at,
            );
        }
        for (i, arg) in args.iter().enumerate() {
            let want = sig.params.get(i);
            if sig.permits(WRITE)
                && matches!(want, Some(Ty::MutRef(_) | Ty::MutPtr(_)))
                && let Some(place) = self.place_key_expr(arg)
            {
                self.changed_after_undoable(&place, arg.span);
            }
            if let (Some(got), Some(want)) = (self.arg_expr(arg, want), want)
                && !self.takes(&got, want, arg.id, arg.span)
                && !self.static_view(arg, &got, want)
            {
                let said = Diagnostic::error(
                    codes::E4001,
                    format!("argument of type `{}`, parameter \
                             `{}`", got.name(), want.name()),
                    arg.span,
                );
                if let Some(said) = self.mismatch(said, arg, &got, want) {
                    self.sink.push(said);
                }
            }
        }
        Some(sig.result.as_deref().cloned().unwrap_or(Ty::Unit))
    }

    /// Checks a call targeting a local binding (a function value rather than a module function).
    /// Explicit type arguments do not alter a local value's already-known type.
    pub(crate) fn call_local(
        &mut self,
        callee: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        at: Span,
    ) -> Option<Ty> {
        if explicit.is_empty() {
            return self.call_value(&Expr::call_head(callee, at), args, at);
        }
        if self.explicit_bound(explicit, &[], &mut HashMap::new()) {
            let callable = self
                .lookup(callee)
                .is_some_and(|b| matches!(b.ty, Ty::Fn(_)));
            if callable {
                self.type_arity(callee, 0, explicit, at, false);
            } else {
                self.call_value(&Expr::call_head(callee, at), args, at);
            }
        }
        for a in args {
            self.expr(a, None);
        }
        None
    }

    /// Derives the key and value types of an empty map from explicit type
    /// arguments or the expected target type.
    fn map_type(
        &mut self,
        explicit: &[TypeExpr],
        span: Span,
        expected: Option<&Ty>,
        kind: MapKind,
    ) -> Option<Ty> {
        let name = kind.name();
        if !explicit.is_empty() {
            if explicit.len() != 2 {
                self.type_arity(name, 2, explicit, span, false);
                None
            } else {
                let mut bound = HashMap::new();
                let places = ["K".to_string(), "V".to_string()];
                if self.explicit_bound(explicit, &places, &mut bound) {
                    let key = bound["K"].clone();
                    let value = bound["V"].clone();
                    let why = match kind {
                        MapKind::Hash => {
                            if unfit_key(&key, self.types, &mut Walk::default())
                                .is_none()
                            {
                                unfit_part(&key, self.types)
                            } else {
                                None
                            }
                        }
                        MapKind::Tree => unfit_tree_key(&key),
                    };
                    if let Some(why) = why {
                        say_unfit_key(
                            self.sink,
                            &why,
                            kind,
                            explicit[0].span,
                        );
                    }
                    Some(Ty::Map(Box::new(key), Box::new(value), kind))
                } else {
                    None
                }
            }
        } else if let Some(Ty::Map(k, v, _)) = expected {
            Some(Ty::Map(k.clone(), v.clone(), kind))
        } else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4024,
                    "an empty map has nowhere to take its type \
                     from",
                    span,
                )
                .with_note(format!("declare it: `as {name}<string, int>`")),
            );
            None
        }
    }

    /// Checks an empty map literal, deriving key and value types from explicit
    /// type arguments or the expected target type.
    pub(crate) fn empty_map(
        &mut self,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
        kind: MapKind,
    ) -> Option<Ty> {
        let out = self.map_type(explicit, span, expected, kind);
        let name = kind.name();
        if !args.is_empty() && (explicit.is_empty() || out.is_some()) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4009,
                    format!(
                        "`{name}` is built without arguments, but \
                         {} were passed",
                        args.len()
                    ),
                    span,
                )
                .with_note("pairs are added later: `put`"),
            );
        }
        for a in args {
            self.expr(a, None);
        }
        out
    }

    /// Checks `Map::with_seed(seed)`: an empty map whose hash index uses `seed`.
    pub(crate) fn with_seed_map(
        &mut self,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let out = self.map_type(explicit, span, expected, MapKind::Hash);
        if args.len() != 1 {
            self.sink.error(
                codes::E4009,
                format!(
                    "`Map::with_seed` takes one seed, passed {}",
                    args.len()
                ),
                span,
            );
        }
        let want = Ty::Int(IntWidth::unsigned(64));
        for a in args {
            if let Some(t) = self.expr(a, Some(&want))
                && t != want
            {
                self.sink.error(
                    codes::E4001,
                    format!(
                        "the seed of `Map::with_seed` is `u64`, \
                         passed `{}`",
                        t.name()
                    ),
                    a.span,
                );
            }
        }
        out
    }

    /// Checks `Resource::bytes(n)`: a resource of `n` bytes.
    pub(crate) fn bytes_resource(
        &mut self,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
    ) -> Option<Ty> {
        if !explicit.is_empty() {
            self.type_arity("Resource::bytes", 0, explicit, span, false);
            for a in args {
                self.expr(a, None);
            }
            return None;
        }
        if args.len() != 1 {
            self.sink.push(
                Diagnostic::error(
                    codes::E4009,
                    format!(
                        "wrong number of arguments for `Resource::bytes`: \
                         expected 1, passed {}",
                        args.len()
                    ),
                    span,
                )
                .with_note("`Resource::bytes` takes `i64`"),
            );
        }
        let want = Ty::Int(IntWidth::signed(64));
        let wanted = std::iter::once(Some(want)).chain(
            std::iter::repeat(None)
                .take(args.len().saturating_sub(1)),
        );
        for (a, want) in args.iter().zip(wanted) {
            let got = self.arg_expr(a, want.as_ref());
            if let (Some(want), Some(actual)) = (want, &got)
                && !self.takes(actual, &want, a.id, a.span)
                && !self.static_view(a, actual, &want)
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "argument of type `{}`, but `{}` \
                             is needed",
                            actual.name(),
                            want.name()
                        ),
                        a.span,
                    )
                    .with_note(format!(
                        "`Resource::bytes` takes `{}`",
                        want.name()
                    )),
                );
            }
        }
        Some(Ty::Resource)
    }

    /// Checks that explicit type arguments either match the declared arity or are omitted.
    pub(crate) fn type_arity(
        &mut self,
        callee: &str,
        expected: usize,
        written: &[TypeExpr],
        at: Span,
        effect_scope: bool,
    ) {
        let list = match (written.first(), written.last()) {
            (Some(first), Some(last)) => first.span.to(last.span),
            _ => at,
        };
        let message = if expected == 0 {
            format!("`{callee}` takes no type arguments")
        } else {
            format!(
                "`{callee}` takes {expected} type arguments, \
                 passed {}",
                written.len()
            )
        };
        let note = if effect_scope {
            "an effect parameter is inferred from the callbacks, \
             not passed as a type"
        } else {
            "the list is written in full or left out for inference"
        };
        self.sink.push(
            Diagnostic::error(codes::E4004, message, list).with_note(note),
        );
    }

    /// Resolves explicit type arguments and populates the substitution map.
    /// Phantom arguments are validated too. Returns `false` if already rejected.
    pub(crate) fn explicit_bound(
        &mut self,
        written: &[TypeExpr],
        names: &[String],
        bound: &mut HashMap<String, Ty>,
    ) -> bool {
        let mut types = Vec::new();
        let mut fits = true;
        for arg in written {
            if !self.words_ok(arg) {
                fits = false;
                continue;
            }
            let Some(ty) =
                resolve_in(
                    arg,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                )
            else {
                self.sink.error(
                    codes::E4002,
                    format!("unknown type `{arg}`"),
                    arg.span,
                );
                fits = false;
                continue;
            };
            types.push(ty);
        }
        if !fits {
            return false;
        }
        for (i, ty) in types.iter().enumerate() {
            let name = names.get(i).map(|n| n.as_str());
            if !self.binding_fits(name, ty, written[i].span) {
                fits = false;
            }
        }
        if !fits {
            return false;
        }
        for (name, ty) in names.iter().zip(types) {
            bound.insert(name.clone(), ty);
        }
        true
    }

    /// Checks that every contract/effect word in a written type expression is valid.
    pub(crate) fn words_ok(&self, ty: &TypeExpr) -> bool {
        match &ty.kind {
            TypeExprKind::Named { args, .. } => {
                args.iter().all(|a| self.words_ok(a))
            }
            TypeExprKind::Optional(inner, faults) => {
                self.words_ok(inner)
                    && faults
                        .iter()
                        .filter_map(FaultExpr::ty)
                        .all(|ty| self.words_ok(ty))
            }
            TypeExprKind::Group(inner) => self.words_ok(inner),
            TypeExprKind::Ptr { inner, .. } => self.words_ok(inner),
            TypeExprKind::Fn {
                params,
                result,
                contracts,
            } => {
                params.iter().all(|p| self.words_ok(p))
                    && result
                        .as_ref()
                        .is_none_or(|r| self.words_ok(r))
                    && contracts
                        .as_deref()
                        .unwrap_or(&[])
                        .iter()
                        .all(|(n, _)| {
                            contracts::contract_word(n).is_some()
                                || self
                                    .effect_scope
                                    .iter()
                                    .any(|(w, _)| w == n)
                        })
            }
        }
    }

    pub(crate) fn call(
        &mut self,
        expr_id: NodeId,
        callee: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if callee == "Map" {
            return self.empty_map(
                explicit, args, span, expected, MapKind::Hash,
            );
        }
        if callee == "TreeMap" {
            return self.empty_map(
                explicit, args, span, expected, MapKind::Tree,
            );
        }
        if callee == "Map::with_seed" {
            return self.with_seed_map(explicit, args, span, expected);
        }
        if callee == "Resource::bytes" {
            return self.bytes_resource(explicit, args, span);
        }
        if self.types.contains_key(callee) {
            return self.build(expr_id, callee, explicit, args, span, expected);
        }
        if let Some(sig) = self.functions.get(callee) {
            if sig.refused {
                if !explicit.is_empty() {
                    self.explicit_bound(
                        explicit,
                        &[],
                        &mut HashMap::new(),
                    );
                }
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
            let (params, result) =
                (sig.params.clone(), sig.result.clone());
            let generics = sig.generics.clone();
            let bounds = sig.bounds.clone();
            let scope = sig.scope.clone();
            if !explicit.is_empty() && explicit.len() != generics.len() {
                self.type_arity(
                    callee,
                    generics.len(),
                    explicit,
                    span,
                    !scope.is_empty(),
                );
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
            if args.len() != params.len() {
                self.sink.error(
                    codes::E4009,
                    format!(
                        "wrong number of arguments for `{callee}`: \
                        expected {}, passed {}",
                        params.len(),
                        args.len()
                    ),
                    span,
                );
                return result;
            }
            let mut bound: HashMap<String, Ty> = HashMap::new();
            let mut said: Vec<usize> = Vec::new();
            if !generics.is_empty() {
                if explicit.is_empty() {
                    said = self.bind_args(args, &params, &mut bound);
                    let missing: Vec<&String> = generics
                        .iter()
                        .filter(|g| !bound.contains_key(*g))
                        .collect();
                    if !said.is_empty() {
                        return None;
                    }
                    if let Some(first) = missing.first() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4004,
                                format!(
                                    "nothing to infer `{first}` from"
                                ),
                                span,
                            )
                            .with_note(
                                "a type parameter is inferred from \
                                 the arguments, not from where the \
                                 answer goes",
                            ),
                        );
                        return None;
                    }
                } else if !self.explicit_bound(
                    explicit,
                    &generics,
                    &mut bound,
                ) {
                    for a in args {
                        self.expr(a, None);
                    }
                    return None;
                }
                let got = generics
                    .iter()
                    .map(|g| (g.clone(), bound[g].clone()))
                    .collect();
                self.notes
                    .instances
                    .insert(expr_id, (callee.to_string(), got));
            }
            if !bounds.is_empty() && !bound.is_empty() {
                let wanted: Vec<(String, Caps, Ty, Span)> = bounds
                    .iter()
                    .filter_map(|(name, caps)| {
                        let ty = bound.get(name)?.clone();
                        let at = if explicit.is_empty() {
                            args.iter()
                                .zip(&params)
                                .find(|(_, p)| p.mentions_var(Some(name)))
                                .map_or(span, |(a, _)| a.span)
                        } else {
                            generics
                                .iter()
                                .position(|g| g == name)
                                .and_then(|i| explicit.get(i))
                                .map_or(span, |t| t.span)
                        };
                        Some((name.clone(), *caps, ty, at))
                    })
                    .collect();
                self.check_bounds(&wanted);
            }
            let params: Vec<Ty> = params
                .iter()
                .map(|t| Self::substitute(t, &bound))
                .collect();
            let result = result.map(|t| Self::substitute(&t, &bound));
            let mut esubst: EffectSubst = EffectSubst::new();
            let mut actuals: Vec<Option<Ty>> = Vec::new();
            for (i, (a, want)) in
                args.iter().zip(params.iter()).enumerate()
            {
                if said.contains(&i) {
                    actuals.push(None);
                    continue;
                }
                let actual = self.arg_expr(a, Some(want));
                if let Some(actual) = &actual
                    && let Ty::Fn(want) = want
                    && want.has_trace_vars()
                {
                    let boundary = match actual {
                        Ty::Fn(got) => got.boundary(),
                        _ => ContractSpec::default().boundary(),
                    };
                    for id in want.trace_vars() {
                        esubst.entry(id)
                            .and_modify(|entry| *entry = entry.union(&boundary))
                            .or_insert_with(|| boundary.clone());
                    }
                }
                actuals.push(actual);
            }
            for (name, id) in &scope {
                if !esubst.contains_key(id) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4004,
                            format!(
                                "nothing to infer `{name}` from"
                            ),
                            span,
                        )
                        .with_note(
                            "an effect parameter is inferred from \
                             the callbacks, not from where the \
                             answer goes",
                        ),
                    );
                    return None;
                }
            }
            if !esubst.is_empty() {
                self.notes.subst.insert(
                    (span.file, span.start, span.end),
                    esubst.clone(),
                );
            }
            let params: Vec<Ty> = params
                .iter()
                .map(|t| {
                    fortis_graph::substituted_with_effects(t, &HashMap::new(), &esubst)
                })
                .collect();
            let result = result.map(|t| {
                fortis_graph::substituted_with_effects(&t, &HashMap::new(), &esubst)
            });
            for (i, (a, want)) in
                args.iter().zip(params.iter()).enumerate()
            {
                if said.contains(&i) {
                    continue;
                }
                let Some(actual) = &actuals[i] else { continue };
                if !self.takes(actual, want, a.id, a.span)
                    && !self.static_view(a, actual, want)
                {
                    let said = Diagnostic::error(
                        codes::E4001,
                        format!(
                            "argument of type `{}`, \
                             parameter `{}`",
                            actual.name(),
                            want.name()
                        ),
                        a.span,
                    )
                    .with_note(
                        "the language has no implicit \
                         conversions",
                    );
                    if let Some(said) =
                        self.mismatch(said, a, actual, want)
                    {
                        self.sink.push(said);
                    }
                }
            }
            return Some(result.unwrap_or(Ty::Unit));
        }
        let Some(params) = self.builtins.get(callee).cloned() else {
            if self.hidden_outer(callee) {
                self.hidden_name(callee, span);
            } else {
                let mut said = Diagnostic::error(
                    codes::E3001,
                    format!("function `{callee}` is not declared"),
                    span,
                );
                if callee == "print" {
                    said = said.with_help(
                        "`print` is a function of `std::io`: \
                         `use std::io;` and `io::print(\"...\")`",
                    );
                } else if callee == "bytes" {
                    said = said.with_help("write `Resource::bytes(...)`");
                }
                self.sink.push(said);
            }
            return None;
        };
        if !explicit.is_empty() {
            self.type_arity(callee, 0, explicit, span, false);
            for a in args {
                self.expr(a, None);
            }
            return None;
        }
        let arity = params.len();
        if args.len() != arity {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{callee}`: \
                    expected {arity}, passed {}",
                    args.len()
                ),
                span,
            );
        }
        let wanted = params
            .iter()
            .map(Some)
            .chain(std::iter::repeat(None));
        for (a, want) in args.iter().zip(wanted) {
            let got = self.arg_expr(a, want);
            if let (Some(want), Some(actual)) = (want, &got) {
                if !self.takes(actual, want, a.id, a.span)
                    && !self.static_view(a, actual, want)
                {
                    let said = Diagnostic::error(
                        codes::E4001,
                        format!(
                            "argument of type `{}`, but `{}` \
                                is needed",
                            actual.name(),
                            want.name()
                        ),
                        a.span,
                    )
                    .with_note(format!(
                        "`{callee}` takes `{}`",
                        want.name()
                    ));
                    if let Some(said) =
                        self.mismatch(said, a, actual, want)
                    {
                        self.sink.push(said);
                    }
                }
            }
        }
        if let Some(p) = primitive(callee) {
            for &why in p.reasons {
                self.notes.sites.note(span, why);
            }
        }
        self.builtin_result(callee)
    }

    /// Returns the result type of calling a primitive.
    pub(crate) fn builtin_result(&mut self, callee: &str) -> Option<Ty> {
        if let Some(p) = primitive(callee) {
            return Some((p.result)());
        }
        Some(Ty::Unit)
    }
}
