use super::*;

/// Reports whether a receiver path reads through a pointer dereference.
fn behind_pointer(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unary { op: UnOp::Deref, .. } => true,
        ExprKind::Member { base, .. } | ExprKind::Index { base, .. } => {
            behind_pointer(base)
        }
        _ => false,
    }
}

impl<'a> Checker<'a> {
    /// Checks a struct literal such as `Point { x = 1, y = 2 }`.
    /// Every field without a declared default must be explicitly supplied.
    pub(crate) fn struct_lit(
        &mut self,
        name: &str,
        explicit: &[TypeExpr],
        written: &[(String, Span, Expr)],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        self.note_unset(written, name);
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("unknown type `{name}`"),
                span,
            );
            for (_, _, value) in written {
                self.expr(value, None);
            }
            return None;
        };
        let answer = std::mem::take(&mut self.answering)
            && self.making.as_deref() == Some(name);
        if info.make.is_some() && !answer {
            self.sink.push(
                Diagnostic::error(
                    codes::E4034,
                    format!(
                        "`{name}` has a constructor: it is not built \
                             with a literal"
                    ),
                    span,
                )
                .with_note(format!(
                    "it is built with a call: `{name}(...)`"
                )),
            );
            return None;
        }
        let own = info.generics.clone();
        if !explicit.is_empty() && explicit.len() != own.len() {
            self.type_arity(name, own.len(), explicit, span, false);
            for (_, _, value) in written {
                self.expr(value, None);
            }
            return None;
        }
        let from_place = if explicit.is_empty() {
            let place = expected.map(|t| match t {
                Ty::Optional(inner, _) => inner.as_ref(),
                other => other,
            });
            match place {
                Some(Ty::Data(want, args))
                    if want == name && args.len() == own.len() =>
                {
                    Some(args.clone())
                }
                _ => None,
            }
        } else {
            None
        };
        let declared: Vec<(String, Ty)> = info
            .fields
            .iter()
            .map(|(n, t, _)| (n.clone(), t.clone()))
            .collect();
        let optional = info.defaults.clone();
        let mut bound: HashMap<String, Ty> = HashMap::new();
        let mut said: Vec<usize> = Vec::new();
        if !explicit.is_empty() {
            if !self.explicit_bound(explicit, &own, &mut bound) {
                for (_, _, value) in written {
                    self.expr(value, None);
                }
                return None;
            }
        } else if let Some(args) = &from_place {
            for (g, a) in own.iter().zip(args.iter()) {
                bound.insert(g.clone(), a.clone());
            }
        } else if !own.is_empty() {
            for (i, (field, at, value)) in written.iter().enumerate() {
                let Some((_, want)) =
                    declared.iter().find(|(n, _)| n == field)
                else {
                    continue;
                };
                let before = self.sink.error_count();
                if let Some(actual) = self.expr(value, None) {
                    self.bind_vars(want, &actual, &mut bound, *at);
                }
                if self.sink.error_count() > before {
                    said.push(i);
                }
            }
        }
        let declared: Vec<(String, Ty)> = declared
            .iter()
            .map(|(n, t)| (n.clone(), Self::substitute(t, &bound)))
            .collect();

        let mut seen: Vec<&str> = Vec::new();
        for (i, (field, field_span, value)) in
            written.iter().enumerate()
        {
            match declared.iter().find(|(n, _)| n == field) {
                Some((_, want)) => {
                    if seen.contains(&field.as_str()) {
                        self.sink.error(
                            codes::E4014,
                            format!("field `{field}` is named twice"),
                            *field_span,
                        );
                    }
                    seen.push(field);
                    if said.contains(&i) {
                        continue;
                    }
                    if let Some(actual) =
                        self.expr(value, Some(want))
                    {
                        if !self.takes(&actual, want, value.id, value.span) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "field `{field}` of type \
                                             `{}` is assigned `{}`",
                                        want.name(),
                                        actual.name()
                                    ),
                                    value.span,
                                )
                                .with_note(
                                    "the language has no implicit \
                                            conversions",
                                ),
                            );
                        }
                    }
                }
                None if info.refused.contains(field) => {
                    self.expr(value, None);
                }
                None => {
                    self.sink.error(
                        codes::E4010,
                        format!("`{name}` has no field `{field}`"),
                        *field_span,
                    );
                    self.expr(value, None);
                }
            }
        }

        let missing: Vec<&str> = declared
            .iter()
            .map(|(n, _)| n.as_str())
            .filter(|n| {
                !seen.contains(n) && !optional.iter().any(|d| d == n)
            })
            .collect();
        if !missing.is_empty() {
            let mut said = Diagnostic::error(
                codes::E4013,
                format!("unnamed fields: {}", missing.join(", ")),
                span,
            )
            .with_note("every field without a default must be named");
            if let Some(help) = absent_help(&declared, &missing) {
                said = said.with_help(help);
            }
            self.sink.push(said);
        }
        let args: Vec<Ty> = own
            .iter()
            .map(|g| {
                bound.get(g).cloned().unwrap_or(Ty::Var(g.clone()))
            })
            .collect();
        if let Some(g) = own.iter().find(|g| !bound.contains_key(*g)) {
            if said.is_empty() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4004,
                        format!("nothing to infer `{g}` from"),
                        span,
                    )
                    .with_note(
                        "declare the type or name a field that shows \
                         it",
                    ),
                );
            }
            return None;
        }
        Some(Ty::Data(name.to_string(), args))
    }

    /// Looks up a field type on a base type; returns `None` if no such field exists.
    pub(crate) fn field_ty(
        &mut self,
        base: &Ty,
        name: &str,
        span: Span,
    ) -> Option<(Ty, bool)> {
        let base = base.behind();
        if let Ty::Cell(cell) | Ty::Addr(cell) = base {
            self.sink.push(
                Diagnostic::error(
                    codes::E5013,
                    format!("field `{name}` lives inside `{cell}`"),
                    span,
                )
                .with_note(
                    "from outside, a cell is spoken to with a \
                    message",
                ),
            );
            return None;
        }
        if matches!(base, Ty::Span(_) | Ty::MutSpan(_)) {
            if name == "len" {
                return Some((Ty::Int(IntWidth::signed(64)), false));
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4010,
                    format!("`{}` has no field `{name}`", base.name()),
                    span,
                )
                .with_note("there is one: `len`"),
            );
            return None;
        }
        let Ty::Data(type_name, args) = base else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4010,
                    format!("`{}` has no fields", base.name()),
                    span,
                )
                .with_note("fields exist on `struct` and `entity`"),
            );
            return None;
        };
        let info = self.types.get(type_name)?;
        let bound = bind_of(&info.generics, args);
        match info.fields.iter().find(|(n, _, _)| n == name) {
            Some((_, t, is_mut)) => {
                Some((Self::substitute(t, &bound), *is_mut))
            }
            None if info.refused.iter().any(|n| n == name) => None,
            None => {
                let all: Vec<&str> = info
                    .fields
                    .iter()
                    .map(|(n, _, _)| n.as_str())
                    .collect();
                self.sink.push(
                    Diagnostic::error(
                        codes::E4010,
                        format!("`{type_name}` has no field `{name}`"),
                        span,
                    )
                    .with_note(format!("one of: {}", all.join(", "))),
                );
                None
            }
        }
    }
}

impl<'a> Checker<'a> {
    /// Walks an assignment target path and returns the destination type.
    ///
    /// Write permission (`mut`) is checked at every step of the path, including
    /// references: Fortis has no borrow checker, so `mut` is the explicit marker
    /// showing that mutation happens through a binding.
    pub(crate) fn walk_path(
        &mut self,
        mut current: Ty,
        path: &[Step],
        root_id: NodeId,
        root_span: Span,
        root_ty: Ty,
        ends: &[Span],
    ) -> Option<Ty> {
        self.typed.insert(root_id, root_ty);
        for (i, step) in path.iter().enumerate() {
            let end = ends.get(i).copied().unwrap_or_else(|| step.span());
            let (field, span) = match step {
                Step::Index(at) => {
                    let list = matches!(current, Ty::List(_));
                    let map_key = matches!(current, Ty::Map(_, _, _));
                    current =
                        self.item_at(&current, at, at.span, false)?;
                    let prefix = root_span.to(end);
                    if list {
                        self.panics.push(at.span);
                        self.question_panics.push(at.span);
                        self.notes
                            .sites
                            .note(prefix, Reason::IndexOutOfBounds);
                    }
                    if map_key {
                        self.notes
                            .sites
                            .note(prefix, Reason::KeyNotFound);
                    }
                    continue;
                }
                Step::Field(field, span) => (field, span),
            };
            let (ty, field_mut) =
                self.field_ty(&current, field, *span)?;
            if !field_mut {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "field `{field}` cannot be written: \
                                 declared without `mut`"
                        ),
                        *span,
                    )
                    .with_note(
                        "if it must change, write `as mut` on the \
                                field",
                    ),
                );
            }
            current = ty;
        }
        Some(current)
    }
}

impl<'a> Checker<'a> {
    /// Checks `::` vs `.` access: variants use `::` and fields use `.`.
    /// `Color.Red` reports `E2015` with a hint and continues as `Color::Red`;
    /// `p::x` is rejected because `::` is not valid on values.
    pub(crate) fn variant_path(
        &mut self,
        base: &Expr,
        name: &str,
        at: Span,
        path: bool,
    ) -> Option<()> {
        let ExprKind::Name(head) = &base.kind else {
            return Some(());
        };
        let variant = self.lookup(head).is_none()
            && self
                .enums
                .get(head)
                .is_some_and(|vs| vs.iter().any(|v| v == name));
        if !path && variant {
            self.sink.push(
                Diagnostic::error(
                    codes::E2015,
                    format!("`{head}.{name}` was removed"),
                    at,
                )
                .with_label("this form is not in the language")
                .with_note(format!(
                    "a variant is named with `::`: `{head}::{name}`"
                )),
            );
        }
        if path && !self.enums.contains_key(head) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("`{head}::{name}` names no variant"),
                    at,
                )
                .with_note(
                    "`::` names a variant of an enum or a function of \
                     a module; a field is read with a dot"
                        .to_string(),
                ),
            );
            return None;
        }
        Some(())
    }

    /// Checks dotted member access (enum variant checks and field lookup on values).
    pub(crate) fn member(
        &mut self,
        base: &Expr,
        name: &str,
        span: Span,
        path: bool,
    ) -> Option<Ty> {
        if let ExprKind::Name(head) = &base.kind {
            if self.types.contains_key(head.as_str())
                && self.lookup(head).is_none()
            {
                self.sink.error(
                    codes::E4033,
                    format!("`{head}` is a type, not a value"),
                    base.span,
                );
                return None;
            }
        }
        if let ExprKind::Name(head) = &base.kind
            && (path || self.lookup(head).is_none())
        {
            if let Some(variants) = self.enums.get(head) {
                if variants.iter().any(|v| v == name) {
                    if self.payload(head, name).is_some() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4011,
                                format!("variant `{name}` needs data"),
                                span,
                            )
                            .with_note(
                                format!(
                                    "it is built with named fields: \
                                 `{head}::{name} {{ ... }}`"
                                ),
                            ),
                        );
                        return None;
                    }
                    return Some(Ty::Enum(head.clone()));
                }
                self.sink.push(
                    Diagnostic::error(
                        codes::E4011,
                        format!("`{head}` has no variant `{name}`"),
                        span,
                    )
                    .with_note(format!(
                        "one of: {}",
                        variants.join(", ")
                    )),
                );
                return None;
            }
        }
        let t = self.expr(base, None)?;
        if let Ty::Optional(_, faults) = t.behind()
            && faults.has_named()
        {
            let label = place_words(base);
            self.refuse_named_step(
                t.behind(),
                name,
                span,
                label.as_deref(),
            );
            return None;
        }
        self.field_ty(&t, name, span).map(|(ty, _)| ty)
    }

    /// Returns `C` or `~C` depending on whether type `name`'s constructor can fail.
    pub(crate) fn maybe_built(&self, name: &str, built: Ty) -> Ty {
        let leaves = self
            .types
            .get(name)
            .is_some_and(|t| t.make_leaves);
        if leaves {
            Ty::optional(built)
        } else {
            built
        }
    }

    /// Inserts a binding into the innermost scope without duplicate checks.

    pub(crate) fn bind_here(&mut self, name: &str, ty: Ty, kind: BindKind) {
        self.scopes.last_mut().expect("scope exists").insert(
            name.to_string(),
            Binding {
                ty,
                is_mut: false,
                kind,
                fault_arm: None,
            },
        );
    }

    /// Checks an `if` branch or loop body inside a fresh lexical scope.
    pub(crate) fn branch(&mut self, statements: &[Stmt]) {
        self.scopes.push(HashMap::new());
        for s in statements {
            self.statement(s);
        }
        self.scopes.pop();
    }
}

impl<'a> Checker<'a> {
    /// Checks constructor invocation syntax such as `User(1, "alice")`.
    pub(crate) fn build(
        &mut self,
        expr_id: NodeId,
        name: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let area = self
            .types
            .get(name)
            .is_some_and(|t| t.kind == TypeKind::Cell);
        if area {
            self.sink.push(
                Diagnostic::error(
                    codes::E6016,
                    format!(
                        "`{name}` is a cell: it is not built with a \
                             call"
                    ),
                    span,
                )
                .with_note("a cell is created with `create`"),
            );
            for a in args {
                self.expr(a, None);
            }
            return Some(Ty::Cell(name.to_string()));
        }
        let Some(params) =
            self.types.get(name).and_then(|t| t.make.clone())
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("`{name}` has no constructor"),
                    span,
                )
                .with_note(
                    "a value is built with a literal: `Name { field \
                                = value }`",
                ),
            );
            for a in args {
                self.expr(a, None);
            }
            return if explicit.is_empty() {
                Some(Ty::Data(name.to_string(), Vec::new()))
            } else {
                None
            };
        };
        let own = self
            .types
            .get(name)
            .map(|t| t.generics.clone())
            .unwrap_or_default();
        if !explicit.is_empty() && explicit.len() != own.len() {
            self.type_arity(name, own.len(), explicit, span, false);
            for a in args {
                self.expr(a, None);
            }
            return None;
        }
        let mut bound: HashMap<String, Ty> = HashMap::new();
        let mut said: Vec<usize> = Vec::new();
        if !own.is_empty() {
            if explicit.is_empty() {
                said = self.bind_args(args, &params, &mut bound);
                let place = expected.map(|t| match t {
                    Ty::Optional(inner, _) => inner.behind(),
                    other => other.behind(),
                });
                if let Some(Ty::Data(found, args)) = place
                    && found == name
                    && args.len() == own.len()
                {
                    for (g, a) in own.iter().zip(args.iter()) {
                        if !bound.contains_key(g) {
                            bound.insert(g.clone(), a.clone());
                        }
                    }
                }
                let unbound = own.iter().find(|g| !bound.contains_key(*g));
                if let Some(g) = unbound.filter(|_| said.is_empty()) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4004,
                            format!("nothing to infer `{g}` from"),
                            span,
                        )
                        .with_note(
                            "a type parameter is inferred from the \
                                construction arguments",
                        ),
                    );
                }
            } else if !self.explicit_bound(explicit, &own, &mut bound)
            {
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
        }
        let params: Vec<Ty> = params
            .iter()
            .map(|t| Self::substitute(t, &bound))
            .collect();
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments to build `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        for (i, (a, want)) in
            args.iter().zip(params.iter()).enumerate()
        {
            if !said.contains(&i) {
                self.arguments(
                    std::slice::from_ref(a),
                    std::slice::from_ref(want),
                );
            }
        }
        let unbound = own.iter().any(|g| !bound.contains_key(g));
        if !said.is_empty() || unbound {
            return None;
        }
        if !own.is_empty() {
            let got = own
                .iter()
                .map(|g| (g.clone(), bound[g].clone()))
                .collect();
            self.notes.instances.insert(expr_id, (name.to_string(), got));
        }
        let args: Vec<Ty> = own
            .iter()
            .map(|g| {
                bound.get(g).cloned().unwrap_or(Ty::Var(g.clone()))
            })
            .collect();
        let built = Ty::Data(name.to_string(), args);
        Some(self.maybe_built(name, built))
    }

    /// Checks optional-chaining access (`x?.f` and `x?.m(...)`).
    ///
    /// Fields and methods are checked on the unwrapped value bound immutably (no
    /// mutation through `?.`). Results are wrapped in `~`, without double-wrapping
    /// fields that are already `~V` so `node?.next?.next` works naturally.
    pub(crate) fn maybe(
        &mut self,
        base: &Expr,
        name: &str,
        name_span: Span,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        if self.taken_behind(&owner, base) {
            return None;
        }
        let Ty::Optional(inner, faults) = &owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    format!(
                        "`?.` asks a `~T`, but this is `{}`",
                        owner.name()
                    ),
                    base.span,
                )
                .with_note("an ordinary value is read with `.`"),
            );
            return None;
        };
        if faults.has_named() {
            self.refuse_named_channel(&owner, "?.", name_span);
            return None;
        }
        const HIDDEN: &str = "?";
        let receiver = Expr::new(
            ExprKind::Name(HIDDEN.to_string()),
            Span::new(
                base.span.file,
                base.span.end,
                base.span.end,
            ),
        );
        self.scopes.push(HashMap::from([(
            HIDDEN.to_string(),
            Binding {
                ty: (**inner).clone(),
                is_mut: false,
                kind: BindKind::Other,
                fault_arm: None,
            },
        )]));
        let got = self.member(&receiver, name, name_span, false);
        self.scopes.pop();
        let got = got?;
        if let Ty::Optional(_, faults) = &got
            && faults.has_named()
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4006,
                    format!(
                        "`?.` reads `{}`, and a named fault cannot \
                         leave a step",
                        got.name()
                    ),
                    name_span,
                )
                .with_label("this step keeps only an unnamed absence")
                .with_help(
                    "handle the field's fault with `match` or \
                     `.or(...)` first",
                ),
            );
        }
        Some(match got {
            got @ (Ty::Optional(..) | Ty::Unit) => got,
            other => Ty::optional(other),
        })
    }

    /// Checks a method call such as `u.rename("alice")`.
    /// The receiver is checked first because its type determines which method is called.
    pub(crate) fn method_call(
        &mut self,
        expr_id: NodeId,
        base: &Expr,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
        whole: Span,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        let own = matches!(owner.behind(), Ty::Data(n, _)
            if self.types.contains_key(n.as_str()));
        if let Ty::Data(ty, _) = owner.behind()
            && self.types.get(ty)
                .and_then(|info| info.methods.get(name))
                .is_some_and(|method| method.atomic)
        {
            self.notes.sites.note(whole, Reason::CellStopped);
        }
        if own
            && matches!(
                name,
                "len" | "copy" | "ref" | "mut_ref" | "push" | "or"
            )
        {
            self.notes.sites.note(whole, Reason::StackLimitExceeded);
        }
        if let Some(plain) = name.strip_suffix('~') {
            self.undoable_change(expr_id, &owner, base, plain, span);
            let got =
                self.method_on(&owner, base, plain, span, args, expected);
            self.method_instance(expr_id, &owner, plain);
            return got;
        }
        self.plain_change(&owner, base, name, span);
        let got =
            self.method_on(&owner, base, name, span, args, expected);
        self.method_instance(expr_id, &owner, name);
        got
    }

    /// Checks reversible collection mutations (`xs.push~(a)`, `m.put~(k, v)`).
    ///
    /// The compiler can roll back `push~` (truncating the list) and `put~` (restoring
    /// the previous value for the key) on empty return from a `~T` function.
    pub(crate) fn undoable_change(
        &mut self,
        expr_id: NodeId,
        owner: &Ty,
        base: &Expr,
        plain: &str,
        span: Span,
    ) {
        let known = matches!(
            (owner.behind(), plain),
            (Ty::List(_), "push") | (Ty::Map(_, _, _), "put")
        );
        if !known {
            self.sink.push(
                Diagnostic::error(
                    codes::E5027,
                    format!("`{plain}~` is not a change the compiler \
                             can undo"),
                    span,
                )
                .with_note(
                    "the compiler undoes `push~` on a list and `put~` on \
                     a map",
                ),
            );
            return;
        }
        if !matches!(self.result, Some(Ty::Optional(..))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5026,
                    format!(
                        "`{plain}~` is undone on an absence, but the \
                         function has no `~` answer"
                    ),
                    span,
                )
                .with_help(format!(
                    "give the function a `~T` answer, or write \
                     `{plain}`"
                )),
            );
        }
        if plain == "put" && self.loops > 0 {
            self.sink.push(
                Diagnostic::error(
                    codes::E5025,
                    "`put~` inside a loop: each write would need its own \
                     old value",
                    span,
                )
                .with_help(
                    "put the loop into its own function with a `~` \
                     answer, or write the map after the last step that \
                     may be absent",
                ),
            );
        }
        if let Some(place) = self.method_place(base) {
            let place = self.canonical_place(&place);
            if !self.undoable.iter().any(|(p, _)| *p == place) {
                self.undoable.push((place, span));
            }
        }
        if plain == "put"
            && let Ty::Map(_, value, _) = owner.behind()
        {
            self.notes
                .undo_old
                .insert(expr_id, Ty::optional(value.clone()));
        }
    }

    /// Rejects non-reversible mutation of a place after a reversible one, because
    /// rollback on empty return would also undo the unannotated change.
    pub(crate) fn plain_change(
        &mut self,
        owner: &Ty,
        base: &Expr,
        name: &str,
        span: Span,
    ) {
        if self.undoable.is_empty() {
            return;
        }
        let writes = match owner.behind() {
            Ty::List(_) => matches!(name, "push" | "pop"),
            Ty::Map(_, _, _) => matches!(name, "put" | "remove"),
            Ty::Data(t, _) => self
                .types
                .get(t)
                .and_then(|i| i.methods.get(name))
                .is_some_and(|m| m.writes),
            _ => false,
        };
        if !writes {
            return;
        }
        let Some(place) = self.method_place(base) else {
            return;
        };
        self.changed_after_undoable(&place, span);
    }

    /// Flags passing a reversibly mutated place as `MutRef` to a call, because the
    /// callee could mutate it without `~` and rollback would erase those changes.
    pub(crate) fn passed_for_change(&mut self, e: &Expr) {
        if self.undoable.is_empty() {
            return;
        }
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return;
        };
        let Some(sig) = self.functions.get(callee.as_str()) else {
            return;
        };
        let params = sig.params.clone();
        for (a, p) in args.iter().zip(params) {
            if !matches!(p, Ty::MutRef(_) | Ty::MutPtr(_)) {
                continue;
            }
            if let Some(place) = place_words(a) {
                self.changed_after_undoable(&place, a.span);
            }
        }
    }

    /// Returns the canonical place string for a method receiver (`(*p)` resolves to
    /// the same place as `p`); other expressions use `place_words`.
    pub(crate) fn method_place(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => self.method_place(value),
            _ => place_words(e),
        }
    }

    /// Resolves a place through `mut_aliases`, repeatedly replacing its root segment
    /// up to a fixed step limit to guard against alias cycles.
    pub(crate) fn canonical_place(&self, place: &str) -> String {
        let mut cur = place.to_string();
        for _ in 0..16 {
            let head = cur.split('.').next().unwrap_or("").to_string();
            let Some(next) = self.mut_aliases.get(&head) else {
                break;
            };
            let next = format!("{next}{}", &cur[head.len()..]);
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }

    /// Extracts the aliased place from an initializer (`log.mut_ref()`, `&mut log`,
    /// `view`). Returns `None` for other expressions.
    pub(crate) fn mut_alias(&self, value: &Expr, declared: &Ty) -> Option<String> {
        match &value.kind {
            ExprKind::MethodCall {
                base, name, args, ..
            } if args.is_empty() && name == "mut_ref" => {
                let place = self.method_place(base)?;
                Some(self.canonical_place(&place))
            }
            ExprKind::Unary {
                op: UnOp::AddrMut,
                value,
            } => {
                let place = self.method_place(value)?;
                Some(self.canonical_place(&place))
            }
            ExprKind::Name(_)
            | ExprKind::Unary {
                op: UnOp::Deref, ..
            } if matches!(declared, Ty::MutRef(_) | Ty::MutPtr(_)) => {
                let place = self.method_place(value)?;
                Some(self.canonical_place(&place))
            }
            _ => None,
        }
    }

    pub(crate) fn changed_after_undoable(&mut self, place: &str, span: Span) {
        let place = &self.canonical_place(place);
        let hit = self.undoable.iter().find(|(p, _)| {
            p == place
                || place.starts_with(&format!("{p}."))
                || p.starts_with(&format!("{place}."))
        });
        let Some((undone, at)) = hit.cloned() else {
            return;
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5024,
                format!(
                    "`{undone}` changes without `~` after an undoable \
                     change"
                ),
                span,
            )
            .with_place(at, "undone on an absence from here on")
            .with_note("on an absence this change would be undone too")
            .with_help(
                "make it undoable as well, or make it before the \
                 first undoable change",
            ),
        );
    }

    /// Records generic type bindings for a method call on an instantiated generic
    /// type such as `Holder<int>`, taken directly from the receiver.
    pub(crate) fn method_instance(&mut self, expr_id: NodeId, owner: &Ty, name: &str) {
        let owner = match owner {
            Ty::Ref(t) | Ty::MutRef(t) => t.as_ref(),
            t => t,
        };
        let Ty::Data(type_name, args) = owner else {
            return;
        };
        let Some(info) = self.types.get(type_name) else {
            return;
        };
        if args.is_empty() || !info.methods.contains_key(name) {
            return;
        }
        let got = info.generics.iter().cloned().zip(args.clone());
        self.notes
            .instances
            .insert(expr_id, (format!("{type_name}.{name}"), got.collect()));
    }

    /// Checks whether `ty` satisfies the `copyable` capability: flat layout, or
    /// declared `<T: copyable>` for a type parameter.
    pub(crate) fn copyable(&self, ty: &Ty) -> bool {
        capabilities::has_capability(
            ty,
            Capability::Copyable,
            &cap_env(&self.caps),
            &self.tables(),
        )
    }

    /// Returns the name of the first type parameter lacking `copyable`, if any.
    pub(crate) fn missing_copyable(&self, ty: &Ty) -> Option<String> {
        capabilities::missing(
            ty,
            Capability::Copyable,
            &cap_env(&self.caps),
            &self.tables(),
        )
    }

    /// Reports a rejected `.copy()` call: suggests adding `: copyable` for type
    /// parameters, or explains the non-inline storage otherwise.
    pub(crate) fn refuse_copy(&mut self, copy: &Ty, owner: &Ty, span: Span) {
        let Some(name) = self.missing_copyable(copy) else {
            self.deep_copy_refused(owner, span);
            return;
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5016,
                format!(
                    "`{}` is copied in one word, and `{name}` is not \
                     copyable",
                    copy.name()
                ),
                span,
            )
            .with_note(format!(
                "declare the parameter as `<{name}: copyable>`"
            )),
        );
    }

    pub(crate) fn deep_copy_refused(&mut self, owner: &Ty, span: Span) {
        if reaches(owner, self.types, self.payloads, &|t| {
            matches!(t, Ty::Data(n, _) if self.types.get(n)
                .is_some_and(|i| i.kind == TypeKind::Entity))
        }) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    format!(
                        "`{}` holds an object: an object has no copy",
                        owner.name()
                    ),
                    span,
                )
                .with_help(
                    "build a new object with its constructor, or look \
                     through a reference",
                ),
            );
            return;
        }
        let ring = Checker::ring_in(
            owner,
            self.types,
            self.payloads,
            &mut Vec::new(),
        );
        if let Some(ring) = ring {
            let said = if owner.name() == ring {
                format!("`{ring}` holds a `{ring}` inside")
            } else {
                format!(
                    "`{}` holds `{ring}`, and `{ring}` holds a \
                     `{ring}` inside",
                    owner.name()
                )
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    format!("{said}: one word would copy every link"),
                    span,
                )
                .with_help(
                    "look at it through a reference, or build a new \
                     value from its parts",
                ),
            );
            return;
        }
        let closure = reaches(owner, self.types, self.payloads, &|t| {
            matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
        });
        self.sink.push(
            Diagnostic::error(
                codes::E5016,
                format!(
                    "`{}` holds storage of its own: one word would \
                     copy all of it",
                    owner.name()
                ),
                span,
            )
            .with_help(if closure {
                "walk the container and rebuild it; a closure with \
                 captures has no `.copy()`"
            } else {
                "copy the inner strings, lists and maps by name, \
                 each with its own `.copy()`"
            }),
        );
    }

    /// Returns whether a value is completely inline, with no separate heap storage
    /// (strings, lists, maps, or entities) inside.
    ///
    /// `.copy()` copies only inline values; deep copies would hide unbounded work
    /// and shallow copies would alias owned storage. Nested heap values must be
    /// copied explicitly piece by piece.
    pub(crate) fn inline(&self, ty: &Ty, seen: &mut Vec<String>) -> bool {
        match ty {
            Ty::Fn(sig) => sig.has("no_capture"),
            Ty::Str | Ty::List(_) | Ty::Map(_, _, _) | Ty::Var(_) => false,
            Ty::Arena | Ty::Span(_) | Ty::MutSpan(_) | Ty::Cell(_) => {
                false
            }
            Ty::Optional(inner, faults) => {
                self.inline(inner, seen)
                    && faults.types().all(|t| self.inline(t, seen))
            }
            Ty::Data(name, args) => {
                let Some(t) = self.types.get(name) else {
                    return false;
                };
                if t.kind == TypeKind::Entity {
                    return false;
                }
                if t.kind != TypeKind::Struct {
                    return true;
                }
                let whole = ty.name();
                if seen.contains(&whole) {
                    return false;
                }
                seen.push(whole);
                let bound = bind_of(&t.generics, args);
                let all = t.fields.iter().all(|(_, f, _)| {
                    self.inline(&Checker::substitute(f, &bound), seen)
                });
                seen.pop();
                all
            }
            Ty::Enum(name) => {
                if seen.contains(name) {
                    return false;
                }
                seen.push(name.clone());
                let head = format!("{name}.");
                let fields: Vec<Ty> = self
                    .payloads
                    .iter()
                    .filter(|(k, _)| k.starts_with(&head))
                    .flat_map(|(_, v)| {
                        v.iter().map(|(_, t)| t.clone())
                    })
                    .collect();
                let all = fields.iter().all(|f| self.inline(f, seen));
                seen.pop();
                all
            }
            _ => true,
        }
    }

    /// Finds a self-referential type inside `ty` (such as `next as ~Node` or
    /// `kids as List<Tree>`), returning the name of the recursive type.
    pub(crate) fn ring_in(
        ty: &Ty,
        types: &HashMap<String, TypeInfo>,
        payloads: &HashMap<String, Vec<(String, Ty)>>,
        seen: &mut Vec<String>,
    ) -> Option<String> {
        let (name, fields): (String, Vec<Ty>) = match ty {
            Ty::Optional(t, faults) => {
                return std::iter::once(&**t)
                    .chain(faults.types())
                    .find_map(|t| Checker::ring_in(t, types, payloads, seen));
            }
            Ty::List(t) => {
                return Checker::ring_in(t, types, payloads, seen);
            }
            Ty::Map(k, v, _) => {
                return Checker::ring_in(k, types, payloads, seen)
                    .or_else(|| {
                        Checker::ring_in(v, types, payloads, seen)
                    });
            }
            Ty::Data(name, args) => {
                let t = types.get(name)?;
                if t.kind != TypeKind::Struct {
                    return None;
                }
                let bound = bind_of(&t.generics, args);
                let fields = t
                    .fields
                    .iter()
                    .map(|(_, f, _)| Checker::substitute(f, &bound))
                    .collect();
                (name.clone(), fields)
            }
            Ty::Enum(name) => {
                let head = format!("{name}.");
                let fields = payloads
                    .iter()
                    .filter(|(k, _)| k.starts_with(&head))
                    .flat_map(|(_, v)| {
                        v.iter().map(|(_, t)| t.clone())
                    })
                    .collect();
                (name.clone(), fields)
            }
            _ => return None,
        };
        if seen.contains(&name) {
            return Some(name);
        }
        seen.push(name);
        let found = fields
            .iter()
            .find_map(|f| Checker::ring_in(f, types, payloads, seen));
        seen.pop();
        found
    }

    /// Returns whether a value type supports `.copy()`. Entities and cells do not
    /// have value copies; new instances are created through constructors.
    pub(crate) fn has_copy(&self, owner: &Ty) -> bool {
        match owner {
            Ty::Str | Ty::Fn(_) => true,
            Ty::Data(name, _) => self.types.get(name).is_some_and(|t| {
                t.kind == TypeKind::Struct
                    && !t.methods.contains_key("copy")
            }),
            Ty::Enum(_) => true,
            Ty::Optional(inner, _) => {
                !matches!(
                    **inner,
                    Ty::Data(_, _)
                        | Ty::Cell(_)
                        | Ty::Ptr(_)
                        | Ty::MutPtr(_)
                ) || self.has_copy(inner)
            }
            _ => false,
        }
    }

    /// Adjusts a collection query result when accessed through a view.
    ///
    /// Heap-backed elements return `~Ref<V>` instead of silently copying or moving
    /// out of the owner (callers use `.copy()` if they need an owned copy). Inline
    /// scalars such as `int` and `bool` are returned directly as `~V`.
    pub(crate) fn viewed_answer(&self, through: bool, item: &Ty, got: Ty) -> Ty {
        if !through || self.inline(item, &mut Vec::new()) {
            return got;
        }
        Ty::optional(Ty::Ref(Box::new(item.clone())))
    }

    /// Checks a method call on a receiver whose type is already known.
    pub(crate) fn method_on(
        &mut self,
        owner: &Ty,
        base: &Expr,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if matches!(name, "ref" | "mut_ref") && args.is_empty() {
            self.ref_outside(name, span);
            return None;
        }
        let readonly = matches!(owner, Ty::Ref(_));
        let through = matches!(owner, Ty::Ref(_) | Ty::MutRef(_))
            || behind_pointer(base);
        let owner = owner.behind().clone();
        if name == "copy" && args.is_empty() && self.has_copy(&owner) {
            let own = match &owner {
                Ty::Optional(inner, faults) if faults.is_unnamed_only() => {
                    inner.as_ref()
                }
                other => other,
            };
            if *own != Ty::Str && !self.copyable(&owner) {
                self.refuse_copy(&owner, &owner, span);
                return None;
            }
            return Some(owner);
        }
        if let Ty::Optional(inner, _) = &owner {
            let inner = (**inner).clone();
            return self
                .optional_method(&owner, &inner, name, span, args);
        }
        let own = match &owner {
            Ty::Data(type_name, _) => self
                .types
                .get(type_name)
                .is_some_and(|info| info.methods.contains_key(name)),
            _ => false,
        };
        if !own && matches!(name, "or" | "or_stop" | "with") {
            return self.not_optional(&owner, name, span);
        }
        if let Ty::List(item) = &owner {
            let item = (**item).clone();
            if name == "pop" && readonly {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5015,
                        "what is behind a reference stays with its \
                         owner",
                        base.span,
                    )
                    .with_note(
                        "`pop` moves the last element out of the list",
                    )
                    .with_help(
                        "take the list itself as `mut`, or read it \
                         with `.at(...)`",
                    ),
                );
                return None;
            }
            let got = self.list_method(&item, name, span, args, base)?;
            let query = matches!(name, "first" | "last" | "at");
            if !through
                && query
                && !self.inline(&item, &mut Vec::new())
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5028,
                        format!(
                            "getting `{}` from a list takes the whole \
                             list",
                            item.name()
                        ),
                        span,
                    )
                    .with_label(
                        "this query would copy the element out",
                    )
                    .with_help(
                        "take a view with `.ref()` first and call \
                         the query on it",
                    ),
                );
                return None;
            }
            return Some(self.viewed_answer(through && query, &item, got));
        }
        if let Ty::Map(key, value, kind) = &owner {
            let (key, value) = ((**key).clone(), (**value).clone());
            let kind = *kind;
            let got = self
                .map_method(&key, &value, kind, name, span, args, base)?;
            if !through
                && name == "get"
                && !self.inline(&value, &mut Vec::new())
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5028,
                        format!(
                            "getting `{}` from a map takes the whole \
                             map",
                            value.name()
                        ),
                        span,
                    )
                    .with_label(
                        "this `.get` would move the element out",
                    )
                    .with_help(
                        "take a view with `.ref()` first and call \
                         `.get(...)` on it",
                    ),
                );
                return None;
            }
            let query = name == "get";
            return Some(self.viewed_answer(through && query, &value, got));
        }
        if let Ty::Cell(cell) = &owner {
            if name == "copy" && args.is_empty() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!(
                            "`Cell<{cell}>` cannot be copied: a cell \
                             has one owner"
                        ),
                        span,
                    )
                    .with_note(format!(
                        "take a copyable address with `&c` \
                         (`Addr<{cell}>`)"
                    )),
                );
                return None;
            }
        }
        if let Ty::Cell(cell) | Ty::Addr(cell) = &owner {
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{name}` is a handler of `{cell}`"),
                    span,
                )
                .with_note(
                    "it is not called from outside: it works inside \
                     its cell",
                ),
            );
            return None;
        }
        if matches!(owner, Ty::Arena | Ty::Span(_) | Ty::MutSpan(_)) {
            return self
                .arena_method(&owner, name, span, args, expected);
        }
        if owner.is_number() {
            return self.arith_method(&owner, name, span, args);
        }
        if owner == Ty::Str {
            if name == "len" && args.is_empty() {
                return Some(Ty::Int(IntWidth::signed(64)));
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`string` has no method `{name}`"),
                    span,
                )
                .with_note("there are two: `len()` and `copy()`"),
            );
            return None;
        }
        let Ty::Data(type_name, type_args) = &owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`{}` has no methods", owner.name()),
                    span,
                )
                .with_note(
                    "methods exist on lists, maps, `struct` and \
`entity`",
                ),
            );
            return None;
        };
        let Some(info) = self.types.get(type_name) else {
            return None;
        };
        let Some(sig) = info.methods.get(name) else {
            let mut all: Vec<&str> =
                info.methods.keys().map(|k| k.as_str()).collect();
            all.sort_unstable();
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`{type_name}` has no method `{name}`"),
                    span,
                )
                .with_note(if all.is_empty() {
                    "it has no methods at all".to_string()
                } else {
                    format!("one of: {}", all.join(", "))
                }),
            );
            return None;
        };
        let bound = bind_of(&info.generics, type_args);
        let params: Vec<Ty> = sig
            .params
            .iter()
            .map(|t| Self::substitute(t, &bound))
            .collect();
        let result =
            sig.result.as_ref().map(|t| Self::substitute(t, &bound));
        let writes = sig.writes;

        if writes && !self.writable(base) {
            let mut root = base;
            while let ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } = &root.kind
            {
                root = base;
            }
            let whom = match &root.kind {
                ExprKind::Name(n) => format!("`{n}`"),
                ExprKind::Call { .. }
                | ExprKind::MethodCall { .. } => {
                    "a call result".to_string()
                }
                _ => "the receiver".to_string(),
            };
            let (why, note) = self.not_writable(base);
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes its receiver, but {whom} \
                         {why}"
                    ),
                    base.span,
                )
                .with_note(note),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        self.arguments(args, &params);
        Some(result.unwrap_or(Ty::Unit))
    }

    /// Checks call arguments against declared parameter types.
    /// Shared by functions, constructors, and methods.
    pub(crate) fn arguments(&mut self, args: &[Expr], params: &[Ty]) {
        self.arguments_by(args, params, false);
    }

    /// Checks arguments that a method only reads. Accepts a reference to the target
    /// type as well, allowing values like borrowed map keys to be queried without copying.
    pub(crate) fn read_arguments(&mut self, args: &[Expr], params: &[Ty]) {
        self.arguments_by(args, params, true);
    }

    pub(crate) fn arguments_by(
        &mut self,
        args: &[Expr],
        params: &[Ty],
        reads: bool,
    ) {
        for (a, want) in args.iter().zip(params.iter()) {
            if let Some(actual) = self.expr(a, Some(want)) {
                let actual = if reads {
                    actual.behind().clone()
                } else {
                    actual
                };
                if !self.takes(&actual, want, a.id, a.span) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "argument of type `{}`, but `{}` is \
                                    needed",
                                actual.name(),
                                want.name()
                            ),
                            a.span,
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        ),
                    );
                }
            }
        }
    }

    /// Returns whether an expression denotes a writable place (variable or field path).
    /// Computed values have no storage cell and cannot be assigned to.
    pub(crate) fn writable(&mut self, place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Index { base, .. } => self.writable(base),
            ExprKind::Name(name) => self.lookup(name).is_some_and(|b| {
                matches!(b.ty, Ty::MutRef(_) | Ty::MutSpan(_))
                    || b.is_mut
                        && !matches!(b.ty, Ty::Ref(_) | Ty::Span(_))
            }),
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let ty = self
                    .typed
                    .get(value.id)
                    .cloned()
                    .or_else(|| self.expr(value, None));
                matches!(ty, Some(Ty::MutPtr(_)))
            }
            ExprKind::Member { base, name, .. } => {
                if !self.writable(base) {
                    return false;
                }
                let Some(owner) = self
                    .typed
                    .get(base.id)
                    .cloned()
                    .or_else(|| self.expr(base, None))
                else {
                    return false;
                };
                let Ty::Data(type_name, _) = owner.behind().clone()
                else {
                    return false;
                };
                self.types
                    .get(&type_name)
                    .and_then(|t| {
                        t.fields.iter().find(|(n, _, _)| n == name)
                    })
                    .is_some_and(|(_, _, is_mut)| *is_mut)
            }
            _ => false,
        }
    }

    /// Builds a `Tables` borrow of this checker's declaration maps for type analyses.
    pub(crate) fn tables(&self) -> Tables<'_> {
        Tables {
            enums: self.enums,
            types: self.types,
            payloads: self.payloads,
        }
    }

    /// Rejects types containing capturing functions inside a cell signature or state;
    /// cells may only hold or receive `(no_capture)` functions.
    pub(crate) fn cell_callback_type(&mut self, ty: &Ty, span: Span) -> bool {
        if !reaches_with_growth(ty, self.types, self.payloads, false, false, &mut |t| {
            matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
        }) {
            return true;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E5010,
                format!("`{}` holds a function that may \
                         capture", ty.name()),
                span,
            )
            .with_note("a cell can keep or receive a function with \
                        `(no_capture)`"),
        );
        false
    }

    pub(crate) fn type_body(&mut self, d: &TypeDecl) {
        self.generics =
            d.generics.iter().map(|(g, _)| g.clone()).collect();
        let args: Vec<Ty> =
            self.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let owner = Ty::Data(d.name.clone(), args);

        for m in &d.methods {
            if d.fields.iter().any(|f| f.name == m.name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{}` has a field `{}`",
                            d.name, m.name
                        ),
                        m.name_span,
                    )
                    .with_note(
                        "a method and a field cannot share a name",
                    ),
                );
            }
        }

        if d.kind == TypeKind::Cell {
            let mut written = Vec::new();
            for field in &d.fields {
                if let Some(ty) = resolve_in(
                    &field.ty,
                    self.enums,
                    self.types,
                    &self.generics,
                    &[],
                ) {
                    self.cell_callback_type(&ty, field.ty.span);
                }
            }
            let params =
                d.make.iter().flat_map(|m| m.params.iter()).chain(
                    d.methods.iter().flat_map(|m| m.params.iter()),
                );
            for p in params {
                written.push((&p.ty, p.ty.span));
            }
            for m in &d.methods {
                if let Some(name) = &m.result {
                    written.push((name, name.span));
                }
            }
            for (name, span) in written {
                let generics = self.generics.clone();
                let Some(ty) = resolve_in(
                    name, self.enums, self.types, &generics, &[],
                ) else {
                    continue;
                };
                if holds_ref(&ty) {
                    continue;
                }
                if !self.cell_callback_type(&ty, span) {
                    continue;
                }
                let load = carried(&ty, &self.tables());
                let (message, note) = match &load {
                    Carries::View => (
                        format!(
                            "`{name}` does not cross the cell boundary"
                        ),
                        "a view does not outlive the cell",
                    ),
                    Carries::Unknown(what) => (
                        format!(
                            "the checker does not know type \
                             `{what}`, and it decides what the value \
                             carries"
                        ),
                        "declare the type or write the record \
                            without it",
                    ),
                    _ => continue,
                };
                self.sink.push(
                    Diagnostic::error(codes::E5010, message, span)
                        .with_note(note),
                );
            }
        }

        self.scopes.push(HashMap::new());
        for f in &d.fields {
            let Some(default) = &f.default else {
                continue;
            };
            let Some(want) = resolve_in(
                &f.ty,
                self.enums,
                self.types,
                &self.generics,
                &[],
            ) else {
                continue;
            };
            let leaves = expr_where(default, &mut |e| {
                matches!(e.kind, ExprKind::OrReturn { .. })
                    .then_some(e.span)
            });
            if let Some(at) = leaves {
                let says = "a field default cannot leave \
                            with `.or_return()`";
                let said = Diagnostic::error(codes::E4006, says, at);
                self.sink.push(said.with_note(
                    "replace the absence here: `.or(...)`",
                ));
                continue;
            }
            let Some(actual) = self.expr(default, Some(&want))
            else {
                continue;
            };
            if self.takes(&actual, &want, default.id, default.span) {
                continue;
            }
            let says = format!(
                "field `{}` is declared `{}`, but the default is `{}`",
                f.name,
                want.name(),
                actual.name()
            );
            self.sink.push(
                Diagnostic::error(codes::E4001, says, default.span)
                    .with_note(
                        "the default has the same type as the \
                        field",
                    ),
            );
        }
        self.scopes.pop();

        self.mut_aliases.clear();
        if let Some(m) = &d.make {
            self.make_decl(d, m, &owner);
        }
        for m in &d.methods {
            let here = &self.generics;
            let result = m.result.as_ref().and_then(|name| {
                resolve_in(name, self.enums, self.types, here, &[])
            });
            if m.result.is_some() && result.is_none() {
                if let Some(name) = &m.result {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{name}`"),
                        name.span,
                    );
                }
            }
            let declared = needs_return(result.as_ref());
            if m.atomic && d.kind != TypeKind::Cell {
                self.sink.push(
                    Diagnostic::error(
                        codes::E6006,
                        format!(
                            "a deal belongs to a cell, but `{}` is \
                             `{}`",
                            d.name,
                            d.kind.word()
                        ),
                        m.name_span,
                    )
                    .with_note("declare the type with `cell`"),
                );
            }
            if m.atomic {
                self.no_trace(&m.body.statements);
            }
            self.in_atomic = m.atomic;
            self.with_receiver(
                owner.clone(),
                m.writes,
                &m.params,
                result,
                &m.body.statements,
            );
            self.in_atomic = false;
            if declared && !always_returns(&m.body.statements) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4028,
                        format!(
                            "method `{}` does not return a value on \
                             every path",
                            m.name
                        ),
                        m.name_span,
                    )
                    .with_note(missing_return_note(&m.body.statements)),
                );
            }
        }
    }

    /// Reports an undeclared name (`E3001`), adding a specific hint if `state` is
    /// used inside a constructor where no receiver exists yet.
    pub(crate) fn undeclared(&mut self, name: &str, span: Span) {
        let said = Diagnostic::error(
            codes::E3001,
            format!("name `{name}` is not declared"),
            span,
        );
        self.sink.push(match self.making.is_some() && name == "state" {
            true => said.with_note(
                "in `make` there is no `state` yet: build the value \
                 with a literal, `State { ... }`",
            ),
            false => said,
        });
    }

    /// Checks a `make` constructor: returns its own type or `~` of it, produces a
    /// literal of that type, and has no `state` receiver yet.
    pub(crate) fn make_decl(&mut self, d: &TypeDecl, m: &Make, owner: &Ty) {
        let written = self.make_result(d, m, owner);
        let saved = std::mem::replace(&mut self.result, written);
        let outer = self.making.replace(d.name.clone());
        self.scopes.push(HashMap::new());
        self.bind_params(&m.params);
        self.block(&m.body.statements);
        self.scopes.pop();
        self.making = outer;
        let said = std::mem::replace(&mut self.result, saved);
        if needs_return(said.as_ref())
            && !always_returns(&m.body.statements)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "the constructor of `{}` does not return a \
                         value on every path",
                        d.name
                    ),
                    m.span,
                )
                .with_note(missing_return_note(&m.body.statements)),
            );
        }
    }

    /// Validates a constructor's return type against the enclosing type name.
    /// For cells, `Counter` names `Cell<Counter>` externally while `make` constructs
    /// the underlying state. Reports `E4037` on mismatch.
    pub(crate) fn make_result(
        &mut self,
        d: &TypeDecl,
        m: &Make,
        owner: &Ty,
    ) -> Option<Ty> {
        let here = &self.generics;
        let resolve =
            |ty: &TypeExpr| {
                resolve_in(ty, self.enums, self.types, here, &[])
            };
        let own = resolve(&TypeExpr {
            kind: TypeExprKind::Named {
                name: d.name.clone(),
                name_span: d.name_span,
                args: d.generics.iter()
                    .map(|(name, at)| TypeExpr::named(name, *at))
                    .collect(),
            },
            span: d.name_span,
        });
        let written = m.result.as_ref().and_then(resolve);
        let maybe = |t: Ty| Ty::optional(t);
        match (&own, &written) {
            (Some(o), Some(w)) if o == w => return Some(owner.clone()),
            (Some(o), Some(w)) if maybe(o.clone()) == *w => {
                return Some(maybe(owner.clone()));
            }
            _ => {}
        }
        let at = m.result.as_ref().map_or(m.span, |ty| ty.span);
        self.sink.push(
            Diagnostic::error(
                codes::E4037,
                format!(
                    "the constructor of `{}` gives `State` or \
                     `~State`",
                    d.name
                ),
                at,
            )
            .with_note("write `make(...) as State { State { ... } }`"),
        );
        written
    }

    pub(crate) fn with_receiver(
        &mut self,
        owner: Ty,
        writes: bool,
        params: &[Param],
        result: Option<Ty>,
        body: &[Stmt],
    ) {
        let saved = std::mem::replace(&mut self.result, result);
        self.mut_aliases.clear();
        self.scopes.push(HashMap::new());
        self.bind_here("state", owner, BindKind::Receiver);
        if let Some(b) =
            self.scopes.last_mut().and_then(|s| s.get_mut("state"))
        {
            b.is_mut = writes;
        }
        self.bind_params(params);
        self.block(body);
        self.scopes.pop();
        self.result = saved;
    }
}
