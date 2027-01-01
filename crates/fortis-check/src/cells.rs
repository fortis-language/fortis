use super::*;

pub(crate) fn boxed_field_diagnostic(
    field: &str,
    span: Span,
) -> Diagnostic {
    Diagnostic::error(
        codes::E5029,
        "a recursive heap-boxed field has no slot address",
        span,
    )
    .with_label(format!("`{field}` is kept in a heap block"))
    .with_note(
        "take `MutRef` to the owner (`head.mut_ref()`) and write \
         `r::next = ...`, write the field directly, or break the \
         recursion with an `entity` or `std::pool` handle",
    )
}

impl<'a> Checker<'a> {
    /// Returns the field name if taking the address of a heap-boxed field.
    /// Boxed fields store a handle rather than inline storage, so no field address exists.
    pub(crate) fn boxed_field_of(&self, place: &Expr) -> Option<String> {
        let ExprKind::Member {
            base,
            name,
            path: false,
            ..
        } = &place.kind
        else {
            return None;
        };
        let owner = self.typed.get(base.id)?.behind();
        let fields = self.layout.field_types(owner)?;
        let (_, field_ty) = fields.iter().find(|(n, _)| n == name)?;
        self.layout
            .is_boxed_field(owner, field_ty)
            .then_some(name.clone())
    }

    /// Reports an error when taking the address of a heap-boxed field.
    pub(crate) fn boxed_field_refused(&mut self, field: &str, span: Span) {
        self.sink.push(boxed_field_diagnostic(field, span));
    }

    /// Checks a reference binding such as `view as Ref<T> = place.ref();`.
    /// Only places (variables, fields, elements) can be referenced; `MutRef`
    /// additionally requires write permission like an assignment.
    pub(crate) fn make_ref(
        &mut self,
        base: &Expr,
        change: bool,
        span: Span,
    ) -> Option<Ty> {
        if fortis_tree::as_place(base).is_none() {
            self.sink.push(
                Diagnostic::error(
                    codes::E5017,
                    "a reference is made to a place: a name, a field \
                     or an element",
                    span,
                )
                .with_note("a computed value has no place to look at"),
            );
            return None;
        }
        let inner = self.expr(base, None)?.behind().clone();
        if change && let Some(field) = self.boxed_field_of(base) {
            self.boxed_field_refused(&field, base.span);
            return None;
        }
        if matches!(inner, Ty::Fn(_)) {
            self.sink.error(
                codes::E5019,
                "a reference to a function value is not allowed",
                span,
            );
            return None;
        }
        if matches!(inner, Ty::Ptr(_) | Ty::MutPtr(_)) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "`.{}` does not apply to pointer `{}`",
                        if change { "mut_ref" } else { "ref" },
                        inner.name()
                    ),
                    span,
                )
                .with_note(
                    "reborrow a pointer with `&*p` or `&mut *p`",
                ),
            );
            return None;
        }
        if change && !self.writable(base) {
            let (why, note) = self.not_writable(base);
            let mut root = base;
            while let ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } = &root.kind
            {
                root = base;
            }
            let whom = match &root.kind {
                ExprKind::Name(n) => format!("`{n}`"),
                _ => "the place".to_string(),
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`.mut_ref()` changes the place, but {whom} \
                         {why}"
                    ),
                    base.span,
                )
                .with_note(note),
            );
        }
        Some(if change {
            Ty::MutRef(Box::new(inner))
        } else {
            Ty::Ref(Box::new(inner))
        })
    }

    /// Rejects `?` and `.or_return()` directly through a reference because they
    /// would extract and strand the inner value. Suggests `.copy()` or `.then`.
    pub(crate) fn taken_behind(&mut self, owner: &Ty, base: &Expr) -> bool {
        let (Ty::Ref(inner) | Ty::MutRef(inner)) = owner else {
            return false;
        };
        let Ty::Optional(value, _) = inner.as_ref() else {
            return false;
        };
        let name = match &base.kind {
            ExprKind::Name(n) => n.clone(),
            _ => "the reference".to_string(),
        };
        let copies = self.has_copy(inner)
            && (**value == Ty::Str
                || self.inline(inner, &mut Walk::default()));
        let help = if copies {
            format!("copy it: `{name}.copy()`")
        } else {
            format!(
                "one word does not copy `{}`: look inside with a \
                 step, `{name}.then {{ |v| ... }}`",
                inner.name()
            )
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5015,
                format!(
                    "what is behind `{name}` stays with its owner"
                ),
                base.span,
            )
            .with_help(help),
        );
        true
    }

    /// Rejects `.ref()` outside a binding declaration so borrow checking can track
    /// the reference's lifetime by its variable name.
    pub(crate) fn ref_outside(&mut self, word: &str, span: Span) {
        let kind = if word == "mut_ref" { "MutRef" } else { "Ref" };
        self.sink.push(
            Diagnostic::error(
                codes::E5017,
                "a reference is made only in a declaration",
                span,
            )
            .with_help(format!(
                "name it first: `view as {kind}<T> = place.{word}();`"
            )),
        );
    }

    /// Explains why a place is not writable, distinguishing immutable `Ref` from
    /// bindings missing `mut`.
    pub(crate) fn not_writable(
        &self,
        place: &Expr,
    ) -> (&'static str, &'static str) {
        let mut root = place;
        while let ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } = &root.kind
        {
            root = base;
        }
        let kind = match &root.kind {
            ExprKind::Name(n) => self.lookup(n).map(|b| b.ty.clone()),
            _ => None,
        };
        let reads = matches!(kind, Some(Ty::Ref(_)));
        let reads_span = matches!(kind, Some(Ty::Span(_)));
        let ptr_reads = match &root.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                matches!(self.typed.get(value.id), Some(Ty::Ptr(_)))
            }
            _ => false,
        };
        if reads {
            (
                "is a `Ref`, which only reads",
                "to change through it, make a `MutRef<T>` with \
                 `.mut_ref()`",
            )
        } else if reads_span {
            (
                "is a `Span`, which only reads",
                "declare a `MutSpan<T>` for writing",
            )
        } else if ptr_reads {
            (
                "is a read-only pointer `*T`",
                "to change through it, take `*mut T` with `&mut`",
            )
        } else if matches!(
            root.kind,
            ExprKind::Call { .. } | ExprKind::CallValue { .. } | ExprKind::MethodCall { .. }
        ) {
            (
                "has no cell",
                "a call result has no cell: it cannot be the \
                 receiver of a modifying method",
            )
        } else {
            (
                "is declared without `mut`",
                "if it must change, write `as mut` on the declaration",
            )
        }
    }

    /// Checks `.then` through a reference to `~T`: passes a reference of the same
    /// kind for non-copyable values, copies inline values, and forbids returning a reference.
    pub(crate) fn then_through(
        &mut self,
        source: &Ty,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        let Ty::Optional(inner, faults) = source.behind().clone() else {
            return self.then_step(source.behind(), at, block);
        };
        if faults.has_named() {
            self.refuse_named_channel(source.behind(), "then", at);
            return None;
        }
        let param = self.through(source, *inner);
        if let Some(&pid) = block.param_ids.first() {
            self.name_ref(&param, pid);
        }
        let wrapped = Ty::optional(param);
        let answer = self.then_step(&wrapped, at, block)?;
        self.ref_left(&answer, at);
        Some(answer)
    }

    /// Records reference types at their binding `NodeId` so downstream passes know
    /// the binding holds a reference rather than a direct value.
    pub(crate) fn name_ref(&mut self, ty: &Ty, id: NodeId) {
        if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
            self.typed.insert(id, ty.clone());
        }
    }

    /// Rejects returning a reference or `Cell<C>` owner from a block, step, or branch.
    pub(crate) fn ref_left(&mut self, answer: &Ty, at: Span) {
        if is_fallible_view(answer, &self.tables()) {
            return;
        }
        if holds_ref(answer, &self.tables()) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "a reference does not leave its block: `{}` \
                         would keep it",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "a step or an arm gives a value, not a reference",
                ),
            );
            return;
        }
        if holds_ptr(answer) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "a pointer does not leave its block: `{}` \
                         would keep it",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "a step or an arm gives a value, not a pointer",
                ),
            );
            return;
        }
        if holds_cell(answer) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "cell owner `{}` does not leave its block",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "pass `&c` as `Addr<...>` instead of returning the \
                     owner",
                ),
            );
        }
    }

    /// Adjusts the loop element type when iterating a list through a reference:
    /// moving values arrive as matching references; copyable values arrive by value.
    pub(crate) fn through(&self, source: &Ty, item: Ty) -> Ty {
        if !moves_whole(&item, self.types, self.payloads) {
            return item;
        }
        match source {
            Ty::MutRef(_) => Ty::MutRef(Box::new(item)),
            _ => Ty::Ref(Box::new(item)),
        }
    }
}

/// Returns whether values of `ty` move as a whole rather than copying on read.
/// Structs, entities, payload enums, strings, lists, maps, type parameters, and
/// optionals over them move; scalars and ranges copy; cell handles share.
pub(crate) fn moves_whole(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
) -> bool {
    match ty {
        Ty::Data(name, _) => types
            .get(name)
            .is_none_or(|t| t.kind != TypeKind::Cell),
        Ty::Enum(name) => variant_fields(payloads, name).next().is_some(),
        Ty::Optional(inner, faults) => {
            moves_whole(inner, types, payloads)
                || faults.types().any(|t| moves_whole(t, types, payloads))
        }
        Ty::Fn(sig) => !sig.has("no_capture"),
        Ty::Str | Ty::List(_) | Ty::Map(_, _, _) | Ty::Var(_)
        | Ty::Cell(_)
        | Ty::Ptr(_)
        | Ty::MutPtr(_)
        => true,
        _ => false,
    }
}

/// Returns whether `ty` is or contains a reference (`Ref<T>` or `MutRef<T>`).
pub(crate) fn holds_ref(ty: &Ty, tables: &Tables) -> bool {
    match ty {
        Ty::Ref(_) | Ty::MutRef(_) => true,
        Ty::Optional(t, faults) => {
            holds_ref(t, tables) || faults.types().any(|t| holds_ref(t, tables))
        }
        Ty::List(t) | Ty::Span(t) | Ty::MutSpan(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t)
        => holds_ref(t, tables),
        Ty::Map(k, v, _) => holds_ref(k, tables) || holds_ref(v, tables),
        Ty::Data(name, args) => {
            args.iter().any(|a| holds_ref(a, tables))
                || tables.types.get(name).is_some_and(|d| {
                    let bound = bind_of(&d.generics, args);
                    d.fields.iter().any(|(_, t, _)| {
                        matches!(Checker::substitute(t, &bound), Ty::Ref(_) | Ty::MutRef(_))
                    })
                })
        }
        Ty::Enum(name) => variant_fields(tables.payloads, name)
            .any(|(_, t)| matches!(t, Ty::Ref(_) | Ty::MutRef(_))),
        Ty::Fn(sig) => fn_answer(sig, &|t| holds_ref(t, tables)),
        _ => false,
    }
}

/// A nominal type with a `Ref` field and no view in its type arguments.
pub(crate) fn is_view(ty: &Ty, tables: &Tables) -> bool {
    let clean = match ty {
        Ty::Data(_, args) => !args.iter().any(|a| holds_ref(a, tables)),
        Ty::Enum(_) => true,
        _ => false,
    };
    clean && holds_ref(ty, tables)
}

/// `T ~ Δ` whose only views are the fields of its fault atoms.
pub(crate) fn is_fallible_view(ty: &Ty, tables: &Tables) -> bool {
    let Ty::Optional(inner, faults) = ty else { return false };
    !holds_ref(inner, tables)
        && faults.types().any(|t| is_view(t, tables))
        && faults.types().all(|t| is_view(t, tables) || !holds_ref(t, tables))
}

/// Returns whether `what` matches any parameter or return type of a function type.
pub(crate) fn fn_holds(sig: &FnType, what: &dyn Fn(&Ty) -> bool) -> bool {
    sig.params.iter().any(what) || sig.result.as_deref().is_some_and(what)
}

/// Returns whether `what` matches the return type of a function type.
pub(crate) fn fn_answer(sig: &FnType, what: &dyn Fn(&Ty) -> bool) -> bool {
    sig.result.as_deref().is_some_and(what)
}

/// Returns whether `ty` is or contains a raw pointer (`*T` or `*mut T`).
pub(crate) fn holds_ptr(ty: &Ty) -> bool {
    match ty {
        Ty::Ptr(_) | Ty::MutPtr(_) => true,
        Ty::Optional(t, faults) => {
            holds_ptr(t) || faults.types().any(holds_ptr)
        }
        Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t) => holds_ptr(t),
        Ty::Map(k, v, _) => holds_ptr(k) || holds_ptr(v),
        Ty::Data(_, args) => args.iter().any(holds_ptr),
        Ty::Fn(sig) => fn_answer(sig, &holds_ptr),
        _ => false,
    }
}

/// Returns whether `ty` is or contains a `Cell<C>` owner.
pub(crate) fn holds_cell(ty: &Ty) -> bool {
    match ty {
        Ty::Cell(_) => true,
        Ty::Optional(t, faults) => {
            holds_cell(t) || faults.types().any(holds_cell)
        }
        Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t) => holds_cell(t),
        Ty::Map(k, v, _) => holds_cell(k) || holds_cell(v),
        Ty::Data(_, args) => args.iter().any(holds_cell),
        Ty::Fn(sig) => fn_holds(sig, &holds_cell),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefPosition {
    Name,
    Local,
    Field,
    Result,
    Closed,
}

/// Restricts where references may be written: local declarations and parameters only.
/// Fields, containers, return types, and cell arguments would outlive the target.
/// Only types that move as a whole may be referenced.
pub(crate) fn check_ref_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    sink: &mut Sink,
) {
    let mut written: Vec<(&TypeExpr, Span, RefPosition, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    let mut letters: Vec<Span> = Vec::new();
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, RefPosition::Name, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, RefPosition::Result, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, RefPosition::Name, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, RefPosition::Closed, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        let open = d.kind != TypeKind::Cell;
        for fl in &d.fields {
            let pos = if d.kind == TypeKind::Struct {
                RefPosition::Field
            } else {
                RefPosition::Closed
            };
            written.push((&fl.ty, fl.ty.span, pos, g.clone()));
        }
        if let Some(m) = &d.make {
            let pos = if open { RefPosition::Name } else { RefPosition::Closed };
            for p in &m.params {
                written.push((&p.ty, p.ty.span, pos, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            if let Some(r) = m.named_faults() {
                let pos = if open { RefPosition::Result } else { RefPosition::Closed };
                written.push((r, r.span, pos, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            let pos = if open { RefPosition::Name } else { RefPosition::Closed };
            for p in &m.params {
                written.push((&p.ty, p.ty.span, pos, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            if let Some(r) = &m.result {
                let pos = if open { RefPosition::Result } else { RefPosition::Closed };
                written.push((r, r.span, pos, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, RefPosition::Field, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, RefPosition::Local, g.clone()));
        }
    }
    let tables = Tables { enums, types, payloads };
    for (text, span, position, g) in written {
        check_fault_atoms(text, enums, types, payloads, &g, sink);
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        let accepted = if !holds_ref(&ty, &tables) {
            true
        } else {
            match (&ty, position) {
                (Ty::Ref(_) | Ty::MutRef(_), RefPosition::Name | RefPosition::Local) => true,
                (Ty::Ref(_), RefPosition::Field) => true,
                (_, RefPosition::Local | RefPosition::Result)
                    if is_fallible_view(&ty, &tables) =>
                {
                    true
                }
                _ => false,
            }
        };
        if !accepted {
            if let Ty::Ref(inner) | Ty::MutRef(inner) = &ty
                && letters.contains(&span)
            {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a reference does not cross into a cell: \
                             `{}` would reach the sender's place",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(format!(
                        "a letter gives its value away: declare the \
                         parameter `{}`",
                        inner.name()
                    )),
                );
                continue;
            }
            let mut said = Diagnostic::error(
                codes::E5018,
                format!(
                    "a reference does not leave its block: `{}` \
                     would keep it",
                    ty.name()
                ),
                span,
            );
            if position == RefPosition::Field && matches!(ty, Ty::MutRef(_)) {
                said = said.with_note(
                    "only `Ref` is allowed in a field; `MutRef` is \
                     written in a declaration or a parameter",
                );
            } else {
                said = said.with_note(
                    "a reference is written in a declaration or a \
                     parameter, and nowhere else",
                );
            }
            sink.push(said);
            continue;
        }
        if let Some(issue) = capabilities::ref_issue(&ty, &tables) {
            sink.push(issue.diagnostic(&ty, span));
        }
    }
}

/// Checks written fault sets for repeated atoms and invalid atom types.
fn check_fault_atoms(
    text: &TypeExpr,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    generics: &[String],
    sink: &mut Sink,
) {
    match &text.kind {
        TypeExprKind::Optional(inner, faults) => {
            check_fault_atoms(inner, enums, types, payloads, generics, sink);
            let mut seen: Vec<Ty> = Vec::new();
            let mut unnamed = false;
            for fault in faults {
                let (atom_ty, span) = match fault {
                    FaultExpr::Unnamed => {
                        if unnamed {
                            sink.push(Diagnostic::error(
                                codes::E3003,
                                "fault `~` is repeated in the fault set",
                                text.span,
                            ));
                        }
                        unnamed = true;
                        continue;
                    }
                    FaultExpr::Type(ty) => {
                        check_fault_atoms(ty, enums, types, payloads, generics, sink);
                        let Some(resolved) =
                            resolve_in(ty, enums, types, generics, &[])
                        else {
                            continue;
                        };
                        let valid = match &resolved {
                            Ty::Enum(_) => true,
                            Ty::Data(name, _) => types
                                .get(name)
                                .is_some_and(|info| {
                                    info.kind == TypeKind::Struct
                                }),
                            _ => false,
                        };
                        let tables = Tables { enums, types, payloads };
                        if holds_ref(&resolved, &tables)
                            && !is_view(&resolved, &tables)
                        {
                            sink.push(
                                Diagnostic::error(
                                    codes::E5018,
                                    format!(
                                        "a reference does not leave \
                                         its block: `{}` would keep it",
                                        resolved.name()
                                    ),
                                    ty.span,
                                )
                                .with_note(
                                    "a fault is a value carried in \
                                     the result, not a view",
                                ),
                            );
                            continue;
                        }
                        if !valid {
                            sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "a fault is a `struct` or an \
                                         `enum`, this is `{}`",
                                        resolved.name()
                                    ),
                                    ty.span,
                                )
                                .with_label("this is not a fault type"),
                            );
                            continue;
                        }
                        (resolved, ty.span)
                    }
                };
                if seen.iter().any(|known| known == &atom_ty) {
                    sink.push(Diagnostic::error(
                        codes::E3003,
                        format!(
                            "fault `{}` is repeated in the fault set",
                            atom_ty.name()
                        ),
                        span,
                    ));
                } else {
                    seen.push(atom_ty);
                }
            }
        }
        TypeExprKind::Named { args, .. } => {
            for arg in args {
                check_fault_atoms(arg, enums, types, payloads, generics, sink);
            }
        }
        TypeExprKind::Ptr { inner, .. } | TypeExprKind::Group(inner) => {
            check_fault_atoms(inner, enums, types, payloads, generics, sink);
        }
        TypeExprKind::Fn { params, result, .. } => {
            for param in params {
                check_fault_atoms(param, enums, types, payloads, generics, sink);
            }
            if let Some(result) = result {
                check_fault_atoms(result, enums, types, payloads, generics, sink);
            }
        }
    }
}

/// Restricts `Cell<C>` ownership to local bindings (`Cell<C>` or `~Cell<C>` from
/// `make() as ~State`). Fields, containers, parameters, returns, and generic
/// arguments must use `Addr<C>` instead.
pub(crate) fn check_cell_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let mut written: Vec<(&TypeExpr, Span, bool, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, false, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, false, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        for fl in &d.fields {
            written.push((&fl.ty, fl.ty.span, false, g.clone()));
        }
        if let Some(m) = &d.make {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, false, g.clone()));
            }
            for r in m.faults() {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, false, g.clone()));
            }
            if let Some(r) = &m.result {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, false, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, true, g.clone()));
        }
    }
    for (text, span, local, g) in written {
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        if !holds_cell(&ty) {
            continue;
        }
        if matches!(
            ty,
            Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_)
        ) {
            continue;
        }
        if local {
            let ok = match &ty {
                Ty::Cell(_) => true,
                Ty::Optional(inner, _) => matches!(**inner, Ty::Cell(_)),
                _ => false,
            };
            if ok {
                continue;
            }
        }
        sink.push(
            Diagnostic::error(
                codes::E5018,
                format!(
                    "cell owner `{}` does not leave its block",
                    ty.name()
                ),
                span,
            )
            .with_note(
                "a `Cell<C>` lives only in a local declaration; use \
                 `Addr<C>` (`&c`) in fields, containers, parameters \
                 and results",
            ),
        );
    }
}

/// Restricts raw pointers (`*T` / `*mut T`) to local declarations and parameters
/// of regular functions or methods.
pub(crate) fn check_ptr_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    sink: &mut Sink,
) {
    let tables = Tables { enums, types, payloads };
    let mut written: Vec<(&TypeExpr, Span, bool, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    let mut letters: Vec<Span> = Vec::new();
    for c in &program.consts {
        written.push((&c.ty, c.ty.span, false, Vec::new()));
    }
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        let open = d.kind != TypeKind::Cell;
        for fl in &d.fields {
            written.push((&fl.ty, fl.ty.span, false, g.clone()));
        }
        if let Some(m) = &d.make {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            for r in m.faults() {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            if let Some(r) = &m.result {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, false, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, true, g.clone()));
        }
    }
    for (text, span, top, g) in written {
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        if !holds_ptr(&ty) {
            continue;
        }
        if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
            continue;
        }
        let inner = match &ty {
            Ty::Ptr(inner) | Ty::MutPtr(inner) if top => inner,
            Ty::Ptr(inner) | Ty::MutPtr(inner)
                if letters.contains(&span) =>
            {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a pointer does not cross into a cell: \
                             `{}` would reach the sender's place",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(format!(
                        "a letter gives its value away: declare the \
                         parameter `{}`",
                        inner.name()
                    )),
                );
                continue;
            }
            _ => {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a pointer does not leave its block: `{}` \
                             would keep it",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(
                        "a pointer is written in a declaration or a \
                         parameter, and nowhere else",
                    ),
                );
                continue;
            }
        };
        if matches!(inner.as_ref(), Ty::Fn(_)) {
            sink.error(codes::E5019, "a pointer to a function value \
                                      is not allowed", span);
            continue;
        }
        if holds_ref(inner, &tables) {
            continue;
        }
        if holds_ptr(inner) {
            sink.push(Diagnostic::error(
                codes::E5018,
                format!(
                    "`{}`: nested pointers are not supported in this \
                     version",
                    ty.name()
                ),
                span,
            ));
        } else if holds_cell(inner) {
            sink.push(
                Diagnostic::error(
                    codes::E5019,
                    format!(
                        "`{}`: a pointer to cell owner `{}` is not \
                         allowed",
                        ty.name(),
                        inner.name()
                    ),
                    span,
                )
                .with_note(
                    "take a copyable address with `&c` (`Addr<C>`)",
                ),
            );
        } else if matches!(
            inner.as_ref(),
            Ty::Addr(_)
                | Ty::Span(_)
                | Ty::MutSpan(_)
                | Ty::Arena
                | Ty::Range(_)
                | Ty::Unit
                | Ty::Cause
                | Ty::Resource
        ) {
            sink.push(Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: a pointer to `{}` is not allowed in this \
                     version",
                    ty.name(),
                    inner.name()
                ),
                span,
            ));
        }
    }
}

/// Rejects `as mut` on a raw pointer binding itself (pointer bindings cannot be
/// reassigned), avoiding a useless `mut` and warning `W1004`.
pub(crate) fn pointer_mut_refused(
    is_mut: bool,
    ty: &Ty,
    name: &str,
    span: Span,
    sink: &mut Sink,
) {
    if !is_mut || !matches!(ty, Ty::Ptr(_) | Ty::MutPtr(_)) {
        return;
    }
    sink.push(
        Diagnostic::error(
            codes::E5005,
            format!(
                "pointer `{name}` cannot be reassigned in this \
                 version: `mut` on the binding has no effect"
            ),
            span,
        )
        .with_note(
            "write through it: `*p = ...`; `*mut T` marks a \
             writable place, not a rebindable name",
        ),
    );
}

pub(crate) fn is_addressable_place(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Name(_) => true,
        ExprKind::Member {
            base, path: false, ..
        } => is_addressable_place(base),
        ExprKind::Index { base, .. } => is_addressable_place(base),
        ExprKind::Unary {
            op: UnOp::Deref, ..
        } => true,
        _ => false,
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn addr_expr(
        &mut self,
        op: UnOp,
        value: &Expr,
        span: Span,
    ) -> Option<Ty> {
        let op_str = if matches!(op, UnOp::AddrMut) {
            "&mut"
        } else {
            "&"
        };
        if !is_addressable_place(value) {
            self.expr(value, None);
            self.sink.push(
                Diagnostic::error(
                    codes::E4017,
                    format!(
                        "`{op_str}` requires a place, not a temporary \
                         value"
                    ),
                    span,
                )
                .with_note("bind the value to a local name first"),
            );
            return None;
        }
        let t = self.expr(value, None)?;
        if let Some(field) = self.boxed_field_of(value) {
            self.boxed_field_refused(&field, span);
            return None;
        }
        match (op, &t) {
            (UnOp::Addr, Ty::Cell(cell))
                if fortis_tree::as_place(value).is_some() =>
            {
                return Some(Ty::Addr(cell.clone()));
            }
            (UnOp::AddrMut, Ty::Cell(cell)) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`&mut` does not apply to `Cell<{cell}>`: \
                             a cell address is taken with `&`"
                        ),
                        span,
                    )
                    .with_note(format!(
                        "use `&` to get `Addr<{cell}>`"
                    )),
                );
                return None;
            }
            (_, Ty::Var(name)) => {
                self.sink.push(Diagnostic::error(
                    codes::E4017,
                    format!(
                        "`{op_str}` cannot be applied to type \
                         parameter `{name}`: its category (`Cell` vs \
                         data) is unknown"
                    ),
                    span,
                ));
                return None;
            }
            _ => {}
        }
        if let ExprKind::Name(n) = &value.kind {
            if let Some(b) = self.lookup(n) {
                if b.kind == BindKind::Const {
                    self.sink.push(Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`{op_str}` cannot take the address of \
                             constant `{n}`"
                        ),
                        span,
                    ));
                    return None;
                }
                if op == UnOp::AddrMut && b.kind == BindKind::Receiver
                {
                    self.sink.push(Diagnostic::error(
                        codes::E5005,
                        "`&mut state` is not allowed: take `&mut` of \
                         a field instead"
                            .to_string(),
                        span,
                    ));
                    return None;
                }
            }
        }
        let mut cur = value;
        loop {
            if let Some(ty) = self.typed.get(cur.id) {
                if matches!(
                    ty,
                    Ty::Ref(_)
                        | Ty::MutRef(_)
                        | Ty::Span(_)
                        | Ty::MutSpan(_)
                        | Ty::Arena
                ) {
                    self.sink.push(Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`{op_str}` cannot take a pointer through \
                             `{}` in this version",
                            ty.name()
                        ),
                        span,
                    ));
                    return None;
                }
            }
            match &cur.kind {
                ExprKind::Member { base, .. } => cur = base,
                ExprKind::Index { base, .. } => {
                    if matches!(
                        self.typed.get(base.id).map(Ty::behind),
                        Some(Ty::Map(_, _, _))
                    ) {
                        self.sink.push(Diagnostic::error(
                            codes::E4017,
                            format!(
                                "`{op_str}` cannot take the address of \
                                 a map entry"
                            ),
                            span,
                        ));
                        return None;
                    }
                    cur = base;
                }
                _ => break,
            }
        }
        if matches!(t, Ty::Fn(_)) {
            self.sink.error(
                codes::E5019,
                "a pointer to a function value is not allowed",
                span,
            );
            return None;
        }
        if holds_ptr(&t) {
            self.sink.push(Diagnostic::error(
                codes::E5018,
                format!(
                    "`{op_str}` on `{}`: nested pointers are not \
                     supported in this version",
                    t.name()
                ),
                span,
            ));
            return None;
        }
        if holds_ref(&t, &self.tables())
            || holds_cell(&t)
            || matches!(
                t,
                Ty::Addr(_)
                    | Ty::Span(_)
                    | Ty::MutSpan(_)
                    | Ty::Arena
                    | Ty::Range(_)
                    | Ty::Unit
                    | Ty::Cause
                    | Ty::Resource
            )
        {
            self.sink.push(Diagnostic::error(
                codes::E4017,
                format!(
                    "`{op_str}` cannot take a pointer to `{}` in this \
                     version",
                    t.name()
                ),
                span,
            ));
            return None;
        }
        if op == UnOp::AddrMut {
            if !self.writable(value) {
                let (why, note) = self.not_writable(value);
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!("`&mut` requires a mutable place, \
                                 but this {why}"),
                        span,
                    )
                    .with_note(note),
                );
                return None;
            }
            Some(Ty::MutPtr(Box::new(t)))
        } else {
            Some(Ty::Ptr(Box::new(t)))
        }
    }
}

impl<'a> Checker<'a> {
    /// Checks construction of an isolated cell.
    pub(crate) fn create(
        &mut self,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<Ty> {
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("type `{name}` is not declared"),
                span,
            );
            return None;
        };
        if info.kind != TypeKind::Cell {
            self.sink.push(
                Diagnostic::error(
                    codes::E6013,
                    format!("`{name}` is not a `cell`"),
                    span,
                )
                .with_note(
                    "`create` builds a cell; a value and an object \
                     are built by name",
                ),
            );
            return None;
        }
        let params = info.make.clone();
        if params.is_some() {
            self.notes.sites.note(span, Reason::StackLimitExceeded);
        }
        match params {
            Some(params) => {
                if args.len() != params.len() {
                    self.sink.error(
                        codes::E4009,
                        format!(
                            "wrong number of arguments to build \
                             `{name}`: \
                            expected {}, passed {}",
                            params.len(),
                            args.len()
                        ),
                        span,
                    );
                }
                self.arguments(args, &params);
            }
            None if args.is_empty() => {}
            None => {
                self.sink.error(
                    codes::E4011,
                    format!("`{name}` has no constructor"),
                    span,
                );
            }
        }
        let made = Ty::Cell(name.to_string());
        Some(self.maybe_built(name, made, &HashMap::new()))
    }
}

impl<'a> Checker<'a> {
    /// Checks a `post` message send. The target handler must not declare a return
    /// type (not even `~T`), since `post` discards any result.
    pub(crate) fn post(&mut self, e: &Expr) {
        let Some((cell, handler)) = self.message(e, "post") else {
            return;
        };
        self.notes.sites.note(e.span, Reason::CellStopped);
        self.notes.sites.note(e.span, Reason::StackLimitExceeded);
        if handler.result.is_some() {
            let name = match &e.kind {
                ExprKind::MethodCall { name, .. } => name.as_str(),
                _ => "",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6010,
                    format!(
                        "`post` takes no answer, but handler \
                         `{cell}.{name}` gives one"
                    ),
                    e.span,
                )
                .with_note("ask for the answer: `c.ask().handler()`")
                .with_note(
                    "an asynchronous message cannot pass a fault \
                     back to a caller",
                ),
            );
        }
    }

    /// Checks an `ask` message send. Returns the handler's declared return type;
    /// optional `~T` responses propagate emptiness and reasons to the caller.
    pub(crate) fn ask(&mut self, e: &Expr, span: Span) -> Option<Ty> {
        let (cell, handler) = self.message(e, "ask")?;
        self.notes.sites.note(span, Reason::CellStopped);
        self.notes.sites.note(span, Reason::CellBusy);
        self.notes.sites.note(span, Reason::StackLimitExceeded);
        let Some(out) = handler.result.clone() else {
            let name = match &e.kind {
                ExprKind::MethodCall { name, .. } => name.as_str(),
                _ => "",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6010,
                    format!(
                        "handler `{cell}.{name}` gives no answer, but \
                         `ask` expects one"
                    ),
                    span,
                )
                .with_note("send without an answer: \
                            `c.post().handler()`"),
            );
            return None;
        };
        Some(out)
    }

    /// Parses and checks a cell message target (`cell.handler(args)`), verifying
    /// the cell and handler signature and checking call arguments.
    pub(crate) fn message(
        &mut self,
        e: &Expr,
        word: &str,
    ) -> Option<(String, MethodSig)> {
        let ExprKind::MethodCall {
            base, name, args, ..
        } = &e.kind
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{word}` is sent to a cell handler"),
                    e.span,
                )
                .with_note(
                    "one form only: cell name, dot, handler name, \
                     arguments",
                ),
            );
            return None;
        };
        let owner = self.expr(base, None)?;
        let (Ty::Cell(cell) | Ty::Addr(cell)) = owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E6013,
                    format!(
                        "`{word}` takes a cell, but this is `{}`",
                        owner.name()
                    ),
                    base.span,
                )
                .with_note("a cell is created with `create`"),
            );
            return None;
        };
        let info = self.types.get(&cell)?;
        let Some(sig) = info.methods.get(name) else {
            let mut all: Vec<&str> =
                info.methods.keys().map(|k| k.as_str()).collect();
            all.sort_unstable();
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{cell}` has no handler `{name}`"),
                    e.span,
                )
                .with_note(if all.is_empty() {
                    "it has no handlers at all".to_string()
                } else {
                    format!("one of: {}", all.join(", "))
                }),
            );
            return None;
        };
        let params = sig.params.clone();
        let sig = MethodSig {
            params: sig.params.clone(),
            result: sig.result.clone(),
            writes: sig.writes,
            atomic: sig.atomic,
        };
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                e.span,
            );
            return Some((cell, sig));
        }
        self.arguments(args, &params);
        Some((cell, sig))
    }
}

impl<'a> Checker<'a> {
    /// Checks `cell.drain();`, verifying that the target is a cell (whether it has
    /// already stopped is known only at runtime).
    pub(crate) fn drain(&mut self, e: &Expr) {
        let Some(what) = self.expr(e, None) else {
            return;
        };
        if matches!(what, Ty::Cell(_)) {
            self.notes.sites.note(e.span, Reason::CellStopped);
            self.notes.sites.note(e.span, Reason::CellBusy);
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E6013,
                format!(
                    "only a cell can be stopped, but this is `{}`",
                    what.name()
                ),
                e.span,
            )
            .with_note("a cell is created with `create`"),
        );
    }
}

impl<'a> Checker<'a> {
    /// Scans an `atomic` body for actions that rollback cannot undo.
    pub(crate) fn no_trace(&mut self, body: &[Stmt]) {
        walk_body(body, &mut |node| {
            let (span, what) = match node {
                BodyNode::Stmt(Stmt::Post(e)) => (e.span, "`post`"),
                BodyNode::Stmt(Stmt::Drain(e)) => (e.span, "`drain`"),
                BodyNode::Expr(e)
                    if matches!(e.kind, ExprKind::Ask(_)) =>
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E6003,
                            "not allowed in a transaction: `ask`",
                            e.span,
                        )
                        .with_note(
                            "the answer would come from a world that \
                             does not exist yet",
                        ),
                    );
                    return None;
                }
                BodyNode::Expr(e)
                    if matches!(
                        e.kind,
                        ExprKind::Create { .. }
                    ) =>
                {
                    (e.span, "`create`")
                }
                BodyNode::Expr(e) if printing(e).is_some() => {
                    (e.span, "print")
                }
                BodyNode::Expr(e) if nondeterministic(e).is_some() => {
                    (e.span, "a nondeterministic call")
                }
                _ => return None,
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6007,
                    format!("not allowed in a transaction: {what}"),
                    span,
                )
                .with_note(
                    "there is nothing to roll this back with; a \
                     message can be deferred to the end of the \
                     transaction with `emit`",
                ),
            );
            None
        });
    }

    /// Checks an `emit` message send inside an `atomic` block. Like `post`, the
    /// handler must have no return type; unlike `post`, delivery waits until commit.
    pub(crate) fn emit(&mut self, e: &Expr) {
        let (message, question) = match &e.kind {
            ExprKind::Try {
                base, question, ..
            } => (base.as_ref(), Some(question.unwrap_or(e.span))),
            _ => (e, None),
        };
        if !self.in_atomic {
            self.sink.push(
                Diagnostic::error(
                    codes::E6009,
                    "`emit` exists only inside a transaction",
                    e.span,
                )
                .with_note(
                    "outside a transaction there is nothing to defer \
                     to: write `post`",
                ),
            );
        } else if let Some((cell, handler)) = self.message(message, "emit") {
            self.notes.sites.note(e.span, Reason::CellStopped);
            if handler.result.is_some() {
                let name = match &message.kind {
                    ExprKind::MethodCall { name, .. } => name.as_str(),
                    _ => "",
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E6010,
                        format!(
                            "`emit` takes no answer, but handler \
                             `{cell}.{name}` gives one"
                        ),
                        e.span,
                    )
                    .with_note(
                        "no one can wait for an answer: the \
                        transaction is still running",
                    )
                    .with_note(
                        "an asynchronous message cannot pass a fault \
                         back to a caller",
                    ),
                );
            }
        }
        if let Some(at) = question {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    "`?` handles a value that may be absent, but \
                     `emit` gives no value",
                    at,
                )
                .with_note(
                    "there is nothing to handle: the message has \
                     no answer",
                ),
            );
        }
    }
}
