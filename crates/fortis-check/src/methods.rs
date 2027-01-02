use super::*;
use fortis_graph::ensures::Contract;

/// Reports a `struct` or `entity` field default that may allocate.
pub(crate) fn check_field_defaults(
    program: &Program,
    cost: &crate::cost::Cost,
    reach: &crate::reach::Graph,
    sink: &mut Sink,
) {
    for d in &program.types {
        if d.kind == TypeKind::Cell {
            continue;
        }
        for f in &d.fields {
            let Some(default) = &f.default else {
                continue;
            };
            let allocates =
                crate::cost::expr_requests_memory(default, cost)
                    || default_calls_allocate(default, cost, reach);
            if allocates {
                sink.push(
                    Diagnostic::error(
                        codes::E5032,
                        format!(
                            "the default of field `{}` allocates",
                            f.name
                        ),
                        default.span,
                    )
                    .with_help("pass the value where the object is made"),
                );
            }
        }
    }
}

/// Reports whether a call in `e` reaches an allocation in the call graph.
fn alloc_call(
    e: &Expr,
    cost: &crate::cost::Cost,
    reach: &crate::reach::Graph,
) -> bool {
    match &e.kind {
        ExprKind::Call { callee, .. } => reach
            .trace
            .get(callee)
            .is_some_and(|trace| trace.contains("alloc")),
        ExprKind::MethodCall { base, name, .. } => {
            match cost.ty(base).behind() {
                Ty::Data(type_name, _) => {
                    let key = format!(
                        "{type_name}.{}",
                        name.trim_end_matches('~')
                    );
                    reach
                        .trace
                        .get(&key)
                        .is_some_and(|trace| trace.contains("alloc"))
                }
                _ => false,
            }
        }
        ExprKind::Create { .. } => true,
        _ => false,
    }
}

/// Reports whether `default`, or an anonymous function it calls immediately,
/// reaches an allocating call in the effect graph.
fn default_calls_allocate(
    default: &Expr,
    cost: &crate::cost::Cost,
    reach: &crate::reach::Graph,
) -> bool {
    let mut hit = false;
    crate::effects::walk_executed(default, &mut |e| {
        hit |= alloc_call(e, cost, reach);
    });
    hit
}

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
            let fields = written.iter().enumerate().filter_map(|(i, (field, at, value))| {
                let (_, want) = declared.iter().find(|(n, _)| n == field)?;
                Some((i, value, want, *at))
            });
            said = self.bind_values(fields, &mut bound);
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
        compound: bool,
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
                        // Only the last key of a simple assignment may be new:
                        // compound updates and non-final keys look the key up.
                        if compound || i + 1 < path.len() {
                            self.notes
                                .sites
                                .note(root_span, Reason::KeyNotFound);
                        }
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
    /// Checks an enum path: `Color::Red` names a variant. A field read
    /// uses the same `::`, while actions use `.`.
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
        if path
            && !self.enums.contains_key(head)
            && !self.types.contains_key(head)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("`{head}::{name}` names no variant"),
                    at,
                )
                .with_note(
                    "`::` names a variant of an enum, a function of \
                     a module, or a field of a value"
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
                let mut said = Diagnostic::error(
                    codes::E4011,
                    format!("`{head}` has no variant `{name}`"),
                    span,
                )
                .with_note(format!("one of: {}", variants.join(", ")));
                let fixed = crate::names::lower_name(name);
                if variants.iter().any(|v| v == &fixed) {
                    said = said.with_help(format!(
                        "write `{head}::{fixed}`"
                    ));
                }
                self.sink.push(said);
                return None;
            }
        }
        let t = self.expr(base, None)?;
        if let Ty::Optional(..) = t.behind() {
            let label = place_words(base);
            self.refuse_named_step(
                t.behind(),
                name,
                span,
                label.as_deref(),
                true,
            );
            return None;
        }
        self.field_ty(&t, name, span).map(|(ty, _)| ty)
    }

    /// Returns `built` with the faults that type `name`'s constructor declares.
    /// `bound` gives the type arguments of this construction.
    pub(crate) fn maybe_built(
        &self,
        name: &str,
        built: Ty,
        bound: &HashMap<String, Ty>,
    ) -> Ty {
        let faults = self
            .types
            .get(name)
            .and_then(|t| t.make_faults.as_ref());
        match faults {
            Some(faults) => Ty::Optional(
                Box::new(built),
                faults.map(|ty| Self::substitute(ty, bound)),
            ),
            None => built,
        }
    }

    /// Inserts a binding into the innermost scope without duplicate checks.

    pub(crate) fn bind_here(&mut self, name: &str, ty: Ty, kind: BindKind) {
        if name == "_" {
            return;
        }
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
        Some(self.maybe_built(name, built, &bound))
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
        if matches!(name, "find" | "any" | "count" | "keep")
            && matches!(
                owner.behind(),
                Ty::List(_) | Ty::Map(..) | Ty::Range(_)
            )
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a search takes one rule",
                    args.get(1).map_or(span, |a| a.span),
                )
                .with_label(match args.len() {
                    0 => "no rule here",
                    1 => "a comma after the rule is not written",
                    _ => "second argument here",
                })
                .with_note(
                    "the rule is one value, one range or \
                     `find[name](condition)`",
                ),
            );
            return None;
        }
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
            let place =
                self.undoable_change(expr_id, &owner, base, plain, span);
            let got =
                self.method_on(&owner, base, plain, span, args, expected);
            // The arguments run first, so their changes precede this one.
            if let Some(place) = place
                && !self.undoable.iter().any(|(p, _)| *p == place)
            {
                self.undoable.push((place, span));
            }
            self.method_instance(expr_id, &owner, plain);
            return got;
        }
        self.plain_change(&owner, base, name, span);
        let got =
            self.method_on(&owner, base, name, span, args, expected);
        self.method_instance(expr_id, &owner, name);
        got
    }

    /// Pre-registers reversible mutation places of a loop so writes that run
    /// before them on later iterations still see them.
    pub(crate) fn prearm_loop_places(
        &mut self,
        cond: Option<&Expr>,
        body: &Block,
    ) {
        let saved = self.mut_aliases.clone();
        let saved_bases = self.mut_alias_bases.clone();
        let loop_span = body.span;
        if let Some(cond) = cond {
            self.scan_undo_places_expr(cond, loop_span);
        }
        self.scan_undo_places_stmts(&body.statements, loop_span);
        self.mut_aliases = saved;
        self.mut_alias_bases = saved_bases;
    }

    fn note_undo_place(
        &mut self,
        base: &Expr,
        span: Span,
        loop_span: Span,
    ) {
        let Some(place) = self.method_place(base) else {
            return;
        };
        if let Some(b) = self.resolution.binding(place.root)
            && b.span.file == loop_span.file
            && b.span.start >= loop_span.start
            && b.span.end <= loop_span.end
        {
            return;
        }
        if !self.undoable.iter().any(|(p, _)| *p == place) {
            self.undoable.push((place, span));
        }
    }

    fn scan_undo_places_stmts(
        &mut self,
        statements: &[Stmt],
        loop_span: Span,
    ) {
        for s in statements {
            match s {
                Stmt::Let(l) => {
                    self.scan_undo_places_expr(&l.value, loop_span);
                    self.note_alias(l);
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Post(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => {
                    self.scan_undo_places_expr(e, loop_span)
                }
                Stmt::If(i) => {
                    self.scan_undo_places_expr(&i.cond, loop_span);
                    self.scan_undo_places_stmts(
                        &i.then_block.statements,
                        loop_span,
                    );
                    if let Some(b) = &i.else_block {
                        self.scan_undo_places_stmts(
                            &b.statements,
                            loop_span,
                        );
                    }
                }
                Stmt::While(w) => {
                    self.scan_undo_places_expr(&w.cond, loop_span);
                    self.scan_undo_places_stmts(
                        &w.body.statements,
                        loop_span,
                    );
                }
                Stmt::For(f) => {
                    self.scan_undo_places_expr(&f.source, loop_span);
                    self.scan_undo_places_stmts(
                        &f.body.statements,
                        loop_span,
                    );
                }
                Stmt::Assign(a) => {
                    if let Some(ptr) = &a.deref {
                        self.scan_undo_places_expr(ptr, loop_span);
                    }
                    for step in &a.path {
                        if let Step::Index(e) = step {
                            self.scan_undo_places_expr(e, loop_span);
                        }
                    }
                    self.scan_undo_places_expr(&a.value, loop_span);
                }
                Stmt::Return(r) => {
                    if let Some(e) = &r.value {
                        self.scan_undo_places_expr(e, loop_span);
                    }
                }
                Stmt::Undo(_) | Stmt::Fn(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    fn scan_undo_places_expr(&mut self, e: &Expr, loop_span: Span) {
        if let ExprKind::MethodCall {
            base,
            name,
            name_span,
            args,
        } = &e.kind
            && matches!(name.as_str(), "push~" | "put~")
        {
            self.note_undo_place(base, *name_span, loop_span);
            let _ = args;
        }
        match &e.kind {
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(x) = part {
                        self.scan_undo_places_expr(x, loop_span);
                    }
                }
            }
            ExprKind::Unary { value, .. }
            | ExprKind::Ask(value)
            | ExprKind::Fault(value) => {
                self.scan_undo_places_expr(value, loop_span)
            }
            ExprKind::Member { base, .. } => {
                self.scan_undo_places_expr(base, loop_span)
            }
            ExprKind::Binary { left, right, .. } => {
                self.scan_undo_places_expr(left, loop_span);
                self.scan_undo_places_expr(right, loop_span);
            }
            ExprKind::Index { base, at } => {
                self.scan_undo_places_expr(base, loop_span);
                self.scan_undo_places_expr(at, loop_span);
            }
            ExprKind::Chain { first, rest } => {
                self.scan_undo_places_expr(first, loop_span);
                for (_, x) in rest {
                    self.scan_undo_places_expr(x, loop_span);
                }
            }
            ExprKind::Call { args, .. }
            | ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => {
                for x in args {
                    self.scan_undo_places_expr(x, loop_span);
                }
            }
            ExprKind::Range { start, end } => {
                if let Some(start) = start {
                    self.scan_undo_places_expr(start, loop_span);
                }
                if let Some(end) = end {
                    self.scan_undo_places_expr(end, loop_span);
                }
            }
            ExprKind::CallValue { callee, args }
            | ExprKind::MethodCall {
                base: callee,
                args,
                ..
            } => {
                self.scan_undo_places_expr(callee, loop_span);
                for x in args {
                    self.scan_undo_places_expr(x, loop_span);
                }
            }
            ExprKind::Try { base, fault, .. } => {
                self.scan_undo_places_expr(base, loop_span);
                if let Some(fault) = fault {
                    self.scan_undo_places_expr(fault, loop_span);
                }
            }
            ExprKind::VariantLit { base, fields, .. } => {
                self.scan_undo_places_expr(base, loop_span);
                for (_, _, x) in fields {
                    self.scan_undo_places_expr(x, loop_span);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, _, x) in fields {
                    self.scan_undo_places_expr(x, loop_span);
                }
            }
            ExprKind::Arena(a) => {
                self.scan_undo_places_expr(&a.cap, loop_span);
                self.scan_undo_places_expr(&a.site, loop_span);
                self.scan_undo_places_stmts(
                    &a.body.statements,
                    loop_span,
                );
            }
            ExprKind::Block(b) => {
                self.scan_undo_places_stmts(&b.statements, loop_span)
            }
            ExprKind::ChainCall { base, block, .. } => {
                self.scan_undo_places_expr(base, loop_span);
                self.scan_undo_places_stmts(
                    &block.body.statements,
                    loop_span,
                );
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.scan_undo_places_expr(base, loop_span);
                match &**head {
                    SearchHead::Arg(x) => {
                        self.scan_undo_places_expr(x, loop_span)
                    }
                    SearchHead::Pattern { .. } => {}
                    SearchHead::Bind { cond, .. } => {
                        self.scan_undo_places_expr(cond, loop_span)
                    }
                }
            }
            ExprKind::Match(m) => {
                if !matches!(m.scrutinee.kind, ExprKind::Block(_)) {
                    self.scan_undo_places_expr(&m.scrutinee, loop_span);
                }
                for arm in &m.arms {
                    self.scan_undo_places_expr(&arm.value, loop_span);
                }
            }
            ExprKind::Fn(_)
            | ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Name(_)
            | ExprKind::Empty => {}
        }
    }

    /// Checks reversible collection mutations (`xs.push~(a)`, `m.put~(k, v)`).
    ///
    /// The compiler can roll back `push~` (truncating the list) and `put~` (restoring
    /// the previous value for the key) on empty return from a `~T` function.
    /// Returns the changed place, which the caller tracks after the arguments.
    pub(crate) fn undoable_change(
        &mut self,
        expr_id: NodeId,
        owner: &Ty,
        base: &Expr,
        plain: &str,
        span: Span,
    ) -> Option<PlaceKey> {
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
            return None;
        }
        if self.undo_frames.is_empty()
            && !matches!(self.result, Some(Ty::Optional(..)))
        {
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
        let loop_base = self.undo_frames.last().map_or(0, |f| f.loops);
        let in_loop = self.loops > loop_base;
        if plain == "put" && in_loop {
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
        self.notes
            .place_bases
            .insert(expr_id, self.canonical_base_expr(base));
        let place = self.method_place(base);
        if let Some(place) = &place {
            let dynamic_step = place.steps.iter().any(|s| {
                matches!(s, PlaceStep::DynIndex(_))
            });
            let loop_local_index = place.steps.iter().any(|s| match s {
                PlaceStep::ImmutableIndex(id) => {
                    self.binding_in_current_loop(*id)
                }
                _ => false,
            });
            let loop_local_root =
                self.place_root_binding(base).is_some_and(|id| {
                    self.binding_in_current_loop(id)
                        && (self.mut_aliases.contains_key(&id)
                            || self
                                .resolution
                                .binding(id)
                                .is_some_and(|b| {
                                    matches!(
                                        b.kind,
                                        BindingKind::Iteration
                                            | BindingKind::PatternBinding
                                    )
                                }))
                });
            if plain == "push"
                && in_loop
                && (dynamic_step
                    || loop_local_index
                    || loop_local_root)
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5025,
                        "`push~` on an indexed place inside a loop: each \
                         iteration could hit a different list",
                        span,
                    )
                    .with_help(
                        "use a constant index, move the loop into its \
                         own function with a `~` answer, or write the list \
                         after the loop",
                    ),
                );
            }
            self.notes.places.insert(expr_id, place.clone());
            if plain == "put"
                && let Some(frame) = self.undo_frames.last()
            {
                self.changed_in_undoable(
                    place,
                    span,
                    frame.undoable_len,
                );
            }
        }
        if plain == "put"
            && let Ty::Map(_, value, _) = owner.behind()
        {
            self.notes
                .undo_old
                .insert(expr_id, Ty::optional(value.clone()));
        }
        place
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
            Ty::List(_) => matches!(name, "push" | "pop" | "sort" | "sort_descending"),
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
        self.arguments_change(args, &params);
    }

    fn arguments_change(&mut self, args: &[Expr], params: &[Ty]) {
        for (a, p) in args.iter().zip(params) {
            if !matches!(p, Ty::MutRef(_) | Ty::MutPtr(_)) {
                continue;
            }
            if let Some(place) = self.place_key_expr(a) {
                self.changed_after_undoable(&place, a.span);
            }
        }
    }

    /// Canonicalizes a root binding and path through recorded `MutRef` aliases.
    pub(crate) fn canonical_place_key(
        &self,
        root: BindingId,
        steps: Vec<PlaceStep>,
    ) -> PlaceKey {
        match self.mut_aliases.get(&root) {
            Some(target) => {
                let mut out = target.clone();
                out.steps.extend(steps);
                out
            }
            None => PlaceKey { root, steps },
        }
    }

    /// Rewrites a receiver expression to its canonical root place,
    /// resolving local `MutRef` aliases and pattern-destructured bindings.
    pub(crate) fn canonical_base_expr(&self, e: &Expr) -> Expr {
        match &e.kind {
            ExprKind::Name(_) => {
                if let Some(id) = self.resolution.use_at(e.span)
                    && let Some(base) =
                        self.mut_alias_bases.get(&id)
                {
                    return base.clone();
                }
                e.clone()
            }
            ExprKind::Member {
                base,
                name,
                name_span,
                path,
            } => {
                let base = self.canonical_base_expr(base);
                Expr::with_id(
                    e.id,
                    ExprKind::Member {
                        base: Box::new(base),
                        name: name.clone(),
                        name_span: *name_span,
                        path: *path,
                    },
                    e.span,
                )
            }
            ExprKind::Index { base, at } => {
                let base = self.canonical_base_expr(base);
                Expr::with_id(
                    e.id,
                    ExprKind::Index {
                        base: Box::new(base),
                        at: at.clone(),
                    },
                    e.span,
                )
            }
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let value = self.canonical_base_expr(value);
                Expr::with_id(
                    e.id,
                    ExprKind::Unary {
                        op: UnOp::Deref,
                        value: Box::new(value),
                    },
                    e.span,
                )
            }
            _ => e.clone(),
        }
    }

    /// Canonical receiver expression introduced by a `let` alias
    /// initializer, mirroring [`Self::mut_alias`].
    pub(crate) fn alias_base_expr(
        &self,
        value: &Expr,
        declared: &Ty,
    ) -> Option<Expr> {
        match &value.kind {
            ExprKind::MethodCall {
                base, name, args, ..
            } if args.is_empty() && name == "mut_ref" => {
                Some(self.canonical_base_expr(base))
            }
            ExprKind::Unary {
                op: UnOp::AddrMut,
                value,
            } => Some(self.canonical_base_expr(value)),
            ExprKind::Name(_)
            | ExprKind::Unary {
                op: UnOp::Deref, ..
            } if matches!(declared, Ty::MutRef(_) | Ty::MutPtr(_)) => {
                Some(self.canonical_base_expr(value))
            }
            _ => None,
        }
    }

    /// Classifies one index expression for place keying.
    pub(crate) fn place_step_index(&self, at: &Expr) -> PlaceStep {
        if let Some(text) = const_index_text(at) {
            return PlaceStep::ConstIndex(text);
        }
        if let ExprKind::Name(_) = &at.kind
            && let Some(id) = self.resolution.use_at(at.span)
            && let Some(b) = self.resolution.binding(id)
            && !b.is_mut
            && b.kind != BindingKind::Iteration
        {
            return PlaceStep::ImmutableIndex(id);
        }
        PlaceStep::DynIndex(at.id.0)
    }

    /// Whether `id` is declared inside a loop body of the current
    /// transactional frame (every loop opened since that frame's entry).
    pub(crate) fn binding_in_current_loop(&self, id: BindingId) -> bool {
        let base = self
            .undo_frames
            .last()
            .map_or(0, |frame| frame.loop_scopes_len);
        let Some(binding) = self.resolution.binding(id) else {
            return false;
        };
        self.loop_scopes[base.min(self.loop_scopes.len())..]
            .iter()
            .any(|&loop_scope| {
                self.resolution.scope_contains(loop_scope, binding.scope)
            })
    }

    /// Root binding of a place expression, before alias canonicalization.
    pub(crate) fn place_root_binding(&self, e: &Expr) -> Option<BindingId> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => self.place_root_binding(value),
            ExprKind::Name(_) => self.resolution.use_at(e.span),
            ExprKind::Member { base, .. } => {
                self.place_root_binding(base)
            }
            ExprKind::Index { base, .. } => {
                self.place_root_binding(base)
            }
            _ => None,
        }
    }

    /// Records aliases for bindings introduced by a pattern over a place.
    pub(crate) fn register_pattern_aliases(
        &mut self,
        pattern: &Pattern,
        subject: &Option<PlaceKey>,
        subject_expr: &Expr,
    ) {
        if let Some(place) = subject {
            let base = self.canonical_base_expr(subject_expr);
            self.register_pattern_alias_walk(pattern, place, &base);
        }
    }

    fn register_pattern_alias_walk(
        &mut self,
        pattern: &Pattern,
        subject: &PlaceKey,
        base: &Expr,
    ) {
        match pattern {
            Pattern::Typed {
                name, name_span, ..
            }
            | Pattern::Bind {
                name, span: name_span, ..
            } => {
                if let Some(id) =
                    self.resolution.declared_at(*name_span, name)
                {
                    self.mut_aliases.insert(id, subject.clone());
                    self.mut_alias_bases.insert(id, base.clone());
                }
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    let mut place = subject.clone();
                    place.steps.push(PlaceStep::Field(f.name.clone()));
                    let field_expr = Expr::with_id(
                        NodeId::DUMMY,
                        ExprKind::Member {
                            base: Box::new(base.clone()),
                            name: f.name.clone(),
                            name_span: f.name_span,
                            path: false,
                        },
                        f.name_span,
                    );
                    self.register_pattern_alias_walk(
                        &f.pattern,
                        &place,
                        &field_expr,
                    );
                }
            }
            Pattern::VariantWith { args, .. } => {
                for a in args {
                    self.register_pattern_alias_walk(a, subject, base);
                }
            }
            Pattern::Fault { inner, .. } => {
                self.register_pattern_alias_walk(inner, subject, base);
            }
            Pattern::Wildcard
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Absent(_)
            | Pattern::Unit(_) => {}
        }
    }

    /// Computes the binding-keyed place of a place expression (`xs[i].f`, `(*p)`).
    pub(crate) fn place_key_expr(&self, e: &Expr) -> Option<PlaceKey> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => self.place_key_expr(value),
            ExprKind::Name(_) => {
                let id = self.resolution.use_at(e.span)?;
                Some(self.canonical_place_key(id, Vec::new()))
            }
            ExprKind::Member { base, name, .. } => {
                let mut key = self.place_key_expr(base)?;
                key.steps.push(PlaceStep::Field(name.clone()));
                Some(key)
            }
            ExprKind::Index { base, at } => {
                let mut key = self.place_key_expr(base)?;
                key.steps.push(self.place_step_index(at));
                Some(key)
            }
            _ => None,
        }
    }

    /// Computes the binding-keyed place of an assignment target.
    pub(crate) fn place_key_assign(&self, a: &AssignStmt) -> Option<PlaceKey> {
        if let Some(ptr) = &a.deref {
            let mut key = self.place_key_expr(ptr)?;
            for step in &a.path {
                match step {
                    Step::Field(f, _) => {
                        key.steps.push(PlaceStep::Field(f.clone()))
                    }
                    Step::Index(at) => {
                        key.steps.push(self.place_step_index(at))
                    }
                }
            }
            return Some(key);
        }
        let root = self.resolution.use_at(a.name_span)?;
        let mut steps = Vec::new();
        for step in &a.path {
            match step {
                Step::Field(f, _) => steps.push(PlaceStep::Field(f.clone())),
                Step::Index(at) => steps.push(self.place_step_index(at)),
            }
        }
        Some(self.canonical_place_key(root, steps))
    }

    /// Returns the canonical place for a method receiver (`(*p)` resolves to
    /// the same place as `p`).
    pub(crate) fn method_place(&self, e: &Expr) -> Option<PlaceKey> {
        self.place_key_expr(e)
    }

    /// Formats a place for diagnostics using its root binding name.
    pub(crate) fn place_label(&self, key: &PlaceKey) -> String {
        let mut out = self
            .resolution
            .binding(key.root)
            .map(|b| b.name.clone())
            .unwrap_or_else(|| "?".to_string());
        for step in &key.steps {
            match step {
                PlaceStep::Field(name) => {
                    out.push_str("::");
                    out.push_str(name);
                }
                PlaceStep::ConstIndex(text) => {
                    out.push('[');
                    out.push_str(text);
                    out.push(']');
                }
                PlaceStep::ImmutableIndex(_) => out.push_str("[]"),
                PlaceStep::DynIndex(_) => out.push_str("[]"),
            }
        }
        out
    }

    /// Whether a place's root binding is the cell handler's `state` receiver.
    pub(crate) fn is_state_key(&self, key: &PlaceKey) -> bool {
        self.resolution.binding(key.root).is_some_and(|b| {
            b.kind == BindingKind::Receiver && b.name == "state"
        })
    }

    /// Extracts the aliased place from an initializer (`log.mut_ref()`, `&mut log`,
    /// `view`). Returns `None` for other expressions.
    pub(crate) fn mut_alias(
        &self,
        value: &Expr,
        declared: &Ty,
    ) -> Option<PlaceKey> {
        match &value.kind {
            ExprKind::MethodCall {
                base, name, args, ..
            } if args.is_empty() && name == "mut_ref" => {
                self.method_place(base)
            }
            ExprKind::Unary {
                op: UnOp::AddrMut,
                value,
            } => self.method_place(value),
            ExprKind::Name(_)
            | ExprKind::Unary {
                op: UnOp::Deref, ..
            } if matches!(declared, Ty::MutRef(_) | Ty::MutPtr(_)) => {
                self.method_place(value)
            }
            _ => None,
        }
    }

    pub(crate) fn changed_after_undoable(&mut self, place: &PlaceKey, span: Span) {
        let limit = self.undoable.len();
        self.changed_in_undoable(place, span, limit);
    }

    /// Reports a non-reversible change to a place tracked by an enclosing
    /// frame (only the first `limit` undoable places are considered).
    pub(crate) fn changed_in_undoable(
        &mut self,
        place: &PlaceKey,
        span: Span,
        limit: usize,
    ) {
        let hit = self.undoable[..limit.min(self.undoable.len())]
            .iter()
            .find(|(p, _)| p.overlaps(place));
        let Some((undone, at)) = hit.cloned() else {
            return;
        };
        let name = self.place_label(&undone);
        self.sink.push(
            Diagnostic::error(
                codes::E5024,
                format!(
                    "`{name}` changes without `~` after an undoable \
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
            &mut Walk::default(),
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
            matches!(t, Ty::Fn(sig) if sig.may_capture())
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
    pub(crate) fn inline(&self, ty: &Ty, seen: &mut Walk) -> bool {
        self.layout.inline(ty, seen)
    }

    /// Finds a self-referential type inside `ty` (such as `next as ~Node` or
    /// `kids as List<Tree>`), returning the name of the recursive type.
    pub(crate) fn ring_in(
        ty: &Ty,
        types: &HashMap<String, TypeInfo>,
        payloads: &Payloads,
        seen: &mut Walk,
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
                let fields = variant_fields(payloads, name)
                    .map(|(_, t)| t.clone())
                    .collect();
                (name.clone(), fields)
            }
            _ => return None,
        };
        if seen.finished(ty) {
            return None;
        }
        if seen.repeats(ty) {
            return Some(name);
        }
        seen.enter(ty);
        let found = fields
            .iter()
            .find_map(|f| Checker::ring_in(f, types, payloads, seen));
        seen.leave();
        found
    }

    /// Returns whether a value type supports `.copy()`. Entities and cells do not
    /// have value copies; new instances are created through constructors.
    pub(crate) fn has_copy(&self, owner: &Ty) -> bool {
        match owner {
            Ty::Str | Ty::Fn(_) | Ty::Var(_) => true,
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
        if !through || self.inline(item, &mut Walk::default()) {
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
                && !self.inline(&item, &mut Walk::default())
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
                && !self.inline(&value, &mut Walk::default())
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
                    if matches!(owner, Ty::Var(_)) {
                        format!("`{}` has no such method", owner.name())
                    } else {
                        format!("`{}` has no methods", owner.name())
                    },
                    span,
                )
                .with_note(if matches!(owner, Ty::Var(_)) {
                    "a value of a type parameter has one method, \
                     `copy()` without arguments, and it needs `copyable`"
                } else {
                    "methods exist on lists, maps, `struct` and \
`entity`"
                }),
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
        self.arguments_change(args, params);
        for (a, want) in args.iter().zip(params.iter()) {
            if let Some(actual) = self.arg_expr(a, Some(want)) {
                let actual = if reads {
                    actual.behind().clone()
                } else {
                    actual
                };
                if !self.takes(&actual, want, a.id, a.span) {
                    let said = Diagnostic::error(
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
                    );
                    if let Some(said) =
                        self.mismatch(said, a, &actual, want)
                    {
                        self.sink.push(said);
                    }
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
            matches!(t, Ty::Fn(sig) if sig.may_capture())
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
        self.caps = HashMap::new();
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
            let results = d.make.iter().filter_map(|m| m.named_faults()).chain(
                d.methods.iter().filter_map(|m| m.result.as_ref()),
            );
            for name in results {
                written.push((name, name.span));
            }
            for (name, span) in written {
                let generics = self.generics.clone();
                let Some(ty) = resolve_in(
                    name, self.enums, self.types, &generics, &[],
                ) else {
                    continue;
                };
                if holds_ref(&ty, &self.tables()) {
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
            let mut replaces = false;
            let leaves = expr_where(default, &mut |e| match &e.kind {
                ExprKind::Try { question, .. } => {
                    replaces = question.is_some();
                    Some(e.span)
                }
                _ => None,
            });
            if let Some(at) = leaves {
                let says = if replaces {
                    "a field default cannot leave the function with `?`"
                } else {
                    "a field default cannot leave with `.or_return()`"
                };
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
        self.mut_alias_bases.clear();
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
                            "a transaction belongs to a cell, but `{}` \
                             is `{}`",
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
            let writes = m.writes
                || m.atomic
                || self.receiver_writes(&owner)
                || m.params.iter().any(|p| {
                    resolve_in(
                        &p.ty,
                        self.enums,
                        self.types,
                        &self.generics,
                        &[],
                    )
                    .is_some_and(|ty| self.may_write(&ty, &self.caps))
                });
            self.notes.ensures.0.insert(
                format!("{}.{}", d.name, m.name),
                Contract { writes, ..Contract::default() },
            );
            self.in_atomic = m.atomic;
            let atomic_key = (m.atomic && d.kind == TypeKind::Cell)
                .then(|| format!("{}.{}", d.name, m.name));
            self.with_receiver(
                owner.clone(),
                m.writes,
                &m.params,
                result,
                &m.body.statements,
                atomic_key.as_deref(),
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
        if name == "_" {
            self.wildcard_read(span);
            return;
        }
        let mut said = Diagnostic::error(
            codes::E3001,
            format!("name `{name}` is not declared"),
            span,
        );
        said = match name {
            "print" => said.with_help(
                "`print` is a function of `std::io`: `use std::io;` \
                 and `io::print(\"...\")`",
            ),
            "bytes" => said.with_help("write `Resource::bytes(...)`"),
            _ => said,
        };
        self.sink.push(match self.making.is_some() && name == "state" {
            true => said.with_note(
                "in `make` there is no `state` yet: build the value \
                 with a literal, `State { ... }`",
            ),
            false => said,
        });
    }

    /// Reports a read of the wildcard `_`, which holds no value.
    pub(crate) fn wildcard_read(&mut self, span: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E3001,
                "`_` holds no value",
                span,
            )
            .with_label("`_` is a wildcard, not a name")
            .with_help(
                "name the value, or drop a result with `f()~;`",
            ),
        );
    }

    /// Checks a `make` constructor: returns its own type, `~` of it, or its type
    /// with named faults, produces a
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
        match (&own, &written) {
            (Some(o), Some(w)) if o == w => return Some(owner.clone()),
            (Some(o), Some(Ty::Optional(inner, faults))) if *o == **inner => {
                return Some(Ty::Optional(
                    Box::new(owner.clone()),
                    faults.clone(),
                ));
            }
            _ => {}
        }
        let at = m.result.as_ref().map_or(m.span, |ty| ty.span);
        if written.is_none() && m.named_faults().is_some() {
            for fault in m.faults().filter(|ty| resolve(ty).is_none()) {
                self.sink.error(
                    codes::E4002,
                    format!("unknown type `{fault}`"),
                    fault.span,
                );
            }
            return Some(Ty::optional(owner.clone()));
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4037,
                format!(
                    "the constructor of `{}` gives `State`, \
                     `~State`, or `State ~ Fault`",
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
        atomic_key: Option<&str>,
    ) {
        let saved = std::mem::replace(&mut self.result, result);
        let saved_undos = std::mem::replace(
            &mut self.top_undos,
            Self::top_level_undos(body),
        );
        let saved_undoable = std::mem::take(&mut self.undoable);
        let saved_frames_local = std::mem::take(&mut self.undo_frames);
        self.mut_aliases.clear();
        self.mut_alias_bases.clear();
        self.scopes.push(HashMap::new());
        self.bind_here("state", owner, BindKind::Receiver);
        if let Some(b) =
            self.scopes.last_mut().and_then(|s| s.get_mut("state"))
        {
            b.is_mut = writes;
        }
        self.bind_params(params);
        self.block(body);
        if let Some(key) = atomic_key {
            self.check_atomic_protected(key, body);
        }
        self.scopes.pop();
        self.result = saved;
        self.top_undos = saved_undos;
        self.undoable = saved_undoable;
        self.undo_frames = saved_frames_local;
    }
}
