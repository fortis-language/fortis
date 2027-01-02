use std::collections::HashSet;

use fortis_diagnostics::FileId;
use fortis_tree::walk;

use super::*;

/// Validates allowed types and expression forms for constants before evaluation.
pub(super) fn check_consts(
    program: &Program,
    resolution: &Resolution,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    sink: &mut Sink,
) -> HashMap<String, Binding> {
    let mut known = HashMap::new();
    let mut names = BTreeSet::new();
    for c in &program.consts {
        if !names.insert((c.name_span.file, &c.name)) {
            sink.error(
                codes::E9004,
                format!("constant `{}` is already declared", c.name),
                c.name_span,
            );
            continue;
        }
        let Some(ty) = resolve_ty(&c.ty, enums, types) else {
            sink.error(
                codes::E4002,
                format!("unknown type `{}`", c.ty),
                c.ty.span,
            );
            known.insert(
                c.name.clone(),
                Binding {
                    ty: Ty::Unit,
                    is_mut: false,
                    kind: BindKind::Refused,
                    fault_arm: None,
                },
            );
            continue;
        };
        let is_text = |t: &Ty| matches!(t, Ty::Text);
        if !reaches(&ty, types, payloads, &is_text)
            && !constant_type(&ty, types, payloads, &mut Walk::default())
        {
            sink.error(
                codes::E9009,
                format!(
                    "constant type `{}` is not allowed: it must be \
                     an immutable value without runtime resources or \
                     an opaque cause",
                    c.ty
                ),
                c.ty.span,
            );
        }
        before_run(
            &c.value,
            &known,
            &BTreeSet::new(),
            program,
            resolution,
            sink,
            &mut BTreeSet::new(),
            c.name_span.file,
        );
        known.insert(
            c.name.clone(),
            Binding {
                ty,
                is_mut: false,
                kind: BindKind::Const,
                fault_arm: None,
            },
        );
    }
    known
}

fn constant_type(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    seen: &mut Walk,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Float(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Resource => true,
        // A constant keeps only the cause of an absence, not a named fault.
        Ty::Optional(inner, faults) if faults.is_unnamed_only() => {
            constant_type(inner, types, payloads, seen)
        }
        Ty::Data(name, args) => {
            if seen.met(ty) {
                return true;
            }
            if seen.repeats(ty) {
                return false;
            }
            let Some(info) = types.get(name) else {
                return false;
            };
            if info.kind != TypeKind::Struct {
                return false;
            }
            let bound = info
                .generics
                .iter()
                .cloned()
                .zip(args.iter().cloned())
                .collect();
            seen.enter(ty);
            let allowed =
                info.fields.iter().all(|(_, field, mutable)| {
                    !mutable
                        && constant_type(
                            &Checker::substitute(field, &bound),
                            types,
                            payloads,
                            seen,
                        )
                });
            seen.leave();
            allowed
        }
        Ty::Enum(name) => {
            if seen.met(ty) {
                return true;
            }
            seen.enter(ty);
            let allowed = variant_fields(payloads, name).all(|(_, field)| {
                constant_type(field, types, payloads, seen)
            });
            seen.leave();
            allowed
        }
        _ => false,
    }
}

fn before_run(
    e: &Expr,
    known: &HashMap<String, Binding>,
    locals: &BTreeSet<String>,
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
    defaults: &mut BTreeSet<String>,
    current_file: FileId,
) {
    let visit = |e: &Expr,
                 sink: &mut Sink,
                 defaults: &mut BTreeSet<String>| {
        before_run(
            e, known, locals, program, resolution, sink, defaults,
            current_file,
        )
    };
    let enum_base = |e: &Expr| {
        matches!(&e.kind, ExprKind::Name(n)
            if program.enums.iter().any(|d| &d.name == n))
    };
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty => {}
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    visit(e, sink, defaults);
                }
            }
        }
        ExprKind::Name(name) => {
            if !known.contains_key(name) && !locals.contains(name) {
                sink.push(
                    Diagnostic::error(
                        codes::E9007,
                        format!(
                            "`{name}` is not a constant declared above"
                        ),
                        e.span,
                    )
                    .with_note(
                        "only what is declared earlier is known \
                         before run",
                    ),
                );
            }
        }
        ExprKind::Unary { value, .. } => visit(value, sink, defaults),
        ExprKind::Binary { left, right, .. } => {
            visit(left, sink, defaults);
            visit(right, sink, defaults);
        }
        ExprKind::Chain { first, rest } => {
            visit(first, sink, defaults);
            for (_, value) in rest {
                visit(value, sink, defaults);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            let pure = callee == "Resource::bytes"
                || crate::is_pure_primitive(callee)
                || program.functions.iter().any(|f| {
                    &f.name == callee
                        && crate::declared_effects(f)
                            .iter()
                            .any(|(p, _)| p == "pure")
                });
            if !pure {
                sink.push(
                    Diagnostic::error(
                        codes::E9008,
                        format!("`{callee}` is not declared `pure`"),
                        e.span,
                    )
                    .with_note(
                        "before run, only ordinary functions with a \
                         checked `pure` contract are called",
                    ),
                );
            }
            if pure && callee != "Resource::bytes" {
                check_indirect_consts(
                    callee, program, resolution, current_file, known,
                    e.span, sink,
                );
            }
            for arg in args {
                visit(arg, sink, defaults);
            }
        }
        ExprKind::Member { base, .. } => {
            if !enum_base(base) {
                visit(base, sink, defaults);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            if !enum_base(base) {
                visit(base, sink, defaults);
            }
            for (_, _, value) in fields {
                visit(value, sink, defaults);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            for (_, _, value) in fields {
                visit(value, sink, defaults);
            }
            if defaults.insert(name.clone()) {
                if let Some(decl) =
                    program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                before_run(
                                    value,
                                    known,
                                    &BTreeSet::new(),
                                    program,
                                    resolution,
                                    sink,
                                    defaults,
                                    current_file,
                                );
                            }
                        }
                    }
                }
                defaults.remove(name);
            }
        }
        ExprKind::Match(m) => {
            visit(&m.scrutinee, sink, defaults);
            for arm in &m.arms {
                let mut bound = locals.clone();
                arm.pattern.visit_exprs(&mut |e| {
                    let is_enum =
                        matches!(arm.pattern, Pattern::VariantWith { .. })
                            && enum_base(e);
                    if !is_enum {
                        visit(e, sink, defaults);
                    }
                });
                for (name, _) in arm.pattern.bindings() {
                    bound.insert(name);
                }
                before_run(
                    &arm.value, known, &bound, program, resolution,
                    sink, defaults, current_file,
                );
            }
        }
        ExprKind::ChainCall { op, .. } => {
            later(&format!("`.{}`", op.name()), e.span, sink)
        }
        ExprKind::MethodCall { name, .. } => {
            later(&format!("`.{name}(...)`"), e.span, sink)
        }
        ExprKind::Try { question, .. } => {
            let said = if question.is_some() {
                "`?`"
            } else {
                "`.or_return()`"
            };
            later(said, e.span, sink)
        }
        ExprKind::Arena(_) => later("`arena`", e.span, sink),
        _ => sink.push(
            Diagnostic::error(
                codes::E9003,
                "this expression is not computed before run",
                e.span,
            )
            .with_note(
                "allowed: immutable values, operations on them and \
                 ordinary `pure` functions",
            ),
        ),
    }
}

/// Checks constants read by a `pure` function in the same file.
fn check_indirect_consts(
    callee: &str,
    program: &Program,
    resolution: &Resolution,
    current_file: FileId,
    known: &HashMap<String, Binding>,
    at: Span,
    sink: &mut Sink,
) {
    let known_names: HashSet<&str> =
        known.keys().map(String::as_str).collect();
    scan_indirect_call(
        callee,
        program,
        resolution,
        None,
        current_file,
        &known_names,
        at,
        sink,
    );
}

/// Post-type-inference pass checking indirect constant reads through method
/// calls (which require the inferred receiver type).
pub(super) fn check_indirect_method_consts(
    program: &Program,
    resolution: &Resolution,
    typed: &Types,
    sink: &mut Sink,
) {
    let mut known: HashSet<&str> = HashSet::new();
    let mut seen_decls: BTreeSet<(FileId, &str)> = BTreeSet::new();
    for c in &program.consts {
        if !seen_decls.insert((c.name_span.file, &c.name)) {
            continue;
        }
        let mut defaults = BTreeSet::new();
        scan_const_value_calls(
            &c.value,
            program,
            resolution,
            typed,
            c.name_span.file,
            &known,
            &mut defaults,
            sink,
        );
        known.insert(&c.name);
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_const_value_calls(
    e: &Expr,
    program: &Program,
    resolution: &Resolution,
    typed: &Types,
    current_file: FileId,
    known: &HashSet<&str>,
    defaults: &mut BTreeSet<String>,
    sink: &mut Sink,
) {
    walk::expression_with(e, &mut |sub| match &sub.kind {
        ExprKind::Call { callee, .. } => {
            let pure = callee != "Resource::bytes"
                && !crate::is_pure_primitive(callee)
                && program.functions.iter().any(|f| {
                    &f.name == callee
                        && crate::declared_effects(f)
                            .iter()
                            .any(|(p, _)| p == "pure")
                });
            if pure {
                scan_indirect_call(
                    callee,
                    program,
                    resolution,
                    Some(typed),
                    current_file,
                    known,
                    sub.span,
                    sink,
                );
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            if defaults.insert(name.clone()) {
                if let Some(decl) =
                    program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                scan_const_value_calls(
                                    value,
                                    program,
                                    resolution,
                                    typed,
                                    current_file,
                                    known,
                                    defaults,
                                    sink,
                                );
                            }
                        }
                    }
                }
                defaults.remove(name);
            }
        }
        _ => {}
    });
}

#[allow(clippy::too_many_arguments)]
fn scan_indirect_call(
    callee: &str,
    program: &Program,
    resolution: &Resolution,
    typed: Option<&Types>,
    current_file: FileId,
    known: &HashSet<&str>,
    at: Span,
    sink: &mut Sink,
) {
    let Some(f) = program
        .functions
        .iter()
        .find(|f| f.name == callee && f.name_span.file == current_file)
    else {
        return;
    };
    let nested = Nested::collect(program, resolution);
    ConstScan {
        program,
        resolution,
        typed,
        file: current_file,
        known,
        at,
        visited: HashSet::new(),
        reported: HashSet::new(),
        defaults: HashSet::new(),
        nested,
    }
    .reads_consts(f, sink);
}

type SpanKey = (u32, u32, u32);

fn span_key(span: Span) -> SpanKey {
    (span.file, span.start, span.end)
}

/// Bodies of nested functions and closures in the program, keyed so the
/// constant scan enters only those reachable from a call or value use.
struct Nested {
    bodies: Vec<Span>,
    by_binding: HashMap<BindingId, Span>,
    closure_lets: HashMap<SpanKey, BindingId>,
}

impl Nested {
    fn collect(program: &Program, resolution: &Resolution) -> Self {
        let mut nested = Self {
            bodies: Vec::new(),
            by_binding: HashMap::new(),
            closure_lets: HashMap::new(),
        };
        walk::blocks(program, &mut |block| {
            for stmt in &block.statements {
                match stmt {
                    Stmt::Fn(f) => {
                        nested.bodies.push(f.body.span);
                        if let Some(id) =
                            resolution.declared_at(f.name_span, &f.name)
                        {
                            nested.by_binding.insert(id, f.body.span);
                        }
                    }
                    Stmt::Let(l) => {
                        if let ExprKind::Fn(f) = &l.value.kind
                            && let Some(id) =
                                resolution.declared_at(l.name_span, &l.name)
                        {
                            nested.by_binding
                                .insert(id, f.function.body.span);
                            nested.closure_lets
                                .insert(span_key(l.value.span), id);
                        }
                    }
                    _ => {}
                }
            }
        });
        walk::expressions(program, &mut |e| {
            if let ExprKind::Fn(f) = &e.kind {
                nested.bodies.push(f.function.body.span);
            }
        });
        nested
    }
}

fn bodies_region(bodies: &[Span], at: Span) -> Option<Span> {
    bodies
        .iter()
        .copied()
        .filter(|body| {
            body.file == at.file
                && body.start <= at.start
                && at.end <= body.end
        })
        .min_by_key(|body| body.end - body.start)
}

fn in_region(
    bodies: &[Span],
    active: &HashSet<SpanKey>,
    at: Span,
) -> bool {
    bodies_region(bodies, at)
        .is_none_or(|body| active.contains(&span_key(body)))
}

struct ConstScan<'a> {
    program: &'a Program,
    resolution: &'a Resolution,
    typed: Option<&'a Types>,
    file: FileId,
    known: &'a HashSet<&'a str>,
    at: Span,
    visited: HashSet<String>,
    reported: HashSet<String>,
    defaults: HashSet<String>,
    nested: Nested,
}

impl<'a> ConstScan<'a> {
    fn active_bodies(
        &self,
        statements: &[Stmt],
        bodies: &[Span],
    ) -> HashSet<SpanKey> {
        let mut active = HashSet::new();
        loop {
            let before = active.len();
            walk::statements_with(statements, &mut |e| {
                if !in_region(bodies, &active, e.span) {
                    return;
                }
                match &e.kind {
                    ExprKind::Fn(f) => {
                        if !self
                            .nested
                            .closure_lets
                            .contains_key(&span_key(e.span))
                        {
                            active.insert(span_key(f.function.body.span));
                        }
                    }
                    ExprKind::Name(_) => {
                        if let Some(id) = self.resolution.use_at(e.span)
                            && let Some(body) =
                                self.nested.by_binding.get(&id)
                        {
                            active.insert(span_key(*body));
                        }
                    }
                    ExprKind::Call { callee, .. } => {
                        let head = Expr::call_head(callee, e.span);
                        if let Some(id) = self.resolution.use_at(head.span)
                            && let Some(body) =
                                self.nested.by_binding.get(&id)
                        {
                            active.insert(span_key(*body));
                        }
                    }
                    _ => {}
                }
            });
            if active.len() == before {
                return active;
            }
        }
    }

    fn walk_body(&mut self, statements: &[Stmt], label: &str, sink: &mut Sink) {
        let (Some(first), Some(last)) = (statements.first(), statements.last())
        else {
            return;
        };
        let (first, last) = (first.span(), last.span());
        let bodies: Vec<Span> = self
            .nested
            .bodies
            .iter()
            .copied()
            .filter(|body| {
                body.file == first.file
                    && first.start <= body.start
                    && body.end <= last.end
            })
            .collect();
        let active = self.active_bodies(statements, &bodies);
        walk::statements_with(statements, &mut |e| {
            if !in_region(&bodies, &active, e.span) {
                return;
            }
            self.check_expr(e, label, sink);
        });
    }

    /// Walks the body, `requires` clauses, and same-file calls of `f` to detect
    /// constant reads.
    fn reads_consts(&mut self, f: &Function, sink: &mut Sink) {
        if !self.visited.insert(format!("fn:{}", f.name)) {
            return;
        }
        for req in &f.requires {
            walk::expression_with(req, &mut |e| {
                self.check_expr(e, &f.name, sink);
            });
        }
        self.walk_body(&f.body.statements, &f.name, sink);
    }

    fn reads_make(
        &mut self,
        owner: &str,
        body: &Block,
        sink: &mut Sink,
    ) {
        if !self.visited.insert(format!("make:{owner}")) {
            return;
        }
        self.walk_body(&body.statements, owner, sink);
    }

    fn reads_method(
        &mut self,
        owner: &str,
        method: &str,
        body: &Block,
        sink: &mut Sink,
    ) {
        let key = format!("method:{owner}.{method}");
        if !self.visited.insert(key) {
            return;
        }
        let label = format!("{owner}.{method}");
        self.walk_body(&body.statements, &label, sink);
    }

    fn method_owner(&self, base: &Expr) -> Option<&'a TypeDecl> {
        let typed = self.typed?;
        let mut ty = typed.get(base.id)?;
        while let Ty::Ptr(inner) | Ty::MutPtr(inner) = ty
        {
            ty = inner;
        }
        let owner = match ty.behind() {
            Ty::Data(n, _) | Ty::Cell(n) | Ty::Addr(n) => n,
            _ => return None,
        };
        self.program
            .types
            .iter()
            .find(|d| d.name == *owner && d.name_span.file == self.file)
    }

    fn check_expr(&mut self, e: &Expr, fn_name: &str, sink: &mut Sink) {
        match &e.kind {
            ExprKind::Name(n) => {
                let is_const = self
                    .resolution
                    .use_at(e.span)
                    .and_then(|id| self.resolution.binding(id))
                    .is_some_and(|b| {
                        b.kind == fortis_tree::BindingKind::Constant
                    });
                let constant = self.program.consts.iter().any(|k| {
                    k.name == *n && k.name_span.file == self.file
                });
                if !is_const
                    || self.known.contains(n.as_str())
                    || !constant
                    || !self.reported.insert(n.clone())
                {
                    return;
                }
                let expected_msg =
                    format!("`{n}` is not a constant declared above");
                if sink.diagnostics().iter().any(|d| {
                    d.code == codes::E9007
                        && d.span() == Some(self.at)
                        && d.message == expected_msg
                }) {
                    return;
                }
                sink.push(
                    Diagnostic::error(
                        codes::E9007,
                        expected_msg,
                        self.at,
                    )
                    .with_note(format!(
                        "`{fn_name}` reads constant `{n}`, which is \
                         not declared above"
                    )),
                );
            }
            ExprKind::Call { callee, .. } => {
                if callee == "Resource::bytes"
                    || crate::is_pure_primitive(callee)
                {
                    return;
                }
                if let Some(g) = self.program.functions.iter().find(|g| {
                    &g.name == callee && g.name_span.file == self.file
                }) {
                    self.reads_consts(g, sink);
                    return;
                }
                if let Some(decl) = self.program.types.iter().find(|d| {
                    &d.name == callee && d.name_span.file == self.file
                }) {
                    if let Some(make) = &decl.make {
                        self.reads_make(&decl.name, &make.body, sink);
                    }
                }
            }
            ExprKind::MethodCall { base, name, .. } => {
                if let Some(decl) = self.method_owner(base) {
                    if let Some(method) =
                        decl.methods.iter().find(|m| &m.name == name)
                    {
                        self.reads_method(
                            &decl.name,
                            &method.name,
                            &method.body,
                            sink,
                        );
                    }
                }
            }
            ExprKind::StructLit { name, fields, .. } => {
                if !self.defaults.insert(name.clone()) {
                    return;
                }
                if let Some(decl) =
                    self.program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                walk::expression_with(
                                    value,
                                    &mut |sub| {
                                        self.check_expr(
                                            sub, fn_name, sink,
                                        );
                                    },
                                );
                            }
                        }
                    }
                }
                self.defaults.remove(name);
            }
            _ => {}
        }
    }
}

/// Reports an expression form that can only be evaluated at runtime.
fn later(form: &str, at: Span, sink: &mut Sink) {
    sink.push(
        Diagnostic::error(
            codes::E9003,
            format!("{form} is not computed before run"),
            at,
        )
        .with_note(
            "compute it at run time: in `main` or in a function that \
             `main` calls",
        ),
    );
}
