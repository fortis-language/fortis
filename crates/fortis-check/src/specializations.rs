//! Cap on monomorphized specializations of generic functions for codegen.
//!
//! Matches `COPIES` in `fortis/src/bodies.rs`. The limit is a language rule
//! rather than a backend quirk: exceeding it fails consistently with a single
//! diagnostic across all modes instead of silently dropping a function.
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use fortis_diagnostics::{codes, Diagnostic, Sink, Span};
use fortis_tree::{
    BinOp, Block, Caps, Expr, ExprKind, NodeId, Pattern, Program, TypeExpr, UnOp,
    walk,
};

use crate::{
    boxed_field_diagnostic, capabilities, substituted, Instances, Layout, Tables,
    Ty, Types,
};

/// Matches `COPIES` in `fortis/src/bodies.rs`.
pub const MAX_SPECIALIZATIONS: usize = 256;

/// Maximum distinct named fault types the program may contain.
pub const MAX_FAULT_TYPES: usize = 32_768;

/// Generic body paired with its declared parameter types and bounds.
struct Generic<'a> {
    /// Written parameter types for a function, method, constructor, or nested
    /// function, including declarations nested inside bodies.
    params: Vec<(&'a TypeExpr, Span)>,
    /// Written result type, if any.
    result: Option<&'a TypeExpr>,
    /// Type parameter names referenced in `params`.
    generics: Vec<String>,
    /// Declared capability bounds for those type parameters.
    bounds: Vec<(String, Caps)>,
    requires: &'a [Expr],
    body: &'a Block,
}

/// Collects unique resolved named fault types across the program.
struct FaultTypes<'a> {
    keys: BTreeSet<String>,
    expanded: HashSet<String>,
    active: HashSet<String>,
    overflow: Option<Span>,
    limit: usize,
    layout: &'a Layout,
    program: &'a Program,
    tables: &'a Tables<'a>,
}

impl<'a> FaultTypes<'a> {
    fn record(&mut self, key: String, at: Span) {
        if self.keys.insert(key)
            && self.keys.len() > self.limit
            && self.overflow.is_none()
        {
            self.overflow = Some(at);
        }
    }

    fn walk(&mut self, ty: &Ty, at: Span) {
        match ty {
            Ty::Optional(inner, faults) => {
                for atom in faults.types() {
                    if !atom.mentions_var(None) {
                        self.record(atom.key(), at);
                    }
                    self.walk(atom, at);
                }
                self.walk(inner, at);
            }
            Ty::List(t)
            | Ty::Span(t)
            | Ty::MutSpan(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => self.walk(t, at),
            Ty::Map(k, v, _) => {
                self.walk(k, at);
                self.walk(v, at);
            }
            Ty::Data(name, args) => {
                for arg in args {
                    self.walk(arg, at);
                }
                if ty.mentions_var(None) {
                    return;
                }
                if self.active.contains(name)
                    || !self.expanded.insert(ty.key())
                {
                    return;
                }
                if let Some(fields) = self.layout.field_types(ty) {
                    self.active.insert(name.clone());
                    for (_, field) in fields {
                        self.walk(&field, at);
                    }
                    self.active.remove(name);
                }
            }
            Ty::Enum(name) => {
                if !self.expanded.insert(format!("enum:{name}")) {
                    return;
                }
                let Some(decl) = self
                    .program
                    .enums
                    .iter()
                    .find(|e| e.name == *name)
                else {
                    return;
                };
                for variant in &decl.variants {
                    if let Some(fields) = self
                        .layout
                        .variant_types(name, &variant.name)
                    {
                        for (_, field) in fields {
                            self.walk(&field, at);
                        }
                    }
                }
            }
            Ty::Fn(sig) => {
                for param in &sig.params {
                    self.walk(param, at);
                }
                if let Some(result) = &sig.result {
                    self.walk(result, at);
                }
            }
            _ => {}
        }
    }

    fn ty(&mut self, ty: &Ty, at: Span) {
        self.walk(ty, at);
    }

    fn texpr(
        &mut self,
        tex: &TypeExpr,
        generics: &[String],
        bound: Option<&HashMap<String, Ty>>,
        at: Span,
    ) {
        let Some(mut ty) = crate::resolve_in(
            tex,
            self.tables.enums,
            self.tables.types,
            generics,
            &[],
        ) else {
            return;
        };
        if let Some(bound) = bound {
            ty = substituted(&ty, bound);
        }
        self.ty(&ty, at);
    }

    fn expr_ty(
        &mut self,
        typed: &Types,
        injections: &Types,
        id: NodeId,
        bound: Option<&HashMap<String, Ty>>,
        at: Span,
    ) {
        for table in [typed, injections] {
            let Some(ty) = table.get(id) else {
                continue;
            };
            let ty = match bound {
                Some(bound) => substituted(ty, bound),
                None => ty.clone(),
            };
            self.ty(&ty, at);
        }
    }

    fn exprs(
        &mut self,
        body: &Block,
        requires: &[Expr],
        typed: &Types,
        injections: &Types,
        bound: Option<&HashMap<String, Ty>>,
    ) {
        self.exprs_with(body.statements.as_slice(), requires, typed, injections, bound);
    }

    fn exprs_with(
        &mut self,
        statements: &[fortis_tree::Stmt],
        requires: &[Expr],
        typed: &Types,
        injections: &Types,
        bound: Option<&HashMap<String, Ty>>,
    ) {
        let mut visit = |e: &Expr| {
            self.expr_ty(typed, injections, e.id, bound, e.span);
        };
        walk::statements_with(statements, &mut visit);
        for req in requires {
            walk::expression_with(req, &mut visit);
        }
    }

    fn expr(&mut self, expr: &Expr, typed: &Types, injections: &Types) {
        let mut visit = |e: &Expr| {
            self.expr_ty(typed, injections, e.id, None, e.span);
        };
        walk::expression_with(expr, &mut visit);
    }

    fn signature(
        &mut self,
        params: &[fortis_tree::Param],
        result: &Option<TypeExpr>,
        generics: &[String],
        bound: Option<&HashMap<String, Ty>>,
    ) {
        for p in params {
            self.texpr(&p.ty, generics, bound, p.ty.span);
        }
        if let Some(result) = result {
            self.texpr(result, generics, bound, result.span);
        }
    }
}

/// Counts specializations the same way codegen collects them: starting from
/// non-generic bodies and following call records with substitution at each step.
pub fn check(
    program: &Program,
    instances: &Instances,
    typed: &Types,
    injections: &Types,
    tables: &Tables<'_>,
    fault_limit: usize,
    sink: &mut Sink,
) {
    let generic = generic_bodies(program);
    let generic_types: HashMap<&str, &fortis_tree::TypeDecl> = program
        .types
        .iter()
        .filter(|d| !d.generics.is_empty())
        .map(|d| (d.name.as_str(), d))
        .collect();
    let layout = Layout::new(program);
    let mut scan = FaultTypes {
        keys: BTreeSet::new(),
        expanded: HashSet::new(),
        active: HashSet::new(),
        overflow: None,
        limit: fault_limit,
        layout: &layout,
        program,
        tables,
    };
    for f in &program.functions {
        let generics = crate::type_names(&f.generics);
        scan.signature(&f.params, &f.result, &generics, None);
    }
    for d in &program.types {
        let generics = names(&d.generics);
        for field in &d.fields {
            scan.texpr(&field.ty, &generics, None, field.ty.span);
        }
        if let Some(make) = &d.make {
            scan.signature(&make.params, &make.result, &generics, None);
        }
        for m in &d.methods {
            scan.signature(&m.params, &m.result, &generics, None);
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                scan.texpr(&field.ty, &[], None, field.ty.span);
            }
        }
    }
    for c in &program.consts {
        scan.texpr(&c.ty, &[], None, c.ty.span);
        scan.expr(&c.value, typed, injections);
    }
    for f in crate::nested_functions(program) {
        let generics = crate::generics_around(program, f.name_span);
        scan.signature(&f.params, &f.result, &generics, None);
    }
    let mut queue: VecDeque<(String, Vec<(String, Ty)>, Span)> =
        VecDeque::new();
    for (body, requires) in plain_bodies(program) {
        scan.exprs(body, requires, typed, injections, None);
        enqueue_instances(
            body,
            requires,
            instances,
            typed,
            &generic_types,
            None,
            &mut queue,
        );
    }
    for expr in plain_exprs(program) {
        scan.expr(expr, typed, injections);
        enqueue_expr(
            expr,
            instances,
            typed,
            &generic_types,
            None,
            &mut queue,
        );
    }
    let mut seen: HashSet<String> = HashSet::new();
    let mut checked: HashSet<String> = HashSet::new();
    while let Some((name, got, at)) = queue.pop_front() {
        let copy = copy_name(&name, &got);
        let full = full_key(&name, &got);
        if !checked.insert(full) {
            continue;
        }
        if seen.len() >= MAX_SPECIALIZATIONS
            || checked.len() > MAX_SPECIALIZATIONS
        {
            sink.push(
                Diagnostic::error(
                    codes::E4043,
                    format!(
                        "too many generic specializations \
                         (limit {MAX_SPECIALIZATIONS} reached at \
                         `{name}`)"
                    ),
                    at,
                )
                .with_note(
                    "a generic gets a copy for every type it is used \
                     with",
                )
                .with_note(
                    "a generic that calls itself with a growing type \
                     never stops",
                ),
            );
            return;
        }
        seen.insert(copy);
        let Some(body) = generic.get(&name) else {
            continue;
        };
        let bound: HashMap<String, Ty> = got.into_iter().collect();
        for (tex, span) in &body.params {
            scan.texpr(tex, &body.generics, Some(&bound), *span);
        }
        if let Some(result) = body.result {
            scan.texpr(result, &body.generics, Some(&bound), result.span);
        }
        for nested in crate::nested_functions(program) {
            if span_within(nested.name_span, body.body.span) {
                let generics =
                    crate::generics_around(program, nested.name_span);
                scan.signature(
                    &nested.params,
                    &nested.result,
                    &generics,
                    Some(&bound),
                );
            }
        }
        scan.exprs(&body.body, body.requires, typed, injections, Some(&bound));
        let mut comparison = None;
        let mut check_cmp = |e: &Expr| {
            if comparison.is_some() {
                return;
            }
            let operands = match &e.kind {
                ExprKind::Binary { op: BinOp::Eq | BinOp::Ne, left, .. } => left,
                _ => return,
            };
            let Some(ty) = typed.get(operands.id) else {
                return;
            };
            let ty = substituted(ty, &bound);
            if capabilities::holds_fn(&ty, tables) {
                comparison = Some(e.span);
            }
        };
        walk::statements_with(&body.body.statements, &mut check_cmp);
        for req in body.requires {
            walk::expression_with(req, &mut check_cmp);
        }
        if let Some(comparison) = comparison {
            sink.push(
                Diagnostic::error(
                    codes::E4019,
                    "function values cannot be compared",
                    at,
                )
                .with_place(
                    comparison,
                    "this comparison uses the function type here",
                ),
            );
            return;
        }
        let mut written = body.params.clone();
        capabilities::written_here(
            &body.body.statements,
            &mut written,
        );
        capabilities::check_written(
            &written,
            &body.generics,
            &bound,
            tables,
            sink,
        );
        capabilities::check_body(
            body.body,
            typed,
            &bound,
            true,
            tables,
            sink,
        );
        for (name, want) in &body.bounds {
            let Some(ty) = bound.get(name) else {
                continue;
            };
            if ty.mentions_var(None) {
                continue;
            }
            let env = |_: &str| Caps::NONE;
            capabilities::check_bound(
                name, *want, ty, &env, at, tables, sink,
            );
        }
        check_boxed_places(body.body, typed, &bound, &layout, at, sink);
        enqueue_instances(
            body.body,
            body.requires,
            instances,
            typed,
            &generic_types,
            Some(&bound),
            &mut queue,
        );
    }
    if let Some(at) = scan.overflow {
        sink.push(
            Diagnostic::error(
                codes::E9014,
                "the program has too many fault types",
                at,
            )
            .with_note(format!(
                "a named fault code uses 15 bits: at most {fault_limit} \
                 fault types"
            )),
        );
    }
}

/// Rejects taking the address of a recursive boxed field after substituting `T`.
fn check_boxed_places(
    body: &Block,
    typed: &Types,
    bound: &HashMap<String, Ty>,
    layout: &Layout,
    at: Span,
    sink: &mut Sink,
) {
    let check_place = |place: &Expr, span: Span, sink: &mut Sink| {
        let ExprKind::Member {
            base,
            name,
            path: false,
            ..
        } = &place.kind
        else {
            return;
        };
        let Some(raw_owner) = typed.get(base.id).map(Ty::behind) else {
            return;
        };
        let sub_owner = substituted(raw_owner, bound);
        let Some(fields) = layout.field_types(&sub_owner) else {
            return;
        };
        let Some((_, sub_field)) = fields.iter().find(|(n, _)| n == name)
        else {
            return;
        };
        let already = layout
            .field_types(raw_owner)
            .and_then(|fs| fs.into_iter().find(|(n, _)| n == name))
            .is_some_and(|(_, rf)| layout.is_boxed_field(raw_owner, &rf));
        if !already && layout.is_boxed_field(&sub_owner, sub_field) {
            sink.push(
                boxed_field_diagnostic(name, span)
                    .with_place(at, "when instantiated here"),
            );
        }
    };
    walk::statements_with(&body.statements, &mut |e| match &e.kind {
        ExprKind::MethodCall {
            base, name, args, ..
        } if name == "mut_ref" && args.is_empty() => {
            check_place(base, base.span, sink);
        }
        ExprKind::Unary {
            op: UnOp::Addr | UnOp::AddrMut,
            value,
        } => {
            check_place(value, e.span, sink);
        }
        ExprKind::Match(m) => {
            let Some(raw) = typed.get(m.scrutinee.id) else {
                return;
            };
            let sub = substituted(raw, bound);
            if !matches!(sub, Ty::Ref(_) | Ty::MutRef(_)) {
                return;
            }
            for arm in &m.arms {
                check_boxed_pattern(
                    &arm.pattern,
                    raw.behind(),
                    sub.behind(),
                    layout,
                    at,
                    sink,
                );
            }
        }
        _ => {}
    });
}

fn check_boxed_pattern(
    pattern: &Pattern,
    raw_owner: &Ty,
    sub_owner: &Ty,
    layout: &Layout,
    at: Span,
    sink: &mut Sink,
) {
    match pattern {
        Pattern::Record { fields, .. } => {
            let Some(sub_fields) = layout.field_types(sub_owner) else {
                return;
            };
            let raw_fields = layout.field_types(raw_owner);
            for f in fields {
                let Some((_, sf)) =
                    sub_fields.iter().find(|(n, _)| *n == f.name)
                else {
                    continue;
                };
                let rf = raw_fields
                    .as_ref()
                    .and_then(|fs| fs.iter().find(|(n, _)| *n == f.name))
                    .map(|(_, t)| t);
                if let Pattern::Bind { name, span, .. } = &f.pattern {
                    let already = rf.is_some_and(|t| {
                        layout.is_boxed_field(raw_owner, t)
                    });
                    if !already && layout.is_boxed_field(sub_owner, sf) {
                        let diag = boxed_field_diagnostic(name, *span)
                            .with_place(at, "when instantiated here");
                        sink.push(diag);
                    }
                } else {
                    check_boxed_pattern(
                        &f.pattern,
                        rf.unwrap_or(sf),
                        sf,
                        layout,
                        at,
                        sink,
                    );
                }
            }
        }
        _ => {}
    }
}

/// Enqueues the generic call at `e`, and if `e` is a generic struct literal,
/// walks omitted field defaults with the struct's type arguments substituted.
fn enqueue_one(
    e: &Expr,
    instances: &Instances,
    typed: &Types,
    generic_types: &HashMap<&str, &fortis_tree::TypeDecl>,
    bound: Option<&HashMap<String, Ty>>,
    active_defaults: &mut HashSet<String>,
    queue: &mut VecDeque<(String, Vec<(String, Ty)>, Span)>,
) {
    if let Some((name, got)) = instances.get(e.id) {
        let got: Vec<(String, Ty)> = got
            .iter()
            .map(|(g, ty)| match bound {
                Some(bound) => (g.clone(), substituted(ty, bound)),
                None => (g.clone(), ty.clone()),
            })
            .collect();
        queue.push_back((name.clone(), got, e.span));
    }
    if let ExprKind::StructLit { name, fields, .. } = &e.kind {
        let Some(decl) = generic_types.get(name.as_str()) else {
            return;
        };
        let Some(raw_ty) = typed.get(e.id) else {
            return;
        };
        let sub_ty = match bound {
            Some(bound) => substituted(raw_ty, bound),
            None => raw_ty.clone(),
        };
        let Ty::Data(_, args) = sub_ty else {
            return;
        };
        if args.len() != decl.generics.len()
            || !active_defaults.insert(name.clone())
        {
            return;
        }
        let struct_bound: HashMap<String, Ty> = decl
            .generics
            .iter()
            .map(|(g, _)| g.clone())
            .zip(args)
            .collect();
        for f in &decl.fields {
            if fields.iter().any(|(n, _, _)| n == &f.name) {
                continue;
            }
            if let Some(default) = &f.default {
                walk::expression_with(default, &mut |sub| {
                    enqueue_one(
                        sub,
                        instances,
                        typed,
                        generic_types,
                        Some(&struct_bound),
                        active_defaults,
                        queue,
                    );
                });
            }
        }
        active_defaults.remove(name);
    }
}

/// Enqueues generic calls inside a standalone expression (field defaults, constants).
fn enqueue_expr(
    expr: &Expr,
    instances: &Instances,
    typed: &Types,
    generic_types: &HashMap<&str, &fortis_tree::TypeDecl>,
    bound: Option<&HashMap<String, Ty>>,
    queue: &mut VecDeque<(String, Vec<(String, Ty)>, Span)>,
) {
    let mut active_defaults = HashSet::new();
    walk::expression_with(expr, &mut |e| {
        enqueue_one(
            e,
            instances,
            typed,
            generic_types,
            bound,
            &mut active_defaults,
            queue,
        );
    });
}

/// Enqueues generic calls recorded in a body, substituting the caller's type
/// arguments into each instance.
fn enqueue_instances(
    body: &Block,
    requires: &[Expr],
    instances: &Instances,
    typed: &Types,
    generic_types: &HashMap<&str, &fortis_tree::TypeDecl>,
    bound: Option<&HashMap<String, Ty>>,
    queue: &mut VecDeque<(String, Vec<(String, Ty)>, Span)>,
) {
    let mut active_defaults = HashSet::new();
    let mut visit = |e: &Expr| {
        enqueue_one(
            e,
            instances,
            typed,
            generic_types,
            bound,
            &mut active_defaults,
            queue,
        );
    };
    walk::statements_with(&body.statements, &mut visit);
    for req in requires {
        walk::expression_with(req, &mut visit);
    }
}

/// Formats a specialization name matching codegen (e.g. `pair<string>`,
/// `Holder<int>.replace`).
///
/// Trace bounds do not affect layout, so `(pure)` and `(io)` share a copy.
/// `no_capture` does affect layout and stays part of the key.
pub fn copy_name(name: &str, got: &[(String, Ty)]) -> String {
    if let Some((owner, method)) = name.split_once('.') {
        return format!("{}.{method}", copy_name(owner, got));
    }
    let tys: Vec<String> =
        got.iter().map(|(_, ty)| ty.machine().name()).collect();
    format!("{name}<{}>", tys.join(", "))
}

/// Full specialization key retaining raw types and effect traces.
fn full_key(name: &str, got: &[(String, Ty)]) -> String {
    let tys: Vec<String> =
        got.iter().map(|(_, ty)| ty.key()).collect();
    format!("{name}<{}>", tys.join(", "))
}

fn names(g: &[(String, Span)]) -> Vec<String> {
    g.iter().map(|(name, _)| name.clone()).collect()
}

fn span_within(inner: Span, outer: Span) -> bool {
    inner.file == outer.file
        && outer.start <= inner.start
        && inner.end <= outer.end
}

/// Collects all bodies that declare generic type parameters.
fn generic_bodies(program: &Program) -> HashMap<String, Generic<'_>> {
    let mut out = HashMap::new();
    for f in &program.functions {
        if f.generics.is_empty() {
            continue;
        }
        out.insert(f.name.clone(), generic(f));
    }
    for d in &program.types {
        if d.generics.is_empty() {
            continue;
        }
        let generics = names(&d.generics);
        if let Some(m) = &d.make {
            out.insert(
                d.name.clone(),
                Generic {
                    params: m
                        .params
                        .iter()
                        .map(|p| (&p.ty, p.ty.span))
                        .collect(),
                    result: m.result.as_ref(),
                    generics: generics.clone(),
                    bounds: Vec::new(),
                    requires: &[],
                    body: &m.body,
                },
            );
        }
        for m in &d.methods {
            out.insert(
                format!("{}.{}", d.name, m.name),
                Generic {
                    params: m
                        .params
                        .iter()
                        .map(|p| (&p.ty, p.ty.span))
                        .collect(),
                    result: m.result.as_ref(),
                    generics: generics.clone(),
                    bounds: Vec::new(),
                    requires: &[],
                    body: &m.body,
                },
            );
        }
    }
    out
}

fn generic(f: &fortis_tree::Function) -> Generic<'_> {
    Generic {
        params: f
            .params
            .iter()
            .map(|p| (&p.ty, p.ty.span))
            .collect(),
        result: f.result.as_ref(),
        generics: crate::type_names(&f.generics),
        bounds: capabilities::caps_of(&f.generics)
            .into_iter()
            .collect(),
        requires: &f.requires,
        body: &f.body,
    }
}

/// Collects non-generic bodies that seed the specialization queue.
fn plain_bodies(program: &Program) -> Vec<(&Block, &[Expr])> {
    let mut out: Vec<(&Block, &[Expr])> = program
        .functions
        .iter()
        .filter(|f| f.generics.is_empty())
        .map(|f| (&f.body, f.requires.as_slice()))
        .collect();
    for d in program.types.iter().filter(|d| d.generics.is_empty()) {
        if let Some(m) = &d.make {
            out.push((&m.body, &[]));
        }
        for m in &d.methods {
            out.push((&m.body, &[]));
        }
    }
    for t in &program.tests {
        out.push((&t.body, &[]));
    }
    out
}

/// Collects non-generic standalone expressions (field defaults and constants).
fn plain_exprs(program: &Program) -> Vec<&Expr> {
    let mut out = Vec::new();
    for c in &program.consts {
        out.push(&c.value);
    }
    for d in program.types.iter().filter(|d| d.generics.is_empty()) {
        for f in &d.fields {
            if let Some(default) = &f.default {
                out.push(default);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;

    use super::*;

    #[test]
    fn a_single_specialization_is_not_limited() {
        let src = "value_of<T>(x as T) as int { return 1; }
                   main() { print(\"{value_of(1)}\"); }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    }

    #[test]
    fn a_growing_recursion_inside_a_nested_body_is_counted() {
        let src = "grow<T>(x as T, steps as int) as int {
                       if steps == 0 { return 0; }
                       xs as List<T> = [x];
                       return 1 + grow(xs, steps - 1);
                   }
                   wrap() as int {
                       inner() as int { return grow(1, 3); }
                       return inner();
                   }
                   main() { print(\"{wrap()}\"); }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E4043),
            "{:?}",
            sink.diagnostics()
        );
    }

    #[test]
    fn a_growing_recursion_is_stopped_by_the_limit() {
        let src = "depth<T>(x as T, steps as int) as int {
                       if steps == 0 { return 0; }
                       xs as List<T> = [x];
                       return 1 + depth(xs, steps - 1);
                   }
                   main() { print(\"{depth(1, 3)}\"); }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E4043),
            "{:?}",
            sink.diagnostics()
        );
    }

    #[test]
    fn a_growing_recursion_in_field_default_is_stopped() {
        let src = "grow<T>(x as T, steps as int) as int {
                       if steps == 0 { return 0; }
                       xs as List<T> = [x];
                       return 1 + grow(xs, steps - 1);
                   }
                   struct S {
                       n as int = grow(1, 3);
                   }
                   main() {
                       s as S = S {};
                       print(\"{s::n}\");
                   }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E4043),
            "{:?}",
            sink.diagnostics()
        );
    }

    #[test]
    fn a_growing_recursion_in_const_is_stopped() {
        let src = "struct Wrap<T> { v as T; }
                   grow<T>(x as T, steps as int) as int (pure) {
                       if steps == 0 { return 0; }
                       w as Wrap<T> = Wrap { v = x };
                       return 1 + grow(w, steps - 1);
                   }
                   const N as int = grow(1, 3);
                   main() { print(\"{N}\"); }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E4043),
            "{:?}",
            sink.diagnostics()
        );
    }

    #[test]
    fn full_key_keeps_trace_and_effect_parameter_of_function_types() {
        use crate::{ContractSpec, EffectParamId};
        let span = Span::new(0, 0, 0);
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let other_id = EffectParamId {
            file: 0,
            start: 1,
            index: 0,
        };
        let int = Ty::from_name("i64").unwrap();
        let fn_of = |spec: ContractSpec| {
            let sig = crate::FnType::new(
                vec![int.clone()],
                Some(Box::new(int.clone())),
                spec,
            );
            Ty::Fn(sig)
        };
        let empty = ContractSpec::from_effects(Some(&[]), &[]);
        let io = ContractSpec::from_effects(
            Some(&[("io".to_string(), span)]),
            &[],
        );
        let scope = vec![("E".to_string(), id)];
        let sym = ContractSpec::from_effects(
            Some(&[("E".to_string(), span)]),
            &scope,
        );
        let other_scope = vec![("E".to_string(), other_id)];
        let other_sym = ContractSpec::from_effects(
            Some(&[("E".to_string(), span)]),
            &other_scope,
        );
        let key = |ty: Ty| full_key("id", &[("T".to_string(), ty)]);
        let empty_key = key(fn_of(empty.clone()));
        let io_key = key(fn_of(io.clone()));
        let sym_key = key(fn_of(sym.clone()));
        let other_key = key(fn_of(other_sym));
        assert_ne!(empty_key, io_key);
        assert_ne!(empty_key, sym_key);
        assert_ne!(sym_key, other_key);
        let listed = |ty: Ty| key(Ty::List(Box::new(ty)));
        assert_ne!(listed(fn_of(empty)), listed(fn_of(io)));
    }

    #[test]
    fn a_growing_recursion_in_generic_struct_default_is_stopped() {
        let src = "grow<T>(x as T, steps as int) as int {
                       if steps == 0 { return 0; }
                       xs as List<T> = [x];
                       return 1 + grow(xs, steps - 1);
                   }
                   struct Box<T> {
                       v as T;
                       n as int = grow(1, 3);
                   }
                   main() {
                       b as Box<int> = Box { v = 7 };
                       print(\"{b::n}\");
                   }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        crate::check(&program, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E4043),
            "{:?}",
            sink.diagnostics()
        );
    }
}
