//! Validates contract syntax and effect parameter names on the AST.

use fortis_diagnostics::{codes, Diagnostic, Sink, Span};
use fortis_tree::{
    Block, Expr, ExprKind, Function, Pattern, Program, Stmt,
    FaultExpr, StrPart, TypeExpr, TypeExprKind,
};

use fortis_graph::contracts::is_effect_word;
use crate::{EffectParamId, EffectScope};

pub(crate) use fortis_graph::contracts::{contract_forbids, contract_word, effect_bit, write_bit};

/// Builds the contract effect parameter scope `(E)` for a declaration.
pub fn effect_scope(
    generics: &[fortis_tree::GenericParam],
    at: Span,
) -> Vec<(String, EffectParamId)> {
    use fortis_tree::GenericParamKind;
    generics
        .iter()
        .filter(|g| matches!(g.kind, GenericParamKind::Contract))
        .enumerate()
        .map(|(index, g)| {
            (
                g.name.clone(),
                EffectParamId {
                    file: at.file,
                    start: at.start,
                    index: index as u32,
                },
            )
        })
        .collect()
}

/// Validates contract words in function types, diagnosing catalog effects or
/// typos by name rather than printing the whole type.
///
/// `(E)` names come from the enclosing declaration's generic parameter list
/// and are valid inside function types in that scope.
pub(crate) fn check_program(program: &Program, sink: &mut Sink) {
    for c in &program.consts {
        check_type(&c.ty, &[], sink);
        check_expr(&c.value, &[], sink);
    }
    for f in &program.functions {
        check_function(f, sink);
    }
    for d in &program.types {
        for field in &d.fields {
            check_type(&field.ty, &[], sink);
            if let Some(default) = &field.default {
                check_expr(default, &[], sink);
            }
        }
        if let Some(m) = &d.make {
            params(&m.params, &[], sink);
            if let Some(r) = &m.result {
                check_type(r, &[], sink);
            }
            check_block(&m.body, &[], sink);
        }
        for m in &d.methods {
            params(&m.params, &[], sink);
            if let Some(r) = &m.result {
                check_type(r, &[], sink);
            }
            check_block(&m.body, &[], sink);
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                check_type(&field.ty, &[], sink);
            }
        }
    }
    for t in &program.tests {
        check_block(&t.body, &[], sink);
    }
}

/// Checks that generic parameter names do not shadow language keywords.
///
/// `pure`, `alloc`, `write`, `requires`, and `ensures` already carry fixed meanings in
/// signatures, so allowing them as `(E)` parameters would be ambiguous.
fn check_generics(f: &Function, sink: &mut Sink) {
    for g in &f.generics {
        let word = is_effect_word(&g.name)
            || contract_word(&g.name).is_some()
            || g.name == crate::WRITE
            || g.name == "requires"
            || g.name == "ensures";
        if word {
            sink.push(
                Diagnostic::error(
                    codes::E3003,
                    format!(
                        "`{}` is a word of the language and \
                         cannot name a parameter",
                        g.name
                    ),
                    g.span,
                )
                .with_label("this name already means something")
                .with_note("give the parameter another name"),
            );
        }
    }
}

fn check_function(f: &Function, sink: &mut Sink) {
    check_generics(f, sink);
    let scope = effect_scope(&f.generics, f.name_span);
    check_function_in(f, &scope, sink);
}

/// Checks a function body within an existing effect scope (nested functions inherit it).
fn check_function_in(
    f: &Function,
    scope: &EffectScope,
    sink: &mut Sink,
) {
    params(&f.params, scope, sink);
    if let Some(r) = &f.result {
        check_type(r, scope, sink);
    }
    for c in &f.requires {
        check_expr(c, scope, sink);
    }
    check_block(&f.body, scope, sink);
}

fn params(
    ps: &[fortis_tree::Param],
    scope: &EffectScope,
    sink: &mut Sink,
) {
    for p in ps {
        check_type(&p.ty, scope, sink);
    }
}

fn check_block(b: &Block, scope: &EffectScope, sink: &mut Sink) {
    for s in &b.statements {
        check_statement(s, scope, sink);
    }
}

fn check_statement(s: &Stmt, scope: &EffectScope, sink: &mut Sink) {
    match s {
        Stmt::Let(l) => {
            check_type(&l.ty, scope, sink);
            check_expr(&l.value, scope, sink);
        }
        Stmt::Fn(f) => check_function_in(f, scope, sink),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => check_expr(e, scope, sink),
        Stmt::If(i) => {
            check_expr(&i.cond, scope, sink);
            check_block(&i.then_block, scope, sink);
            if let Some(b) = &i.else_block {
                check_block(b, scope, sink);
            }
        }
        Stmt::While(w) => {
            check_expr(&w.cond, scope, sink);
            check_block(&w.body, scope, sink);
        }
        Stmt::For(f) => {
            check_expr(&f.source, scope, sink);
            check_block(&f.body, scope, sink);
        }
        Stmt::Undo(b) => check_block(b, scope, sink),
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                check_expr(ptr, scope, sink);
            }
            for step in &a.path {
                if let fortis_tree::Step::Index(at) = step {
                    check_expr(at, scope, sink);
                }
            }
            check_expr(&a.value, scope, sink);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                check_expr(e, scope, sink);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn check_expr(e: &Expr, scope: &EffectScope, sink: &mut Sink) {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
        ExprKind::Str(parts) => {
            for p in parts {
                if let StrPart::Expr(e) = p {
                    check_expr(e, scope, sink);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::Fault(value) => {
            check_expr(value, scope, sink)
        }
        ExprKind::Member { base, .. } => check_expr(base, scope, sink),
        ExprKind::Try { base, fault, .. } => {
            check_expr(base, scope, sink);
            if let Some(fault) = fault {
                check_expr(fault, scope, sink);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            check_expr(left, scope, sink);
            check_expr(right, scope, sink);
        }
        ExprKind::Index { base, at } => {
            check_expr(base, scope, sink);
            check_expr(at, scope, sink);
        }
        ExprKind::Chain { first, rest } => {
            check_expr(first, scope, sink);
            for (_, e) in rest {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Call {
            generic_args,
            args,
            ..
        } => {
            for ty in generic_args {
                check_type(ty, scope, sink);
            }
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Create { args, .. } | ExprKind::ListLit(args) => {
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Range { start, end } => {
            if let Some(start) = start {
                check_expr(start, scope, sink);
            }
            if let Some(end) = end {
                check_expr(end, scope, sink);
            }
        }
        ExprKind::CallValue { callee, args }
        | ExprKind::MethodCall {
            base: callee,
            args,
            ..
        } => {
            check_expr(callee, scope, sink);
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            check_expr(base, scope, sink);
            for (_, _, e) in fields {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::StructLit {
            generic_args,
            fields,
            ..
        } => {
            for ty in generic_args {
                check_type(ty, scope, sink);
            }
            for (_, _, e) in fields {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Arena(a) => {
            check_expr(&a.cap, scope, sink);
            check_expr(&a.site, scope, sink);
            check_block(&a.body, scope, sink);
        }
        ExprKind::Block(b) => check_block(b, scope, sink),
        ExprKind::ChainCall { base, block, .. } => {
            check_expr(base, scope, sink);
            check_block(&block.body, scope, sink);
        }
        ExprKind::SearchCall { base, head, .. } => {
            check_expr(base, scope, sink);
            match &**head {
                fortis_tree::SearchHead::Arg(e) => {
                    check_expr(e, scope, sink)
                }
                fortis_tree::SearchHead::Pattern { pattern, .. } => {
                    check_pattern(pattern, scope, sink)
                }
                fortis_tree::SearchHead::Bind { pattern, cond, .. } => {
                    check_pattern(pattern, scope, sink);
                    check_expr(cond, scope, sink);
                }
            }
        }
        ExprKind::Fn(f) => check_function_in(&f.function, scope, sink),
        ExprKind::Match(m) => {
            check_expr(&m.scrutinee, scope, sink);
            for arm in &m.arms {
                check_pattern(&arm.pattern, scope, sink);
                check_expr(&arm.value, scope, sink);
            }
        }
    }
}

fn check_pattern(p: &Pattern, scope: &EffectScope, sink: &mut Sink) {
    match p {
        Pattern::Typed { ty, .. } => check_type(ty, scope, sink),
        Pattern::Literal(e) => check_expr(e, scope, sink),
        Pattern::Range { start, end, .. } => {
            check_expr(start, scope, sink);
            if let Some(end) = end {
                check_expr(end, scope, sink);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                check_pattern(&field.pattern, scope, sink);
            }
        }
        Pattern::VariantWith { base, args, .. } => {
            check_expr(base, scope, sink);
            for arg in args {
                check_pattern(arg, scope, sink);
            }
        }
        Pattern::Fault { inner, .. } => {
            check_pattern(inner, scope, sink)
        }
        Pattern::Wildcard
        | Pattern::Bind { .. }
        | Pattern::Absent(_)
        | Pattern::Unit(_) => {}
    }
}

fn check_type(ty: &TypeExpr, scope: &EffectScope, sink: &mut Sink) {
    match &ty.kind {
        TypeExprKind::Named { args, .. } => {
            for arg in args {
                check_type(arg, scope, sink);
            }
        }
        TypeExprKind::Optional(inner, faults) => {
            check_type(inner, scope, sink);
            for ty in faults.iter().filter_map(FaultExpr::ty) {
                check_type(ty, scope, sink);
            }
        }
        TypeExprKind::Group(inner) => check_type(inner, scope, sink),
        TypeExprKind::Ptr { inner, .. } => {
            check_type(inner, scope, sink)
        }
        TypeExprKind::Fn {
            params,
            result,
            contracts,
        } => {
            for p in params {
                check_type(p, scope, sink);
            }
            if let Some(r) = result {
                check_type(r, scope, sink);
            }
            let mut vars = 0;
            for (name, span) in contracts.as_deref().unwrap_or(&[]) {
                if scope.iter().any(|(word, _)| word == name) {
                    vars += 1;
                    if vars > 1 {
                        sink.push(
                            Diagnostic::error(
                                codes::E4002,
                                "one functional type takes one \
                                 effect parameter",
                                *span,
                            )
                            .with_note(
                                "two symbols in one type would need \
                                 a relation between them",
                            ),
                        );
                        return;
                    }
                    continue;
                }
                if is_effect_word(name) {
                    sink.push(
                        Diagnostic::error(
                            codes::E4002,
                            format!(
                                "`{name}` is an effect, not a \
                                 contract word"
                            ),
                            *span,
                        )
                        .with_note(
                            "a function type takes only contract \
                             words: pure, no_alloc, stateless, \
                             idempotent, thread_safe, parallel, \
                             reentrant, no_capture",
                        )
                        .with_note(
                            "an effect describes what the body does; \
                             declare it on the function, not in its \
                             type",
                        ),
                    );
                } else if contract_word(name).is_none() {
                    sink.push(
                        Diagnostic::error(
                            codes::E4002,
                            format!("unknown contract word `{name}`"),
                            *span,
                        )
                        .with_note(
                            "these words are allowed: pure, no_alloc, \
                             stateless, idempotent, thread_safe, \
                             parallel, reentrant, no_capture",
                        ),
                    );
                }
            }
        }
    }
}
