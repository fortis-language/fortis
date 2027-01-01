//! Typed inventory of language runtime costs. Host bookkeeping is excluded:
//! this tracks costs of the program itself, not the compiler implementation.
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;

use crate::{capabilities, ConstScalars, Layout, Size, Ty, Types, Walk};

#[path = "cost_walk.rs"]
mod walk;
use fortis_diagnostics::Span;
use fortis_tree::{
    walk as tree_walk, BindingKind, Expr, ExprKind, NodeId, NodeTable,
    Program, Resolution, SearchOp, Stmt, TypeDecl, TypeKind,
};
use walk::{spend_expr, spend_in};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SearchWalk {
    pub span: Span,
    pub op: SearchOp,
}

/// Search traversal forms (`find`/`any`/`count`) in source order, excluding
/// constant initializers and field defaults.
pub fn search_walks(program: &Program) -> Vec<SearchWalk> {
    let mut out = Vec::new();
    let mut collect = |e: &Expr| {
        if let ExprKind::SearchCall { op, .. } = &e.kind {
            out.push(SearchWalk {
                span: e.span,
                op: *op,
            });
        }
    };
    for f in &program.functions {
        tree_walk::statements_with(&f.body.statements, &mut collect);
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            tree_walk::statements_with(&m.body.statements, &mut collect);
        }
        for m in &d.methods {
            tree_walk::statements_with(&m.body.statements, &mut collect);
        }
    }
    for t in &program.tests {
        tree_walk::statements_with(&t.body.statements, &mut collect);
    }
    out.sort_by_key(|w| (w.span.file, w.span.start));
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpendKind {
    Allocation,
    Copy,
    Indirection,
}

impl SpendKind {
    pub fn requests_memory(self) -> bool {
        matches!(self, Self::Allocation | Self::Copy)
    }
}

#[derive(Debug, Clone)]
pub struct Spend {
    pub span: Span,
    pub what: &'static str,
    pub kind: SpendKind,
    pub ty: Ty,
    pub size: Size,
    /// Declaration that places the value behind a handle: type kind and name
    /// span. Built-in `List`, `Map`, and `string` have no program declaration;
    /// they are handle-backed by the language itself.
    pub declared: Option<(TypeKind, Span)>,
}

pub fn spending(program: &Program) -> Vec<Spend> {
    let mut typed = NodeTable::new();
    let resolution = crate::check_typed(
        program,
        &mut fortis_diagnostics::Sink::new(),
        &mut typed,
        &mut crate::Notes::default(),
        false,
        false,
    );
    spending_with_constants(
        program,
        &typed,
        &resolution,
        &ConstScalars::new(),
    )
}

/// Collects cost sites from resolved types without re-running type checking.
pub fn spending_with_constants(
    program: &Program,
    typed: &crate::Types,
    resolution: &Resolution,
    constants: &ConstScalars,
) -> Vec<Spend> {
    let mut ctx = Cost::with_refs(program, typed, resolution);
    ctx.constants = constants.clone();
    let mut out = Vec::new();
    for f in &program.functions {
        spend_in(&f.body.statements, &ctx, &mut out);
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            spend_in(&m.body.statements, &ctx, &mut out);
        }
        for m in &d.methods {
            spend_in(&m.body.statements, &ctx, &mut out);
        }
    }
    for t in &program.tests {
        spend_in(&t.body.statements, &ctx, &mut out);
    }
    let mut anonymous = Vec::new();
    tree_walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            anonymous.push(&f.function.body);
        }
    });
    for body in anonymous {
        spend_in(&body.statements, &ctx, &mut out);
    }
    let mut nested = Vec::new();
    tree_walk::blocks(program, &mut |block| {
        for s in &block.statements {
            if let Stmt::Fn(f) = s {
                nested.push(&f.body);
            }
        }
    });
    for body in nested {
        spend_in(&body.statements, &ctx, &mut out);
    }
    out.sort_by_key(|s| (s.span.file, s.span.start));
    out
}

pub fn spending_in(
    statements: &[Stmt],
    program: &Program,
) -> Vec<Spend> {
    spending_in_with(statements, &Cost::of(program))
}

pub(super) fn spending_in_with(
    statements: &[Stmt],
    ctx: &Cost,
) -> Vec<Spend> {
    let mut out = Vec::new();
    spend_in(statements, ctx, &mut out);
    out.sort_by_key(|s| (s.span.file, s.span.start));
    out
}

/// Reports whether evaluating `e` requests memory according to the cost walk,
/// including anonymous functions it calls immediately.
pub(crate) fn expr_requests_memory(e: &Expr, ctx: &Cost) -> bool {
    let mut out = Vec::new();
    spend_expr(e, ctx, &mut out);
    if out.iter().any(|spend| ctx.requests_memory(spend)) {
        return true;
    }
    let mut found = false;
    crate::effects::walk_executed(e, &mut |x| {
        if found {
            return;
        }
        if let ExprKind::CallValue { callee, .. } = &x.kind
            && let ExprKind::Fn(f) = &callee.kind
        {
            let spent = spending_in_with(&f.function.body.statements, ctx);
            found = spent.iter().any(|spend| ctx.requests_memory(spend));
        }
    });
    found
}

pub(super) struct Cost<'a> {
    program: &'a Program,
    types: HashMap<&'a str, &'a TypeDecl>,
    typed: Cow<'a, Types>,
    layout: Layout,
    constants: ConstScalars,
    pub(super) resolution: Cow<'a, Resolution>,
    /// Default expressions currently being unfolded. A self-referential default
    /// (`next as ~Node = Node {}`) would unfold forever; the checker rejects
    /// that cycle (`E4040`), and this guard prevents re-entering it here.
    unfolding: RefCell<Vec<*const Expr>>,
}

impl<'a> Cost<'a> {
    fn of(program: &'a Program) -> Self {
        let mut typed = NodeTable::new();
        let resolution = crate::check_typed(
            program,
            &mut fortis_diagnostics::Sink::new(),
            &mut typed,
            &mut crate::Notes::default(),
            false,
            false,
        );
        Self {
            program,
            types: program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d))
                .collect(),
            typed: Cow::Owned(typed),
            layout: Layout::new(program),
            constants: ConstScalars::new(),
            resolution: Cow::Owned(resolution),
            unfolding: RefCell::new(Vec::new()),
        }
    }

    pub(super) fn with_refs(
        program: &'a Program,
        typed: &'a Types,
        resolution: &'a Resolution,
    ) -> Self {
        Self {
            program,
            types: program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d))
                .collect(),
            typed: Cow::Borrowed(typed),
            layout: Layout::new(program),
            constants: ConstScalars::new(),
            resolution: Cow::Borrowed(resolution),
            unfolding: RefCell::new(Vec::new()),
        }
    }

    #[cfg(test)]
    pub(super) fn with_types(
        program: &'a Program,
        typed: Types,
    ) -> Self {
        Self {
            program,
            types: program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d))
                .collect(),
            typed: Cow::Owned(typed),
            layout: Layout::new(program),
            constants: ConstScalars::new(),
            resolution: Cow::Owned(Resolution::default()),
            unfolding: RefCell::new(Vec::new()),
        }
    }

    pub(super) fn ty(&self, e: &Expr) -> Ty {
        self.typed
            .get(e.id)
            .cloned()
            .unwrap_or_else(|| Ty::Var("?".into()))
    }

    pub(super) fn ty_id(&self, id: NodeId) -> Option<Ty> {
        self.typed.get(id).cloned()
    }

    pub(super) fn binding_ty(&self, id: fortis_tree::BindingId) -> Option<Ty> {
        let mut quiet = fortis_diagnostics::Sink::new();
        let enums = crate::collect_enums(self.program, &mut quiet);
        let types = crate::collect_types(self.program, &enums, &mut quiet);
        let find_in_block = |b: &fortis_tree::Block| -> Option<Ty> {
            let mut found = None;
            fn visit_block(
                b: &fortis_tree::Block,
                target: fortis_tree::BindingId,
                res: &Resolution,
                typed: &Types,
                out: &mut Option<Ty>,
            ) {
                if out.is_some() {
                    return;
                }
                for s in &b.statements {
                    match s {
                        Stmt::Let(l)
                            if res.declared_at(l.name_span, &l.name) == Some(target) =>
                        {
                            *out = typed.get(l.id).cloned();
                            return;
                        }
                        Stmt::If(i) => {
                            visit_block(&i.then_block, target, res, typed, out);
                            if let Some(eb) = &i.else_block {
                                visit_block(eb, target, res, typed, out);
                            }
                        }
                        Stmt::While(w) => visit_block(&w.body, target, res, typed, out),
                        Stmt::For(f) => {
                            if res.declared_at(f.name_span, &f.name)
                                == Some(target)
                            {
                                *out = typed.get(f.id).cloned();
                                return;
                            }
                            if let Some(v) = &f.value
                                && res.declared_at(v.span, &v.name)
                                    == Some(target)
                            {
                                *out = typed.get(v.id).cloned();
                                return;
                            }
                            visit_block(&f.body, target, res, typed, out);
                        }
                        Stmt::Undo(u) => visit_block(u, target, res, typed, out),
                        Stmt::Fn(f) => visit_block(&f.body, target, res, typed, out),
                        _ => {}
                    }
                }
            }
            visit_block(b, id, &self.resolution, &self.typed, &mut found);
            found
        };
        for f in &self.program.functions {
            for p in &f.params {
                if self.resolution.declared_at(p.name_span, &p.name) == Some(id) {
                    let g: Vec<String> = crate::type_names(&f.generics);
                    let e = crate::effect_scope(&f.generics, f.name_span);
                    return crate::resolve_in(&p.ty, &enums, &types, &g, &e);
                }
            }
            if let Some(ty) = find_in_block(&f.body) {
                return Some(ty);
            }
        }
        for d in &self.program.types {
            let g: Vec<String> = d.generics.iter().map(|(g, _)| g.clone()).collect();
            if let Some(m) = &d.make {
                for p in &m.params {
                    if self.resolution.declared_at(p.name_span, &p.name) == Some(id) {
                        return crate::resolve_in(&p.ty, &enums, &types, &g, &[]);
                    }
                }
                if let Some(ty) = find_in_block(&m.body) {
                    return Some(ty);
                }
            }
            for m in &d.methods {
                for p in &m.params {
                    if self.resolution.declared_at(p.name_span, &p.name) == Some(id) {
                        return crate::resolve_in(&p.ty, &enums, &types, &g, &[]);
                    }
                }
                if let Some(ty) = find_in_block(&m.body) {
                    return Some(ty);
                }
            }
        }
        for t in &self.program.tests {
            if let Some(ty) = find_in_block(&t.body) {
                return Some(ty);
            }
        }
        None
    }

    pub(super) fn callback(&self, e: &Expr) -> Option<crate::FnType> {
        let ty = match &e.kind {
            ExprKind::CallValue { callee, .. } => self.ty(callee),
            ExprKind::Call { callee, .. } => {
                let head = self.resolution.local_call(callee, e.span)?;
                let id = self.resolution.use_at(head.span)?;
                if self.resolution.binding(id)?.kind == BindingKind::Function {
                    return None;
                }
                self.binding_ty(id)?
            }
            _ => return None,
        };
        match ty {
            Ty::Fn(sig) => Some(sig),
            _ => None,
        }
    }

    pub(super) fn integer(&self, e: &Expr) -> Option<u64> {
        crate::const_scalars::integer(
            e,
            &self.constants,
            &self.resolution,
        )
    }

    pub(super) fn resource(&self, e: &Expr) -> Option<u64> {
        crate::const_scalars::resource(
            e,
            &self.constants,
            &self.resolution,
        )
    }

    pub(super) fn inline(&self, ty: &Ty) -> bool {
        self.layout.inline(ty, &mut Walk::default())
    }

    pub(super) fn requests_memory(&self, spend: &Spend) -> bool {
        match spend.kind {
            SpendKind::Allocation => true,
            SpendKind::Copy => {
                !self.inline(&capabilities::flattened(self.program, spend.span, &spend.ty))
            },
            SpendKind::Indirection => false,
        }
    }

    fn shared(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Str | Ty::List(_) | Ty::Map(_, _, _) | Ty::Cell(_) => {
                true
            }
            Ty::Data(n, _) => self
                .types
                .get(n.as_str())
                .is_some_and(|d| d.kind != TypeKind::Struct),
            Ty::Optional(t, faults) => {
                self.shared(t) || faults.types().any(|t| self.shared(t))
            }
            _ => false,
        }
    }

    /// Returns the declaration site where the cost originates, if imposed by the type declaration.
    fn declared(&self, ty: &Ty) -> Option<(TypeKind, Span)> {
        match ty {
            Ty::Data(n, _) => self
                .types
                .get(n.as_str())
                .filter(|d| d.kind != TypeKind::Struct)
                .map(|d| (d.kind, d.name_span)),
            Ty::Optional(t, faults) => self.declared(t).or_else(|| {
                faults.types().find_map(|t| self.declared(t))
            }),
            _ => None,
        }
    }

    fn add(
        &self,
        e: &Expr,
        kind: SpendKind,
        what: &'static str,
        ty: Ty,
        size: Option<Size>,
        out: &mut Vec<Spend>,
    ) {
        self.add_at(e.span, kind, what, ty, size, out);
    }

    /// Records the heap block for a recursive optional field holding a value.
    pub(super) fn boxed(
        &self,
        owner: &Ty,
        declared: Option<&Vec<(String, Ty)>>,
        field: &str,
        span: fortis_diagnostics::Span,
        value: &Expr,
        out: &mut Vec<Spend>,
    ) {
        let Some(ty) = declared.and_then(|fs| {
            fs.iter().find(|(n, _)| n == field).map(|(_, t)| t)
        }) else {
            return;
        };
        if self.layout.is_boxed_field(owner, ty)
            && !matches!(value.kind, ExprKind::Empty)
        {
            self.add_at(
                span,
                SpendKind::Allocation,
                "box",
                ty.clone(),
                None,
                out,
            );
        }
    }

    /// Whether filling a field with this default takes a heap block: a
    /// recursive `~T` field keeps its value apart from the record.
    pub(crate) fn default_is_boxed(
        &self,
        owner: &Ty,
        field: &str,
        default: &Expr,
    ) -> bool {
        let mut out = Vec::new();
        let declared = self.layout.field_types(owner);
        self.boxed(
            owner,
            declared.as_ref(),
            field,
            default.span,
            default,
            &mut out,
        );
        !out.is_empty()
    }

    fn add_at(
        &self,
        span: fortis_diagnostics::Span,
        kind: SpendKind,
        what: &'static str,
        ty: Ty,
        size: Option<Size>,
        out: &mut Vec<Spend>,
    ) {
        let size = size.unwrap_or_else(|| self.layout.size_of(&ty));
        let declared = self.declared(&ty);
        out.push(Spend {
            span,
            what,
            kind,
            ty,
            size,
            declared,
        });
    }

    /// Records a place read: only the indirection for a handle-backed value.
    /// Reads never copy implicitly—composite values move unless `.copy()` is
    /// written explicitly, which is accounted for at that call.
    fn place_read(&self, e: &Expr, out: &mut Vec<Spend>) {
        self.place_read_id(e.id, e.span, out);
    }

    /// Same as `place_read`, keyed by `NodeId` and reporting span.
    fn place_read_id(
        &self,
        id: NodeId,
        span: fortis_diagnostics::Span,
        out: &mut Vec<Spend>,
    ) {
        let Some(ty) = self.typed.get(id).cloned() else {
            return;
        };
        self.indirect_ty(span, &ty, out);
    }

    /// Records the indirection for reading or writing a handle-backed type.
    pub(super) fn indirect_ty(
        &self,
        span: fortis_diagnostics::Span,
        ty: &Ty,
        out: &mut Vec<Spend>,
    ) {
        if self.shared(ty) {
            self.add_at(
                span,
                SpendKind::Indirection,
                "indirection",
                ty.clone(),
                None,
                out,
            );
        }
    }

    /// Records the indirection for taking or dereferencing a pointer.
    pub(super) fn pointer_indirect(
        &self,
        span: fortis_diagnostics::Span,
        ty: &Ty,
        out: &mut Vec<Spend>,
    ) {
        if matches!(ty, Ty::Ptr(_) | Ty::MutPtr(_)) {
            self.add_at(
                span,
                SpendKind::Indirection,
                "pointer",
                ty.clone(),
                Some(Size::Fixed(8)),
                out,
            );
        }
    }

    /// Unfolds defaults from `written` fields; callers constructing through a
    /// constructor pass `None` because the constructor supplies the state.
    fn defaults(
        &self,
        e: &Expr,
        name: &str,
        written: Option<&[(String, Span, Expr)]>,
        out: &mut Vec<Spend>,
    ) {
        if let Some(d) = self.types.get(name) {
            if written.is_none() && d.make.is_some() {
                return;
            }
            let written = written.unwrap_or(&[]);
            let owner = self.ty(e);
            let declared = self.layout.field_types(&owner);
            for field in &d.fields {
                if written.iter().any(|(n, _, _)| n == &field.name) {
                    continue;
                }
                if let Some(def) = &field.default {
                    let key: *const Expr = def;
                    if self.unfolding.borrow().contains(&key) {
                        continue;
                    }
                    self.unfolding.borrow_mut().push(key);
                    let mut inner = Vec::new();
                    self.boxed(
                        &owner,
                        declared.as_ref(),
                        &field.name,
                        e.span,
                        def,
                        &mut inner,
                    );
                    spend_expr(def, self, &mut inner);
                    self.unfolding.borrow_mut().pop();
                    for mut hidden in inner {
                        hidden.span = e.span;
                        out.push(hidden);
                    }
                }
            }
        }
    }
}
