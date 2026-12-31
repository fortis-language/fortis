//! Emits runtime costs for every expression and statement form.
use super::{Cost, Spend, SpendKind};
use crate::effects::is_atomic_snapshot;
use crate::{Size, Ty};
use fortis_tree::{
    AssignStmt, Expr, ExprKind, Method, SearchHead, SearchOp, Stmt,
    Step, StrPart, TypeDecl,
};

/// An `atomic` handler that writes and may leave empty takes a deep snapshot
/// of the cell state before entering, and codegen allocates it on the heap.
pub(super) fn spend_atomic_snapshot(
    decl: &TypeDecl,
    method: &Method,
    ctx: &Cost,
    out: &mut Vec<Spend>,
) {
    if is_atomic_snapshot(method) {
        let ty = Ty::Data(decl.name.clone(), Vec::new());
        let size = match ctx.layout.field_types(&ty) {
            Some(fields) => fields
                .iter()
                .try_fold(0u64, |sum, (_, field)| {
                    if matches!(field, Ty::List(_) | Ty::Map(..) | Ty::Str) {
                        return None;
                    }
                    match ctx.layout.size_of(field) {
                        Size::Fixed(n) => sum.checked_add(n),
                        _ => None,
                    }
                })
                .map(Size::Fixed)
                .unwrap_or(Size::Dynamic),
            None => Size::Dynamic,
        };
        ctx.add_at(
            method.name_span,
            SpendKind::Allocation,
            "snapshot",
            ty,
            Some(size),
            out,
        );
    }
}

/// Type of the owner of the last assignment path step.
fn path_owners(ctx: &Cost, root: &Ty, path: &[fortis_tree::Step]) -> Option<Ty> {
    let mut current = root.behind().clone();
    let mut owner = current.clone();
    for (i, step) in path.iter().enumerate() {
        owner = current.clone();
        let next = match step {
            fortis_tree::Step::Field(name, _) => ctx
                .layout
                .field_types(&current)?
                .into_iter()
                .find(|(n, _)| n == name)
                .map(|(_, t)| t)?,
            fortis_tree::Step::Index(_) => match current.behind() {
                Ty::List(item) | Ty::Span(item) | Ty::MutSpan(item) => (**item).clone(),
                Ty::Map(_, value, _) => (**value).clone(),
                _ => return None,
            },
        };
        if i + 1 < path.len() {
            current = next.behind().clone();
        }
    }
    Some(owner)
}

pub(super) fn spend_in(
    statements: &[Stmt],
    ctx: &Cost,
    out: &mut Vec<Spend>,
) {
    for s in statements {
        match s {
            Stmt::Let(l) => spend_expr(&l.value, ctx, out),
            Stmt::Post(e) => {
                ctx.add(e, SpendKind::Allocation, "request", Ty::Unit, None, out);
                spend_expr(e, ctx, out);
            }
            Stmt::Emit(e) => {
                ctx.add(e, SpendKind::Allocation, "request", Ty::Unit, None, out);
                spend_expr(e, ctx, out);
            }
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Drain(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => spend_expr(e, ctx, out),
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    spend_expr(ptr, ctx, out);
                }
                for step in &a.path {
                    if let fortis_tree::Step::Index(at) = step {
                        spend_expr(at, ctx, out);
                    }
                }
                if let Some(root) = ctx.ty_id(a.root_id)
                    && let Some(owner) = path_owners(ctx, &root, &a.path)
                    && let Some(last) = a.path.last()
                {
                    match last {
                        fortis_tree::Step::Index(_) if matches!(owner, Ty::Map(..)) => {
                            ctx.add_at(
                                a.name_span,
                                SpendKind::Allocation,
                                "growth",
                                owner.clone(),
                                Some(Size::Dynamic),
                                out,
                            );
                        }
                        fortis_tree::Step::Field(name, _) => {
                            let declared = ctx.layout.field_types(&owner);
                            ctx.boxed(&owner, declared.as_ref(), name, a.name_span, &a.value, out);
                        }
                        _ => {}
                    }
                }
                spend_written_place(a, ctx, out);
                spend_expr(&a.value, ctx, out);
            }
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    spend_expr(e, ctx, out);
                }
            }
            Stmt::If(i) => {
                spend_expr(&i.cond, ctx, out);
                spend_in(&i.then_block.statements, ctx, out);
                if let Some(b) = &i.else_block {
                    spend_in(&b.statements, ctx, out);
                }
            }
            Stmt::While(w) => {
                spend_expr(&w.cond, ctx, out);
                spend_in(&w.body.statements, ctx, out);
            }
            Stmt::Undo(b) => spend_in(&b.statements, ctx, out),
            Stmt::For(f) => {
                spend_expr(&f.source, ctx, out);
                spend_in(&f.body.statements, ctx, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Fn(_) => {}
        }
    }
}

fn spend_search(
    e: &Expr,
    ctx: &Cost,
    out: &mut Vec<Spend>,
    materialize: bool,
) {
    let ExprKind::SearchCall { base, op, head, .. } = &e.kind else {
        spend_expr(e, ctx, out);
        return;
    };
    if materialize && matches!(op, SearchOp::Keep | SearchOp::Map) {
        ctx.add(
            e,
            SpendKind::Allocation,
            "list",
            ctx.ty(e),
            Some(Size::Dynamic),
            out,
        );
    }
    if matches!(
        &base.kind,
        ExprKind::SearchCall { op: SearchOp::Keep | SearchOp::Map, .. }
    ) {
        spend_search(base, ctx, out, false);
    } else {
        spend_expr(base, ctx, out);
    }
    if *op == SearchOp::Find {
        ctx.place_read(e, out);
    }
    match &**head {
        SearchHead::Arg(e) => {
            if !matches!(&e.kind, ExprKind::Name(_))
                || ctx.resolution.use_at(e.span).is_some()
            {
                spend_expr(e, ctx, out);
            }
        }
        SearchHead::Pattern { pattern, .. } => {
            pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
        }
        SearchHead::Bind { pattern, cond, .. } => {
            pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
            spend_expr(cond, ctx, out);
        }
    }
}

/// Records the indirections of writing a place, matching how reading the
/// same place is counted.
fn spend_written_place(
    a: &AssignStmt,
    ctx: &Cost,
    out: &mut Vec<Spend>,
) {
    let mut current = if let Some(ptr) = &a.deref {
        let ptr_ty = ctx.ty(ptr);
        let pointee = match &ptr_ty {
            Ty::Ptr(inner) | Ty::MutPtr(inner) => (**inner).clone(),
            _ => return,
        };
        ctx.pointer_indirect(a.name_span, &ptr_ty, out);
        ctx.indirect_ty(a.name_span, &pointee, out);
        pointee
    } else {
        let Some(root) = ctx.ty_id(a.root_id) else {
            return;
        };
        ctx.indirect_ty(a.name_span, &root, out);
        root
    };
    for (i, step) in a.path.iter().enumerate() {
        let owner = current.behind();
        let next = match step {
            Step::Field(name, _) => ctx
                .layout
                .field_types(owner)
                .and_then(|fields| {
                    fields
                        .into_iter()
                        .find(|(n, _)| n == name)
                        .map(|(_, ty)| ty)
                }),
            Step::Index(_) => match owner {
                Ty::List(item) | Ty::Span(item) | Ty::MutSpan(item) => {
                    Some((**item).clone())
                }
                Ty::Map(_, value, _) => Some((**value).clone()),
                _ => None,
            },
        };
        let Some(next) = next else {
            return;
        };
        let end = a.ends.get(i).copied().unwrap_or_else(|| step.span());
        ctx.indirect_ty(a.name_span.to(end), &next, out);
        current = next;
    }
}

pub(crate) fn spend_expr(e: &Expr, ctx: &Cost, out: &mut Vec<Spend>) {
    let alloc = SpendKind::Allocation;
    match &e.kind {
        ExprKind::ListLit(items) => {
            ctx.add(
                e,
                alloc,
                "list",
                ctx.ty(e),
                Some(Size::Dynamic),
                out,
            );
            for item in items {
                spend_expr(item, ctx, out);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            let ty = ctx.ty(e);
            if ctx.shared(&ty) {
                ctx.add(e, alloc, "reference", ty.clone(), None, out);
            }
            ctx.defaults(e, name, Some(fields), out);
            let declared = ctx.layout.field_types(&ty);
            for (field, span, value) in fields {
                ctx.boxed(&ty, declared.as_ref(), field, *span, value, out);
                spend_expr(value, ctx, out);
            }
        }
        ExprKind::Str(parts) => {
            if parts
                .iter()
                .any(|p| matches!(p, StrPart::Expr(_) | StrPart::Why(_)))
            {
                ctx.add(
                    e,
                    alloc,
                    "string",
                    Ty::Str,
                    Some(Size::Dynamic),
                    out,
                );
            }
            for p in parts {
                if let StrPart::Expr(x) = p {
                    spend_expr(x, ctx, out);
                }
            }
        }
        ExprKind::MethodCall {
            base, name, args, ..
        } => {
            let owner = ctx.ty(base).behind().clone();
            let ty = ctx.ty(e);
            match (&owner, name.trim_end_matches('~')) {
                (Ty::List(_), "push") | (Ty::Map(_, _, _), "put") => {
                    ctx.add(
                        e,
                        alloc,
                        "growth",
                        owner.clone(),
                        Some(Size::Dynamic),
                        out,
                    );
                }
                (Ty::List(_), "copy" | "all" | "found")
                | (Ty::Str | Ty::Data(_, _), "copy")
                | (Ty::Enum(_) | Ty::Optional(..), "copy")
                | (Ty::Map(_, _, _), "keys" | "copy")
                | (Ty::Arena, "copy_out") => {
                    ctx.add(
                        e,
                        SpendKind::Copy,
                        "copy",
                        ty.clone(),
                        Some(Size::Dynamic),
                        out,
                    );
                }
                (Ty::Arena, "alloc" | "alloc_zeroed") => {
                    if let Ty::Span(item) | Ty::MutSpan(item) = &ty {
                        let mut size = match ctx.layout.size_of(item) {
                            Size::Fixed(n) => Size::Fixed(n.max(1)),
                            size => size,
                        };
                        if name == "alloc_zeroed" {
                            size = match (
                                size,
                                args.first()
                                    .and_then(|e| ctx.integer(e)),
                            ) {
                                (Size::Fixed(n), Some(count)) => n
                                    .checked_mul(count)
                                    .map(Size::Fixed)
                                    .unwrap_or(Size::Unknown),
                                (Size::Unknown, _) => Size::Unknown,
                                _ => Size::Dynamic,
                            };
                        }
                        ctx.add(
                            e,
                            alloc,
                            "placement",
                            *item.clone(),
                            Some(size),
                            out,
                        );
                    }
                }
                (_, "ref" | "mut_ref") => {
                    ctx.add(
                        e,
                        SpendKind::Indirection,
                        "reference",
                        ty.clone(),
                        Some(Size::Fixed(8)),
                        out,
                    );
                }
                _ => {}
            }
            if matches!(
                (&owner, name.as_str()),
                (Ty::List(_), "first" | "last" | "at")
                    | (Ty::Map(_, _, _), "get")
                    | (Ty::Span(_) | Ty::MutSpan(_), "get")
            ) {
                ctx.place_read(e, out);
            }
            spend_expr(base, ctx, out);
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            spend_expr(callee, ctx, out);
            for arg in args {
                spend_expr(arg, ctx, out);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            let has_make = ctx
                .types
                .get(callee.as_str())
                .is_some_and(|d| d.make.is_some());
            if callee == "Map"
                || callee == "TreeMap"
                || callee == "Map::with_seed"
                || !has_make
                    && ctx.shared(&ctx.ty(e))
                    && ctx.types.contains_key(callee.as_str())
            {
                ctx.add(
                    e,
                    alloc,
                    if callee.starts_with("Map") || callee.starts_with("TreeMap") {
                        "map"
                    } else {
                        "reference"
                    },
                    ctx.ty(e),
                    None,
                    out,
                );
            }
            ctx.defaults(e, callee, None, out);
            if let Some(p) = crate::primitive(callee) {
                if p.alloc == Some(crate::PrimAlloc::String) {
                    ctx.add(
                        e,
                        alloc,
                        "string",
                        Ty::Str,
                        Some(Size::Dynamic),
                        out,
                    );
                }
            }
            if callee == "print" && args.len() == 1 {
                if let ExprKind::Str(parts) = &args[0].kind {
                    for p in parts {
                        if let StrPart::Expr(inner) = p {
                            spend_expr(inner, ctx, out);
                        }
                    }
                    return;
                }
            }
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::Name(_) => ctx.place_read(e, out),
        ExprKind::Binary { left, right, .. } => {
            spend_expr(left, ctx, out);
            spend_expr(right, ctx, out);
        }
        ExprKind::Range { start, end } => {
            spend_expr(start, ctx, out);
            if let Some(end) = end {
                spend_expr(end, ctx, out);
            }
        }
        ExprKind::Fault(inner) => spend_expr(inner, ctx, out),
        ExprKind::Unary { op, value } => {
            let ty = ctx.ty(e);
            match op {
                fortis_tree::UnOp::Addr | fortis_tree::UnOp::AddrMut => {
                    ctx.pointer_indirect(e.span, &ty, out);
                }
                fortis_tree::UnOp::Deref => {
                    let ptr = ctx.ty(value);
                    ctx.pointer_indirect(e.span, &ptr, out);
                    ctx.indirect_ty(e.span, &ty, out);
                }
                _ => {}
            }
            spend_expr(value, ctx, out);
        }
        ExprKind::Index { base, at } => {
            spend_expr(base, ctx, out);
            spend_expr(at, ctx, out);
            ctx.place_read(e, out);
        }
        ExprKind::Member { base, .. } => {
            spend_expr(base, ctx, out);
            ctx.place_read(e, out);
        }
        ExprKind::Try { base, fault, .. } => {
            spend_expr(base, ctx, out);
            if let Some(fault) = fault {
                spend_expr(fault, ctx, out);
            }
        }
        ExprKind::VariantLit { variant, fields, .. } => {
            let owner = ctx.ty(e);
            let declared = match &owner {
                Ty::Enum(name) => ctx.layout.variant_types(name, variant),
                _ => None,
            };
            for (field, span, v) in fields {
                ctx.boxed(&owner, declared.as_ref(), field, *span, v, out);
                spend_expr(v, ctx, out);
            }
        }
        ExprKind::Chain { first, rest } => {
            spend_expr(first, ctx, out);
            for (_, x) in rest {
                spend_expr(x, ctx, out);
            }
        }
        ExprKind::Match(m) => {
            spend_expr(&m.scrutinee, ctx, out);
            for a in &m.arms {
                a.pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
                spend_expr(&a.value, ctx, out);
            }
        }
        ExprKind::Ask(x) => {
            if matches!(&e.kind, ExprKind::Ask(_)) {
                ctx.add(e, alloc, "request", ctx.ty(e), None, out);
            }
            spend_expr(x, ctx, out);
        }

        ExprKind::Arena(a) => {
            let size = ctx
                .resource(&a.cap)
                .map(Size::Fixed)
                .unwrap_or(Size::Dynamic);
            ctx.add(e, alloc, "arena", Ty::Arena, Some(size), out);
            spend_expr(&a.cap, ctx, out);
            spend_expr(&a.site, ctx, out);
            spend_in(&a.body.statements, ctx, out);
        }
        ExprKind::Block(b) => spend_in(&b.statements, ctx, out),
        ExprKind::ChainCall { base, block, .. } => {
            spend_expr(base, ctx, out);
            spend_in(&block.body.statements, ctx, out);
        }
        ExprKind::SearchCall { .. } => spend_search(e, ctx, out, true),
        ExprKind::Create { name, args } => {
            ctx.add(e, alloc, "cell", ctx.ty(e), None, out);
            ctx.defaults(e, name, None, out);
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty => {}
        ExprKind::Fn(f) => {
            if f.captures.is_empty() {
                return;
            }
            let size = f.captures.iter().try_fold(8u64, |acc, c| {
                let slot = ctx
                    .ty_id(c.id)
                    .and_then(|ty| ctx.layout.slot_size(&ty))?;
                acc.checked_add(slot)
            });
            ctx.add(
                e,
                alloc,
                "closure",
                ctx.ty(e),
                Some(size.map_or(Size::Unknown, Size::Fixed)),
                out,
            );
            for c in &f.captures {
                if c.copy {
                    if let Some(ty) = ctx.ty_id(c.id) {
                        ctx.add_at(
                            c.span,
                            SpendKind::Copy,
                            "copy",
                            ty,
                            None,
                            out,
                        );
                    }
                } else {
                    ctx.place_read_id(c.id, c.name_span, out);
                }
            }
        }
    }
}
