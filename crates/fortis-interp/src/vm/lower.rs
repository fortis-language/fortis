//! Lowering a whole program into a typed [`MirUnit`] for the MIR-VM.

use std::collections::{HashMap, HashSet};

use fortis_check::{CheckArtifact, Ty, copy_name};
use fortis_diagnostics::Span;
use fortis_graph::{
    Graph, Instr, Layer, Op, TypedContext, Untranslated, lower_body_typed, lower_stmt_typed,
};
use fortis_tree::{
    BindingId, Block as TreeBlock, Capture, Expr, ExprKind, Function, GenericParamKind, Param,
    Program, ReturnStmt, Stmt, StrPart, TestDecl, TestKind, TypeExpr,
};

const MAX_SPECIALIZATIONS: usize = 512;

/// Single lowered executable body with metadata needed by the VM.
pub(crate) struct MirBody {
    pub(crate) graph: Graph,
    pub(crate) params: Vec<(BindingId, Option<TypeExpr>)>,
    pub(crate) result_ty: Option<TypeExpr>,
    pub(crate) captures: Vec<BindingId>,
    pub(crate) receiver: Option<BindingId>,
    pub(crate) is_atomic: bool,
    /// Map from `requires` condition index to body index.
    pub(crate) requires_bodies: Vec<usize>,
    /// Span of the original `Stmt` for scenario steps (used for `broke_after`).
    pub(crate) step_span: Option<Span>,
    pub(crate) is_invariant: bool,
    /// Extra `Opt::Some` layers to wrap around `Instr::Store` values at `(block, instr)`.
    pub(crate) store_wraps: HashMap<(u32, usize), usize>,
    /// Target optional depth for `Instr::Store` where `stepped` is `Produced` and `val_ty` was unknown.
    pub(crate) store_opt_depths: HashMap<(u32, usize), usize>,
    /// Extra `Opt::Some` layers to wrap around `End::Return(Some(reg))` at `block`.
    pub(crate) return_wraps: HashMap<u32, usize>,
    /// Specialized callee body name for generic `Op::MethodCall` sites at `(block, instr)`.
    pub(crate) method_targets: HashMap<(u32, usize), String>,
}

/// Complete lowered program executed by the MIR-VM.
pub(crate) struct MirUnit {
    pub(crate) bodies: Vec<MirBody>,
    pub(crate) by_name: HashMap<String, usize>,
    pub(crate) consts: Vec<(String, usize, TypeExpr)>,
    pub(crate) tests: Vec<(String, TestKind, Vec<usize>, Option<usize>)>,
    pub(crate) field_defaults: HashMap<(String, String), usize>,
    pub(crate) variant_defaults: HashMap<(String, String, String), usize>,
    pub(crate) why_spans: HashSet<(u32, u32, u32)>,
}

impl MirUnit {
    pub(crate) fn body_index(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    pub(crate) fn body(&self, idx: usize) -> &MirBody {
        &self.bodies[idx]
    }
}

pub(crate) fn span_key(span: Span) -> (u32, u32, u32) {
    (span.file, span.start, span.end)
}

fn mut_ref_fn(checked: &CheckArtifact) -> impl Fn(Span) -> bool + '_ {
    move |span: Span| matches!(checked.types.get(&span_key(span)), Some(Ty::MutRef(_)))
}

fn copy_checked(checked: &CheckArtifact, bound: &HashMap<String, Ty>) -> CheckArtifact {
    if bound.is_empty() {
        return checked.clone();
    }
    let mut copy = checked.clone();
    for ty in copy.types.values_mut().chain(copy.injections.values_mut()) {
        *ty = fortis_check::substituted(ty, bound);
    }
    for (params, result) in copy.nested.values_mut() {
        for ty in params.iter_mut() {
            *ty = fortis_check::substituted(ty, bound);
        }
        if let Some(ty) = result {
            *ty = fortis_check::substituted(ty, bound);
        }
    }
    copy
}

fn condition_bound(
    chain: &[Span],
    instances: &fortis_check::Instances,
    outer: &HashMap<String, Ty>,
) -> HashMap<String, Ty> {
    let mut cur = outer.clone();
    for site in chain {
        let Some((_, got)) = instances.get(&span_key(*site)) else {
            continue;
        };
        cur = got
            .iter()
            .map(|(g, ty)| (g.clone(), fortis_check::substituted(ty, &cur)))
            .collect();
    }
    cur
}

fn opt_depth(ty: &Ty) -> usize {
    let mut depth = 0;
    let mut cur = ty;
    while let Ty::Optional(inner) = cur {
        depth += 1;
        cur = inner;
    }
    depth
}

fn field_opt_depth(
    program: &Program,
    base_ty: &Ty,
    name: &str,
    bound: &HashMap<String, Ty>,
) -> Option<usize> {
    if let Some((variant, field_name)) = name.split_once('.') {
        let enum_name = match base_ty.behind() {
            Ty::Data(n, _) => n,
            _ => return None,
        };
        let decl = program.enums.iter().find(|e| e.name == *enum_name)?;
        let var = decl.variants.iter().find(|v| v.name == variant)?;
        let field = var.fields.iter().find(|f| f.name == field_name)?;
        return Some(type_expr_opt_depth_bound(&field.ty, bound));
    }
    let (owner, args) = match base_ty.behind() {
        Ty::Data(n, args) => (n, args.as_slice()),
        Ty::Cell(n) => (n, &[][..]),
        _ => return None,
    };
    let decl = program.types.iter().find(|t| t.name == *owner)?;
    let field = decl.fields.iter().find(|f| f.name == name)?;
    let mut local = bound.clone();
    for ((g, _), ty) in decl.generics.iter().zip(args.iter()) {
        local.insert(g.clone(), ty.clone());
    }
    Some(type_expr_opt_depth_bound(&field.ty, &local))
}

fn type_expr_opt_depth_bound(ty: &TypeExpr, bound: &HashMap<String, Ty>) -> usize {
    let mut depth = 0;
    let mut cur = ty;
    while let Some(inner) = cur.optional_inner() {
        depth += 1;
        cur = inner;
    }
    if let Some(name) = cur.plain_name()
        && let Some(sub) = bound.get(name)
    {
        depth += opt_depth(sub);
    }
    depth
}

fn compute_store_wraps(
    program: &Program,
    graph: &Graph,
    checked: &CheckArtifact,
    bound: &HashMap<String, Ty>,
) -> (
    HashMap<(u32, usize), usize>,
    HashMap<(u32, usize), usize>,
    HashMap<u32, usize>,
) {
    let stepped: HashMap<(u32, u32), (Layer, Span)> = graph
        .stepped
        .iter()
        .map(|s| ((s.binding.0, s.value.0), (s.layer, s.step)))
        .collect();
    let mut out = HashMap::new();
    let mut opt_depths = HashMap::new();
    let mut ret_wraps = HashMap::new();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            let Instr::Store { binding, value, .. } = instr else {
                continue;
            };
            let def_op = graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
                Instr::Set { dest, op, .. } if *dest == *value => Some(op),
                _ => None,
            });
            let field_depth = if let Some(Op::Field { base, name }) = def_op {
                graph
                    .reg_types
                    .get(base.0 as usize)
                    .and_then(Option::as_ref)
                    .and_then(|bt| field_opt_depth(program, bt, name, bound))
            } else {
                None
            };
            let val_ty = graph
                .reg_types
                .get(value.0 as usize)
                .and_then(Option::as_ref);
            let val_depth = field_depth.or_else(|| val_ty.map(opt_depth));
            let dest_ty = graph.binding_types.get(binding);
            let mut wraps = 0usize;
            if let Some(&(layer, step_span)) = stepped.get(&(binding.0, value.0)) {
                let step_ty = checked
                    .types
                    .get(&span_key(step_span))
                    .map(|t| fortis_check::substituted(t, bound));
                if !matches!(def_op, Some(Op::WrapMaybe { .. })) {
                    match (&step_ty, val_depth) {
                        (Some(st), Some(vd)) => {
                            if layer == Layer::Produced && opt_depth(st) == vd + 1 {
                                wraps += 1;
                            }
                            if let Some(dt) = dest_ty
                                && opt_depth(dt) == opt_depth(st) + 1
                            {
                                wraps += 1;
                            }
                        }
                        (Some(st), None) if layer == Layer::Produced && opt_depth(st) > 0 => {
                            opt_depths.insert((b_idx as u32, i_idx), opt_depth(st));
                        }
                        _ => {}
                    }
                }
            } else if !matches!(def_op, Some(Op::WrapMaybe { .. }))
                && let (Some(dt), Some(vd)) = (dest_ty, val_depth)
                && opt_depth(dt) == vd + 1
            {
                wraps += 1;
            }
            if wraps > 0 {
                out.insert((b_idx as u32, i_idx), wraps);
            }
        }
        if let fortis_graph::End::Return(Some(reg)) = &block.end
            && let Some(res_ty) = &graph.result
        {
            let def_load = block.instrs.iter().find_map(|i| match i {
                Instr::Set {
                    dest,
                    op: Op::Load { binding, .. },
                    ..
                } if *dest == *reg => Some(*binding),
                _ => None,
            });
            let from_step = def_load.and_then(|b| {
                graph.stepped.iter().find(|s| s.binding == b).and_then(|s| {
                    checked
                        .types
                        .get(&span_key(s.step))
                        .map(|t| fortis_check::substituted(t, bound))
                })
            });
            let val_ty = from_step.as_ref().or_else(|| {
                graph
                    .reg_types
                    .get(reg.0 as usize)
                    .and_then(Option::as_ref)
            });
            if let Some(vt) = val_ty
                && opt_depth(res_ty.behind()) == opt_depth(vt.behind()) + 1
            {
                ret_wraps.insert(b_idx as u32, 1);
            }
        }
    }
    (out, opt_depths, ret_wraps)
}

fn rewrite_generic_calls(
    program: &Program,
    graph: &mut Graph,
    instances: &fortis_check::Instances,
    bound: &HashMap<String, Ty>,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
) -> HashMap<(u32, usize), String> {
    let mut method_targets = HashMap::new();
    for (b_idx, block) in graph.blocks.iter_mut().enumerate() {
        for (i_idx, instr) in block.instrs.iter_mut().enumerate() {
            let Instr::Set { dest, op, span } = instr else {
                continue;
            };
            let local = graph
                .condition_calls
                .get(&(b_idx as u32, i_idx))
                .map(|chain| condition_bound(chain, instances, bound));
            let active = local.as_ref().unwrap_or(bound);
            let spec = if let Some((name, got)) = instances.get(&span_key(*span)) {
                let got: Vec<(String, Ty)> = got
                    .iter()
                    .map(|(g, ty)| (g.clone(), fortis_check::substituted(ty, active)))
                    .collect();
                Some((name.clone(), got))
            } else if let Op::Record { name, .. } = op
                && let Some(d) = program
                    .types
                    .iter()
                    .find(|t| t.name == *name && !t.generics.is_empty())
                && let Some(mut ty) = graph.reg_types.get(dest.0 as usize).and_then(Option::as_ref)
            {
                while let Ty::Optional(inner) = ty {
                    ty = inner;
                }
                if let Ty::Data(_, args) = ty
                    && d.generics.len() == args.len()
                {
                    let got: Vec<(String, Ty)> = d
                        .generics
                        .iter()
                        .zip(args.iter())
                        .map(|((g, _), a)| (g.clone(), fortis_check::substituted(a, active)))
                        .collect();
                    Some((name.clone(), got))
                } else {
                    None
                }
            } else {
                None
            };
            let Some((name, got)) = spec else {
                continue;
            };
            let specialized = copy_name(&name, &got);
            match op {
                Op::Call { callee, .. } => {
                    *callee = specialized;
                }
                Op::MethodCall { .. } | Op::Record { .. } => {
                    method_targets.insert((b_idx as u32, i_idx), specialized);
                }
                _ => {}
            }
            queue.push((name, got));
        }
    }
    method_targets
}

fn collect_why_spans(program: &Program) -> HashSet<(u32, u32, u32)> {
    let mut out = HashSet::new();
    fortis_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Str(parts) = &e.kind {
            for p in parts {
                if let StrPart::Why(at) = p {
                    out.insert(span_key(*at));
                }
            }
        }
    });
    out
}

fn return_expr_block(expr: &Expr) -> TreeBlock {
    TreeBlock {
        statements: vec![Stmt::Return(ReturnStmt {
            value: Some(expr.clone()),
            span: expr.span,
        })],
        tail: false,
        span: expr.span,
    }
}

fn param_bindings(
    resolution: &fortis_tree::Resolution,
    params: &[Param],
) -> Vec<(BindingId, Option<TypeExpr>)> {
    params
        .iter()
        .filter_map(|p| {
            resolution
                .declared_at(p.name_span, &p.name)
                .map(|id| (id, Some(p.ty.clone())))
        })
        .collect()
}

fn typed_params(
    resolution: &fortis_tree::Resolution,
    params: &[Param],
    tys: &[Ty],
) -> Vec<(BindingId, String, Ty)> {
    params
        .iter()
        .zip(tys.iter())
        .filter_map(|(p, ty)| {
            resolution
                .declared_at(p.name_span, &p.name)
                .map(|id| (id, p.name.clone(), ty.clone()))
        })
        .collect()
}

fn receiver_of_method(
    resolution: &fortis_tree::Resolution,
    m: &fortis_tree::Method,
) -> Option<BindingId> {
    resolution.declared_at(m.name_span, "state")
}

struct Builder<'a> {
    program: &'a Program,
    base_checked: &'a CheckArtifact,
    layout: fortis_check::Layout,
    unit: MirUnit,
    queue: Vec<(String, Vec<(String, Ty)>)>,
    seen_copies: HashSet<String>,
    strict_verify: bool,
}

impl<'a> Builder<'a> {
    fn push_body(&mut self, name: String, body: MirBody) -> usize {
        let idx = self.unit.bodies.len();
        self.unit.by_name.insert(name, idx);
        self.unit.bodies.push(body);
        idx
    }

    fn verify(&self, graph: &Graph, name: &str) {
        #[cfg(debug_assertions)]
        {
            if !self.strict_verify {
                return;
            }
            if let Err(err) = fortis_graph::verify_graph(
                graph,
                None,
                Some(&self.base_checked.sites),
                false,
            ) {
                panic!("MIR verification failed for `{name}`: {err}");
            }
        }
        let _ = (graph, name);
    }

    fn finish_body(
        &mut self,
        name: String,
        mut graph: Graph,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
        params: Vec<(BindingId, Option<TypeExpr>)>,
        result_ty: Option<TypeExpr>,
        captures: Vec<BindingId>,
        receiver: Option<BindingId>,
        is_atomic: bool,
        requires_bodies: Vec<usize>,
        step_span: Option<Span>,
        is_invariant: bool,
        nested: Vec<(String, Function, Vec<Capture>)>,
    ) -> Result<usize, Untranslated> {
        let method_targets = rewrite_generic_calls(
            self.program,
            &mut graph,
            &checked.instances,
            bound,
            &mut self.queue,
        );
        self.verify(&graph, &name);
        let (store_wraps, store_opt_depths, return_wraps) =
            compute_store_wraps(self.program, &graph, checked, bound);
        let idx = self.push_body(
            name,
            MirBody {
                graph,
                params,
                result_ty,
                captures,
                receiver,
                is_atomic,
                requires_bodies,
                step_span,
                is_invariant,
                store_wraps,
                store_opt_depths,
                return_wraps,
                method_targets,
            },
        );
        self.lower_nested(nested, checked, bound)?;
        Ok(idx)
    }

    fn lower_and_push(
        &mut self,
        kind: &'static str,
        name: String,
        body: &TreeBlock,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
        binding: Option<BindingId>,
        params: Vec<(BindingId, Option<TypeExpr>)>,
        typed_p: Vec<(BindingId, String, Ty)>,
        result_ty: Option<TypeExpr>,
        result_checked: Option<&Ty>,
        captures: Vec<BindingId>,
        receiver: Option<BindingId>,
        is_atomic: bool,
        requires_bodies: Vec<usize>,
    ) -> Result<usize, Untranslated> {
        let mut_ref = mut_ref_fn(checked);
        let ctx = TypedContext {
            params: &typed_p,
            result: result_checked,
            checked,
            bound,
        };
        let (graph, nested) = lower_body_typed(
            kind,
            &name,
            body,
            &checked.resolution,
            &mut_ref,
            binding,
            &ctx,
        )?;
        self.finish_body(
            name,
            graph,
            checked,
            bound,
            params,
            result_ty,
            captures,
            receiver,
            is_atomic,
            requires_bodies,
            None,
            false,
            nested,
        )
    }

    fn lower_nested(
        &mut self,
        nested: Vec<(String, Function, Vec<Capture>)>,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
    ) -> Result<(), Untranslated> {
        for (name, f, captures) in nested {
            let key = span_key(f.name_span);
            let (tys, result) = checked
                .nested
                .get(&key)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), None));
            let tys: Vec<Ty> = tys
                .iter()
                .map(|t| fortis_check::substituted(t, bound))
                .collect();
            let result = result.as_ref().map(|t| fortis_check::substituted(t, bound));
            let binding = checked.resolution.declared_at(f.name_span, &f.name);
            let p_binds = param_bindings(&checked.resolution, &f.params);
            let t_params = typed_params(&checked.resolution, &f.params, &tys);
            let cap_ids: Vec<BindingId> = captures
                .iter()
                .filter_map(|c| checked.resolution.declared_at(c.name_span, &c.name))
                .collect();
            self.lower_and_push(
                "function",
                name,
                &f.body,
                checked,
                bound,
                binding,
                p_binds,
                t_params,
                f.result.clone(),
                result.as_ref(),
                cap_ids,
                None,
                false,
                Vec::new(),
            )?;
        }
        Ok(())
    }

    fn lower_requires(
        &mut self,
        owner: &str,
        f: &Function,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
        typed_p: &[(BindingId, String, Ty)],
    ) -> Result<Vec<usize>, Untranslated> {
        let mut out = Vec::new();
        for (i, req) in f.requires.iter().enumerate() {
            let block = return_expr_block(req);
            let name = format!("$req:{owner}:{i}");
            let idx = self.lower_and_push(
                "function",
                name,
                &block,
                checked,
                bound,
                None,
                param_bindings(&checked.resolution, &f.params),
                typed_p.to_vec(),
                None,
                Some(&Ty::Bool),
                Vec::new(),
                None,
                false,
                Vec::new(),
            )?;
            out.push(idx);
        }
        Ok(out)
    }

    fn lower_defaults(&mut self) -> Result<(), Untranslated> {
        let empty_bound = HashMap::new();
        let checked = self.base_checked;
        for d in &self.program.types {
            if !d.generics.is_empty() {
                continue;
            }
            for f in &d.fields {
                let Some(def) = &f.default else {
                    continue;
                };
                let block = return_expr_block(def);
                let name = format!("$field:{}.{}", d.name, f.name);
                let res_ty = checked
                    .types
                    .get(&span_key(def.span))
                    .cloned();
                let idx = self.lower_and_push(
                    "default",
                    name,
                    &block,
                    checked,
                    &empty_bound,
                    None,
                    Vec::new(),
                    Vec::new(),
                    Some(f.ty.clone()),
                    res_ty.as_ref(),
                    Vec::new(),
                    None,
                    false,
                    Vec::new(),
                )?;
                self.unit
                    .field_defaults
                    .insert((d.name.clone(), f.name.clone()), idx);
            }
        }
        for e in &self.program.enums {
            for v in &e.variants {
                for f in &v.fields {
                    let Some(def) = &f.default else {
                        continue;
                    };
                    let block = return_expr_block(def);
                    let name = format!("$vfield:{}.{}.{}", e.name, v.name, f.name);
                    let res_ty = checked
                        .types
                        .get(&span_key(def.span))
                        .cloned();
                    let idx = self.lower_and_push(
                        "default",
                        name,
                        &block,
                        checked,
                        &empty_bound,
                        None,
                        Vec::new(),
                        Vec::new(),
                        Some(f.ty.clone()),
                        res_ty.as_ref(),
                        Vec::new(),
                        None,
                        false,
                        Vec::new(),
                    )?;
                    self.unit
                        .variant_defaults
                        .insert((e.name.clone(), v.name.clone(), f.name.clone()), idx);
                }
            }
        }
        Ok(())
    }

    fn lower_test(&mut self, d: &TestDecl) -> Result<(), Untranslated> {
        let empty_bound = HashMap::new();
        let checked = self.base_checked;
        let has_inv = d.kind == TestKind::Scenario && has_invariant_recursive(&d.body);
        if !has_inv {
            let name = format!("$test:{}", d.name);
            let idx = self.lower_and_push(
                if d.kind == TestKind::Scenario { "scenario" } else { "test" },
                name,
                &d.body,
                checked,
                &empty_bound,
                None,
                Vec::new(),
                Vec::new(),
                None,
                None,
                Vec::new(),
                None,
                false,
                Vec::new(),
            )?;
            self.unit.tests.push((d.name.clone(), d.kind, Vec::new(), Some(idx)));
            return Ok(());
        }
        if has_nested_step(&d.body) {
            let mut body = d.body.clone();
            let mut inv_count = 0usize;
            self.instrument_scenario(&d.name, &mut body, &mut inv_count)?;
            let name = format!("$test:{}", d.name);
            let mut_ref = mut_ref_fn(checked);
            let ctx = TypedContext {
                params: &[],
                result: None,
                checked,
                bound: &empty_bound,
            };
            let (mut graph, nested) = lower_body_typed(
                "scenario",
                &name,
                &body,
                &checked.resolution,
                &mut_ref,
                None,
                &ctx,
            )?;
            for block in &graph.blocks {
                for instr in &block.instrs {
                    if let Instr::Set {
                        dest,
                        op: Op::Call { callee, .. },
                        ..
                    } = instr
                        && callee.starts_with("$inv_")
                    {
                        let slot = dest.0 as usize;
                        if graph.reg_types.len() <= slot {
                            graph.reg_types.resize(slot + 1, None);
                        }
                        graph.reg_types[slot] = Some(Ty::Unit);
                    }
                }
            }
            let idx = self.finish_body(
                name,
                graph,
                checked,
                &empty_bound,
                Vec::new(),
                None,
                Vec::new(),
                None,
                false,
                Vec::new(),
                None,
                false,
                nested,
            )?;
            self.unit.tests.push((d.name.clone(), d.kind, Vec::new(), Some(idx)));
            return Ok(());
        }
        let mut steps = Vec::new();
        let mut_ref = mut_ref_fn(checked);
        let ctx = TypedContext {
            params: &[],
            result: None,
            checked,
            bound: &empty_bound,
        };
        for (i, stmt) in d.body.statements.iter().enumerate() {
            let (is_invariant, span, name, graph, nested) = match stmt {
                Stmt::Invariant(cond) => {
                    let block = return_expr_block(cond);
                    let name = format!("$inv:{}:{i}", d.name);
                    let (g, n) = lower_body_typed(
                        "invariant",
                        &name,
                        &block,
                        &checked.resolution,
                        &mut_ref,
                        None,
                        &ctx,
                    )?;
                    (true, cond.span, name, g, n)
                }
                _ => {
                    let name = format!("$step:{}:{i}", d.name);
                    let (g, n) = lower_stmt_typed(
                        "step",
                        &name,
                        stmt,
                        &checked.resolution,
                        &mut_ref,
                        &ctx,
                    )?;
                    (false, stmt_span(stmt), name, g, n)
                }
            };
            let idx = self.finish_body(
                name,
                graph,
                checked,
                &empty_bound,
                Vec::new(),
                None,
                Vec::new(),
                None,
                false,
                Vec::new(),
                Some(span),
                is_invariant,
                nested,
            )?;
            steps.push(idx);
        }
        self.unit.tests.push((d.name.clone(), d.kind, steps, None));
        Ok(())
    }

    fn instrument_scenario(
        &mut self,
        test_name: &str,
        block: &mut TreeBlock,
        inv_count: &mut usize,
    ) -> Result<(), Untranslated> {
        let empty_bound = HashMap::new();
        let checked = self.base_checked;
        let orig = std::mem::take(&mut block.statements);
        let mut out = Vec::with_capacity(orig.len() * 2);
        for mut stmt in orig {
            match &mut stmt {
                Stmt::Invariant(cond) => {
                    let cond_span = cond.span;
                    let inv_block = return_expr_block(cond);
                    let inv_name = format!("$inv:{test_name}:{}", *inv_count);
                    *inv_count += 1;
                    let idx = self.lower_and_push(
                        "invariant",
                        inv_name,
                        &inv_block,
                        checked,
                        &empty_bound,
                        None,
                        Vec::new(),
                        Vec::new(),
                        None,
                        None,
                        Vec::new(),
                        None,
                        true,
                        Vec::new(),
                    )?;
                    out.push(Stmt::Expr(Expr {
                        span: cond_span,
                        kind: ExprKind::Call {
                            callee: format!("$inv_reg:{idx}"),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                    }));
                }
                Stmt::If(i) => {
                    self.instrument_scenario(test_name, &mut i.then_block, inv_count)?;
                    if let Some(el) = &mut i.else_block {
                        self.instrument_scenario(test_name, el, inv_count)?;
                    }
                    out.push(stmt);
                }
                Stmt::While(w) => {
                    let sp = w.cond.span.to(w.body.span);
                    self.instrument_scenario(test_name, &mut w.body, inv_count)?;
                    out.push(stmt);
                    out.push(Stmt::Expr(Expr {
                        span: sp,
                        kind: ExprKind::Call {
                            callee: "$inv_check".to_string(),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                    }));
                }
                Stmt::For(f) => {
                    self.instrument_scenario(test_name, &mut f.body, inv_count)?;
                    out.push(stmt);
                }
                Stmt::Undo(b) => {
                    self.instrument_scenario(test_name, b, inv_count)?;
                    out.push(stmt);
                }
                Stmt::Assign(_)
                | Stmt::Expr(_)
                | Stmt::Discard(_)
                | Stmt::Post(_)
                | Stmt::Drain(_)
                | Stmt::Emit(_) => {
                    let sp = stmt_span(&stmt);
                    out.push(stmt);
                    out.push(Stmt::Expr(Expr {
                        span: sp,
                        kind: ExprKind::Call {
                            callee: "$inv_check".to_string(),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                    }));
                }
                _ => out.push(stmt),
            }
        }
        block.statements = out;
        Ok(())
    }

    fn drain_specializations(&mut self) -> Result<(), Untranslated> {
        let generic_sigs = fortis_check::generic_signatures(self.program);
        for (name, got) in self.base_checked.instances.values() {
            if !name.contains('.')
                && self
                    .program
                    .types
                    .iter()
                    .any(|d| d.name == *name && !d.generics.is_empty())
                && got.iter().all(|(_, ty)| !ty.mentions_var(None))
            {
                self.queue.push((name.clone(), got.clone()));
            }
        }
        // Also pick up generic struct types instantiated solely via struct literals.
        for ty in self.base_checked.types.values() {
            let mut cur = ty;
            while let Ty::Optional(inner) = cur {
                cur = inner;
            }
            if let Ty::Data(name, args) = cur
                && let Some(d) = self
                    .program
                    .types
                    .iter()
                    .find(|d| d.name == *name && !d.generics.is_empty())
                && d.generics.len() == args.len()
                && args.iter().all(|a| !a.mentions_var(None))
            {
                let got: Vec<(String, Ty)> = d
                    .generics
                    .iter()
                    .zip(args.iter())
                    .map(|((g, _), a)| (g.clone(), a.clone()))
                    .collect();
                self.queue.push((name.clone(), got));
            }
        }
        while let Some((name, got)) = self.queue.pop() {
            if got.iter().any(|(_, ty)| ty.mentions_var(None)) {
                continue;
            }
            let copy = copy_name(&name, &got);
            if self.seen_copies.contains(&copy) || self.seen_copies.len() >= MAX_SPECIALIZATIONS {
                continue;
            }
            self.seen_copies.insert(copy.clone());
            let bound: HashMap<String, Ty> = got.into_iter().collect();
            let checked = copy_checked(self.base_checked, &bound);

            if let Some(f) = self.program.functions.iter().find(|f| f.name == name) {
                let declared = generic_sigs
                    .iter()
                    .find(|g| g.0 == name)
                    .map(|(_, _, p, r)| (p.clone(), r.clone()));
                let (p_tys, res_ty) = match declared {
                    Some((p, r)) => (
                        p.iter().map(|t| fortis_check::substituted(t, &bound)).collect::<Vec<_>>(),
                        r.as_ref().map(|t| fortis_check::substituted(t, &bound)),
                    ),
                    None => (Vec::new(), None),
                };
                let t_params = typed_params(&checked.resolution, &f.params, &p_tys);
                let reqs = self.lower_requires(&copy, f, &checked, &bound, &t_params)?;
                self.lower_and_push(
                    "function",
                    copy,
                    &f.body,
                    &checked,
                    &bound,
                    None,
                    param_bindings(&checked.resolution, &f.params),
                    t_params,
                    f.result.clone(),
                    res_ty.as_ref(),
                    Vec::new(),
                    None,
                    false,
                    reqs,
                )?;
                continue;
            }

            if let Some((owner, method)) = name.split_once('.') {
                if let Some(d) = self.program.types.iter().find(|d| d.name == owner)
                    && let Some(m) = d.methods.iter().find(|m| m.name == method)
                {
                    let (p_tys, res_ty): (Vec<Ty>, Option<Ty>) = self
                        .layout
                        .method_types(owner, method)
                        .map(|(p, r)| {
                            (
                                p.iter().map(|t| fortis_check::substituted(t, &bound)).collect(),
                                r.as_ref().map(|t| fortis_check::substituted(t, &bound)),
                            )
                        })
                        .unwrap_or_default();
                    let p_tys_no_recv = if p_tys.len() >= 1 {
                        &p_tys[1..]
                    } else {
                        &p_tys[..]
                    };
                    let t_params = typed_params(&checked.resolution, &m.params, p_tys_no_recv);
                    let recv = receiver_of_method(&checked.resolution, m);
                    self.lower_and_push(
                        "method",
                        copy,
                        &m.body,
                        &checked,
                        &bound,
                        None,
                        param_bindings(&checked.resolution, &m.params),
                        t_params,
                        m.result.clone(),
                        res_ty.as_ref(),
                        Vec::new(),
                        recv,
                        m.atomic,
                        Vec::new(),
                    )?;
                }
                continue;
            }

            if let Some(d) = self.program.types.iter().find(|d| d.name == name) {
                // Guard against non-generic structs accidentally queued or empty bounds.
                if d.fields.iter().any(|f| f.default.is_some()) {
                    for f in &d.fields {
                        let Some(def) = &f.default else {
                            continue;
                        };
                        if self
                            .unit
                            .field_defaults
                            .contains_key(&(copy.clone(), f.name.clone()))
                        {
                            continue;
                        }
                        let block = return_expr_block(def);
                        let f_name = format!("$field:{copy}.{}", f.name);
                        let res_ty = checked
                            .types
                            .get(&span_key(def.span))
                            .cloned();
                        let idx = self.lower_and_push(
                            "default",
                            f_name,
                            &block,
                            &checked,
                            &bound,
                            None,
                            Vec::new(),
                            Vec::new(),
                            Some(f.ty.clone()),
                            res_ty.as_ref(),
                            Vec::new(),
                            None,
                            false,
                            Vec::new(),
                        )?;
                        self.unit
                            .field_defaults
                            .insert((copy.clone(), f.name.clone()), idx);
                    }
                }
                if let Some(make) = &d.make {
                    let (p_tys, res_ty): (Vec<Ty>, Option<Ty>) = self
                        .layout
                        .constructor_types(&name)
                        .map(|(p, r)| {
                            (
                                p.iter().map(|t| fortis_check::substituted(t, &bound)).collect(),
                                Some(fortis_check::substituted(&r, &bound)),
                            )
                        })
                        .unwrap_or_default();
                    let t_params = typed_params(&checked.resolution, &make.params, &p_tys);
                    self.lower_and_push(
                        "constructor",
                        copy,
                        &make.body,
                        &checked,
                        &bound,
                        None,
                        param_bindings(&checked.resolution, &make.params),
                        t_params,
                        make.result.clone(),
                        res_ty.as_ref(),
                        Vec::new(),
                        None,
                        false,
                        Vec::new(),
                    )?;
                }
            }
        }
        Ok(())
    }
}

fn has_invariant_recursive(block: &TreeBlock) -> bool {
    block.statements.iter().any(|s| match s {
        Stmt::Invariant(_) => true,
        Stmt::If(i) => {
            has_invariant_recursive(&i.then_block)
                || i.else_block.as_ref().is_some_and(has_invariant_recursive)
        }
        Stmt::While(w) => has_invariant_recursive(&w.body),
        Stmt::For(f) => has_invariant_recursive(&f.body),
        Stmt::Undo(b) => has_invariant_recursive(b),
        _ => false,
    })
}

fn has_nested_step(block: &TreeBlock) -> bool {
    block.statements.iter().any(|s| {
        matches!(
            s,
            Stmt::If(_) | Stmt::While(_) | Stmt::For(_) | Stmt::Undo(_)
        )
    })
}

fn stmt_span(s: &Stmt) -> Span {
    match s {
        Stmt::Let(l) => l.name_span.to(l.value.span),
        Stmt::Assign(a) => a.name_span.to(a.value.span),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Post(e)
        | Stmt::Emit(e)
        | Stmt::Drain(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => e.span,
        Stmt::Return(r) => r.span,
        Stmt::If(i) => i.cond.span.to(i.then_block.span),
        Stmt::While(w) => w.cond.span.to(w.body.span),
        Stmt::For(f) => f.name_span.to(f.body.span),
        Stmt::Undo(b) => b.span,
        Stmt::Fn(f) => f.name_span.to(f.body.span),
        Stmt::Break(sp) | Stmt::Continue(sp) => *sp,
    }
}

pub(crate) fn build_unit(
    program: &Program,
    checked: &CheckArtifact,
) -> Result<MirUnit, Untranslated> {
    build_unit_with_verify(program, checked, true)
}

pub(crate) fn build_unit_with_verify(
    program: &Program,
    checked: &CheckArtifact,
    strict_verify: bool,
) -> Result<MirUnit, Untranslated> {
    let layout = fortis_check::Layout::new(program);
    let sigs: HashMap<String, (Vec<Ty>, Option<Ty>)> = fortis_check::signatures(program)
        .into_iter()
        .map(|(n, p, r)| (n, (p, r)))
        .collect();
    let unit = MirUnit {
        bodies: Vec::new(),
        by_name: HashMap::new(),
        consts: Vec::new(),
        tests: Vec::new(),
        field_defaults: HashMap::new(),
        variant_defaults: HashMap::new(),
        why_spans: collect_why_spans(program),
    };
    let mut builder = Builder {
        program,
        base_checked: checked,
        layout,
        unit,
        queue: Vec::new(),
        seen_copies: HashSet::new(),
        strict_verify,
    };
    let empty_bound = HashMap::new();

    for c in &program.consts {
        let block = return_expr_block(&c.value);
        let key = span_key(c.value.span);
        let res_ty = checked
            .injections
            .get(&key)
            .or_else(|| checked.types.get(&key))
            .cloned();
        let name = format!("$const:{}", c.name);
        let idx = builder.lower_and_push(
            "const",
            name,
            &block,
            checked,
            &empty_bound,
            None,
            Vec::new(),
            Vec::new(),
            Some(c.ty.clone()),
            res_ty.as_ref(),
            Vec::new(),
            None,
            false,
            Vec::new(),
        )?;
        builder.unit.consts.push((c.name.clone(), idx, c.ty.clone()));
    }

    for f in &program.functions {
        if strict_verify
            && f.generics
                .iter()
                .any(|g| matches!(g.kind, GenericParamKind::Type { .. }))
        {
            continue;
        }
        let (p_tys, res_ty) = sigs
            .get(&f.name)
            .cloned()
            .unwrap_or_else(|| (Vec::new(), None));
        let t_params = typed_params(&checked.resolution, &f.params, &p_tys);
        let reqs = builder.lower_requires(&f.name, f, checked, &empty_bound, &t_params)?;
        builder.lower_and_push(
            "function",
            f.name.clone(),
            &f.body,
            checked,
            &empty_bound,
            None,
            param_bindings(&checked.resolution, &f.params),
            t_params,
            f.result.clone(),
            res_ty.as_ref(),
            Vec::new(),
            None,
            false,
            reqs,
        )?;
    }

    for d in &program.types {
        if !d.generics.is_empty() {
            continue;
        }
        if let Some(make) = &d.make {
            let (p_tys, res_ty) = builder
                .layout
                .constructor_types(&d.name)
                .map(|(p, r)| (p, Some(r)))
                .unwrap_or_default();
            let t_params = typed_params(&checked.resolution, &make.params, &p_tys);
            builder.lower_and_push(
                "constructor",
                d.name.clone(),
                &make.body,
                checked,
                &empty_bound,
                None,
                param_bindings(&checked.resolution, &make.params),
                t_params,
                make.result.clone(),
                res_ty.as_ref(),
                Vec::new(),
                None,
                false,
                Vec::new(),
            )?;
        }
        for m in &d.methods {
            let full = format!("{}.{}", d.name, m.name);
            let (p_tys, res_ty) = builder
                .layout
                .method_types(&d.name, &m.name)
                .unwrap_or_default();
            let skip = 1usize;
            let p_tys_no_recv = if p_tys.len() >= skip {
                &p_tys[skip..]
            } else {
                &p_tys[..]
            };
            let t_params = typed_params(&checked.resolution, &m.params, p_tys_no_recv);
            let recv = receiver_of_method(&checked.resolution, m);
            builder.lower_and_push(
                "method",
                full,
                &m.body,
                checked,
                &empty_bound,
                None,
                param_bindings(&checked.resolution, &m.params),
                t_params,
                m.result.clone(),
                res_ty.as_ref(),
                Vec::new(),
                recv,
                m.atomic,
                Vec::new(),
            )?;
        }
    }

    builder.lower_defaults()?;

    for d in &program.tests {
        builder.lower_test(d)?;
    }

    builder.drain_specializations()?;

    Ok(builder.unit)
}
