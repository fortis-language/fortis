//! Lowering a whole program into a typed [`MirUnit`] for the MIR-VM.

use std::collections::{BTreeMap, HashMap, HashSet};

use fortis_check::{CheckArtifact, Ty, copy_name};
use fortis_diagnostics::Span;
use fortis_graph::facts::{self, FactResult};
use fortis_graph::{
    BlockId, Graph, Instr, Lifted, MirMeta, Op, RequiresClause, TypedContext, Untranslated,
    lower_body_for_analysis,
    lower_stmt_for_analysis,
};
use fortis_tree::{
    BinOp, BindingId, Block as TreeBlock, Expr, ExprKind, Function, GenericParamKind, Param,
    Program, ReturnStmt, Stmt, StrPart, TestDecl, TestKind, TypeExpr,
};

const MAX_SPECIALIZATIONS: usize = 512;

/// Single lowered executable body with metadata needed by the VM.
pub struct MirBody {
    pub name: String,
    pub graph: Graph,
    pub facts: FactResult,
    pub(crate) params: Vec<(BindingId, Option<TypeExpr>)>,
    pub(crate) result_ty: Option<TypeExpr>,
    pub captures: Vec<BindingId>,
    pub(crate) receiver: Option<BindingId>,
    pub(crate) is_atomic: bool,
    /// Whether a failed handler restores a deep snapshot of the cell state.
    pub(crate) atomic_snapshot: bool,
    /// Span of the original `Stmt` for scenario steps (used for `broke_after`).
    pub(crate) step_span: Option<Span>,
    pub(crate) is_invariant: bool,
    /// Specialized callee body name for generic `Op::MethodCall` sites at `(block, instr)`.
    pub method_targets: HashMap<(u32, usize), String>,
}

/// A source call with preconditions, lowered into a body of its own.
pub(crate) struct GuardedCall {
    pub(crate) span: Span,
    pub(crate) body: usize,
    /// The callee's clauses in declaration order.
    pub(crate) clauses: Vec<RequiresClause>,
    pub(crate) logical: BTreeMap<BlockId, BinOp>,
}

/// Complete lowered program executed by the MIR-VM.
pub struct MirUnit {
    pub bodies: Vec<MirBody>,
    pub by_name: HashMap<String, usize>,
    pub(crate) consts: Vec<(String, usize, TypeExpr)>,
    pub(crate) tests: Vec<(String, TestKind, Vec<usize>, Option<usize>)>,
    pub field_defaults: HashMap<(String, String), usize>,
    pub variant_defaults: HashMap<(String, String, String), usize>,
    pub why_spans: HashSet<Span>,
    /// Filled only when the unit is built for `unmet_requires`.
    pub(crate) calls: Vec<GuardedCall>,
}

impl MirUnit {
    pub(crate) fn body_index(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    pub(crate) fn body(&self, idx: usize) -> &MirBody {
        &self.bodies[idx]
    }
}

fn rewrite_generic_calls(
    program: &Program,
    graph: &mut Graph,
    checked: &CheckArtifact,
    nodes: &fortis_check::NodesBySpan,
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
                .and_then(|chain| checked.condition_bound(chain, bound));
            let active = local.as_ref().unwrap_or(bound);
            let spec = if let Some((name, got)) = nodes.get(&checked.instances, *span) {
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
                while let Ty::Optional(inner, _) = ty {
                    ty = inner;
                }
                if let Ty::Data(_, args) = ty
                    && d.generics.len() == args.len()
                {
                    let got: Vec<(String, Ty)> = d
                        .generics
                        .iter()
                        .zip(args.iter())
                        .map(|((g, _), a)| (g.clone(), a.clone()))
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

fn collect_why_spans(program: &Program) -> HashSet<Span> {
    let mut out = HashSet::new();
    fortis_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Str(parts) = &e.kind {
            for p in parts {
                if let StrPart::Why(at) = p {
                    out.insert(*at);
                }
            }
        }
    });
    out
}

fn return_expr_block(expr: &Expr) -> TreeBlock {
    TreeBlock {
        id: fortis_tree::NodeId::DUMMY,
        statements: vec![Stmt::Return(ReturnStmt {
            value: Some(expr.clone()),
            span: expr.span,
            local: false,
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

fn has_type_generics(f: &Function) -> bool {
    f.generics
        .iter()
        .any(|g| matches!(g.kind, GenericParamKind::Type { .. }))
}

fn receiver_of_method(
    resolution: &fortis_tree::Resolution,
    m: &fortis_tree::Method,
) -> Option<BindingId> {
    resolution.declared_at(m.name_span, "state")
}

struct Builder<'a> {
    program: &'a Program,
    constants: Option<&'a crate::ConstValues>,
    base_checked: &'a CheckArtifact,
    nodes: &'a fortis_check::NodesBySpan,
    layout: fortis_check::Layout,
    unit: MirUnit,
    queue: Vec<(String, Vec<(String, Ty)>)>,
    seen_copies: HashSet<String>,
    #[cfg(debug_assertions)]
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
        meta: MirMeta,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
        params: Vec<(BindingId, Option<TypeExpr>)>,
        result_ty: Option<TypeExpr>,
        captures: Vec<BindingId>,
        receiver: Option<BindingId>,
        is_atomic: bool,
        step_span: Option<Span>,
        is_invariant: bool,
        nested: Vec<Lifted>,
    ) -> Result<usize, Untranslated> {
        let method_targets = rewrite_generic_calls(
            self.program,
            &mut graph,
            checked,
            self.nodes,
            bound,
            &mut self.queue,
        );
        self.verify(&graph, &name);
        let facts = self.constants.map_or_else(FactResult::default, |constants| {
            facts::analyze_with(
                &graph,
                &meta,
                &|name| constants.fact(name),
                &checked.contracts,
            )
        });
        let atomic_snapshot = is_atomic && {
            let owner = name.split_once('.').map(|(owner, _)| {
                owner.split('<').next().unwrap_or(owner)
            });
            let method = name.split_once('.').map(|(_, method)| method);
            owner
                .zip(method)
                .and_then(|(owner, method)| {
                    self.program
                        .types
                        .iter()
                        .find(|d| d.name == owner)
                        .and_then(|d| {
                            d.methods
                                .iter()
                                .find(|m| m.name == method)
                        })
                })
                .is_some_and(fortis_check::is_atomic_snapshot)
        };
        let idx = self.push_body(
            name.clone(),
            MirBody {
                name,
                graph,
                facts,
                params,
                result_ty,
                captures,
                receiver,
                is_atomic,
                atomic_snapshot,
                step_span,
                is_invariant,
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
    ) -> Result<usize, Untranslated> {
        let ctx = TypedContext {
            params: &typed_p,
            result: result_checked,
            meta: checked.lower_meta(),
            bound,
            program: Some(self.program),
            field_type: fortis_check::Layout::program_field_type,
            nodes: self.nodes,
        };
        let (graph, nested, meta) = lower_body_for_analysis(
            kind,
            &name,
            body,
            binding,
            &ctx,
        )?;
        self.finish_body(
            name,
            graph,
            meta,
            checked,
            bound,
            params,
            result_ty,
            captures,
            receiver,
            is_atomic,
            None,
            false,
            nested,
        )
    }

    fn lower_nested(
        &mut self,
        nested: Vec<Lifted>,
        checked: &CheckArtifact,
        bound: &HashMap<String, Ty>,
    ) -> Result<(), Untranslated> {
        for Lifted { name, function: f, captures, condition_calls } in nested {
            let local = checked.condition_bound(&condition_calls, bound);
            let bound = local.as_ref().unwrap_or(bound);
            let nested = checked.nested.get(f.id);
            let tys: Vec<Ty> = nested.into_iter().flat_map(|(params, _)| params)
                .map(|t| fortis_check::substituted(t, bound))
                .collect();
            let result = nested.and_then(|(_, result)| result.as_ref())
                .map(|t| fortis_check::substituted(t, bound));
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
            )?;
        }
        Ok(())
    }

    /// Lowers every source call with preconditions into its own body, so calls
    /// in dead code, unused functions, and separate clauses are covered too.
    /// A generic callee is considered only if the program itself instantiates it.
    fn lower_calls(&mut self) -> Result<(), Untranslated> {
        let empty_bound = HashMap::new();
        let checked = self.base_checked;
        // Clauses are lowered at call sites, so a function nobody calls has
        // not queued the generic callees its own clauses instantiate.
        for f in self.program.functions.iter().filter(|f| !has_type_generics(f)) {
            for req in &f.requires {
                fortis_tree::walk::expression_with(req, &mut |e| {
                    self.queue.extend(checked.instances.get(e.id).cloned());
                });
            }
        }
        self.drain_specializations()?;
        let instantiated = self.seen_copies.clone();
        let mut calls = Vec::new();
        fortis_tree::walk::expressions(self.program, &mut |e| {
            if let ExprKind::Call { callee, .. } = &e.kind
                && checked.resolution.checks_entry(callee, e.span)
                && checked.instances.get(e.id).is_none_or(|(name, got)| {
                    instantiated.contains(&copy_name(name, got))
                })
            {
                calls.push(e);
            }
        });
        let ctx = TypedContext {
            params: &[],
            result: None,
            meta: checked.lower_meta(),
            bound: &empty_bound,
            program: Some(self.program),
            field_type: fortis_check::Layout::program_field_type,
            nodes: self.nodes,
        };
        for call in calls {
            let name = format!("$call:{}", call.id.0);
            let stmt = Stmt::Expr(call.clone());
            // An argument that needs the enclosing body has no graph of its own.
            let Ok((graph, nested, meta)) =
                lower_stmt_for_analysis("call", &name, &stmt, &ctx)
            else {
                continue;
            };
            if nested.iter().any(|n| n.condition_calls.is_empty())
                || fortis_graph::verify_graph(&graph, None, Some(&checked.sites), false).is_err()
            {
                continue;
            }
            let clauses = meta
                .requires
                .iter()
                .filter(|clause| clause.calls == [call.id])
                .cloned()
                .collect();
            let logical = meta.logical.clone();
            let body = self.finish_body(
                name,
                graph,
                meta,
                checked,
                &empty_bound,
                Vec::new(),
                None,
                Vec::new(),
                None,
                false,
                None,
                false,
                nested,
            )?;
            self.unit.calls.push(GuardedCall { span: call.span, body, clauses, logical });
        }
        self.drain_specializations()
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
                let res_ty = self.layout.resolve_expr(&f.ty);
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
                    let res_ty = self.layout.resolve_expr(&f.ty);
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
            )?;
            self.unit.tests.push((d.name.clone(), d.kind, Vec::new(), Some(idx)));
            return Ok(());
        }
        if has_nested_step(&d.body) {
            let mut body = d.body.clone();
            let mut inv_count = 0usize;
            self.instrument_scenario(&d.name, &mut body, &mut inv_count)?;
            let name = format!("$test:{}", d.name);
            let ctx = TypedContext {
                params: &[],
                result: None,
                meta: checked.lower_meta(),
                bound: &empty_bound,
                program: Some(self.program),
                field_type: fortis_check::Layout::program_field_type,
                nodes: self.nodes,
            };
            let (mut graph, nested, meta) = lower_body_for_analysis(
                "scenario",
                &name,
                &body,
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
                meta,
                checked,
                &empty_bound,
                Vec::new(),
                None,
                Vec::new(),
                None,
                false,
                None,
                false,
                nested,
            )?;
            self.unit.tests.push((d.name.clone(), d.kind, Vec::new(), Some(idx)));
            return Ok(());
        }
        let mut steps = Vec::new();
        let ctx = TypedContext {
            params: &[],
            result: None,
            meta: checked.lower_meta(),
            bound: &empty_bound,
            program: Some(self.program),
            field_type: fortis_check::Layout::program_field_type,
            nodes: self.nodes,
        };
        for (i, stmt) in d.body.statements.iter().enumerate() {
            let (is_invariant, span, name, graph, nested, meta) = match stmt {
                Stmt::Invariant(cond) => {
                    let block = return_expr_block(cond);
                    let name = format!("$inv:{}:{i}", d.name);
                    let (g, n, m) = lower_body_for_analysis(
                        "invariant",
                        &name,
                        &block,
                        None,
                        &ctx,
                    )?;
                    (true, cond.span, name, g, n, m)
                }
                _ => {
                    let name = format!("$step:{}:{i}", d.name);
                    let (g, n, m) = lower_stmt_for_analysis(
                        "step",
                        &name,
                        stmt,
                        &ctx,
                    )?;
                    (false, stmt_span(stmt), name, g, n, m)
                }
            };
            let idx = self.finish_body(
                name,
                graph,
                meta,
                checked,
                &empty_bound,
                Vec::new(),
                None,
                Vec::new(),
                None,
                false,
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
                    )?;
                    out.push(Stmt::Expr(Expr::new(
                        ExprKind::Call {
                            callee: format!("$inv_reg:{idx}"),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                        cond_span,
                    )));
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
                    out.push(Stmt::Expr(Expr::new(
                        ExprKind::Call {
                            callee: "$inv_check".to_string(),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                        sp,
                    )));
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
                    out.push(Stmt::Expr(Expr::new(
                        ExprKind::Call {
                            callee: "$inv_check".to_string(),
                            generic_args: Vec::new(),
                            args: Vec::new(),
                        },
                        sp,
                    )));
                }
                _ => out.push(stmt),
            }
        }
        block.statements = out;
        Ok(())
    }

    fn drain_specializations(&mut self) -> Result<(), Untranslated> {
        let generic_sigs = fortis_check::generic_signatures(self.program);
        for (_, (name, got)) in self.base_checked.instances.iter() {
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
        for (_, ty) in self.base_checked.types.iter() {
            let mut cur = ty;
            while let Ty::Optional(inner, _) = cur {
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
            let checked = self.base_checked;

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
                self.lower_and_push(
                    "function",
                    copy,
                    &f.body,
                    checked,
                    &bound,
                    None,
                    param_bindings(&checked.resolution, &f.params),
                    t_params,
                    f.result.clone(),
                    res_ty.as_ref(),
                    Vec::new(),
                    None,
                    false,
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
                    let mut t_params = typed_params(&checked.resolution, &m.params, p_tys_no_recv);
                    let recv = receiver_of_method(&checked.resolution, m);
                    if let (Some(rid), Some(rty)) = (recv, p_tys.first()) {
                        t_params.push((rid, "state".to_string(), rty.clone()));
                    }
                    self.lower_and_push(
                        "method",
                        copy,
                        &m.body,
                        checked,
                        &bound,
                        None,
                        param_bindings(&checked.resolution, &m.params),
                        t_params,
                        m.result.clone(),
                        res_ty.as_ref(),
                        Vec::new(),
                        recv,
                        m.atomic,
                    )?;
                }
                continue;
            }

            if let Some(d) = self.program.types.iter().find(|d| d.name == name) {
                // Guard against non-generic structs accidentally queued or empty bounds.
                if d.fields.iter().any(|f| f.default.is_some()) {
                    let args = d.generics.iter().filter_map(|(name, _)| bound.get(name).cloned()).collect();
                    let fields = self.layout.field_types(&Ty::Data(name.clone(), args)).unwrap_or_default();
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
                        let res_ty = fields.iter().find(|(field, _)| *field == f.name)
                            .map(|(_, ty)| ty);
                        let idx = self.lower_and_push(
                            "default",
                            f_name,
                            &block,
                            checked,
                            &bound,
                            None,
                            Vec::new(),
                            Vec::new(),
                            Some(f.ty.clone()),
                            res_ty,
                            Vec::new(),
                            None,
                            false,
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
                        checked,
                        &bound,
                        None,
                        param_bindings(&checked.resolution, &make.params),
                        t_params,
                        make.result.clone(),
                        res_ty.as_ref(),
                        Vec::new(),
                        None,
                        false,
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

#[cfg(test)]
pub(crate) fn build_unit(
    program: &Program,
    checked: &CheckArtifact,
) -> Result<MirUnit, Untranslated> {
    build_unit_with_verify(program, checked, true, None, false)
}

pub(crate) fn build_unit_with_verify(
    program: &Program,
    checked: &CheckArtifact,
    strict_verify: bool,
    constants: Option<&crate::ConstValues>,
    calls: bool,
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
        calls: Vec::new(),
    };
    let nodes = fortis_check::NodesBySpan::new(program);
    let mut builder = Builder {
        program,
        constants,
        base_checked: checked,
        nodes: &nodes,
        layout,
        unit,
        queue: Vec::new(),
        seen_copies: HashSet::new(),
        #[cfg(debug_assertions)]
        strict_verify,
    };
    let empty_bound = HashMap::new();

    for c in &program.consts {
        let block = return_expr_block(&c.value);
        let res_ty = checked
            .injections
            .get(c.value.id)
            .or_else(|| checked.types.get(c.value.id))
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
        )?;
        builder.unit.consts.push((c.name.clone(), idx, c.ty.clone()));
    }

    for f in &program.functions {
        if strict_verify && has_type_generics(f) {
            continue;
        }
        let (p_tys, res_ty) = sigs
            .get(&f.name)
            .cloned()
            .unwrap_or_else(|| (Vec::new(), None));
        let t_params = typed_params(&checked.resolution, &f.params, &p_tys);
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
            let mut t_params = typed_params(&checked.resolution, &m.params, p_tys_no_recv);
            let recv = receiver_of_method(&checked.resolution, m);
            if let (Some(rid), Some(rty)) = (recv, p_tys.first()) {
                t_params.push((rid, "state".to_string(), rty.clone()));
            }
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
            )?;
        }
    }

    builder.lower_defaults()?;

    for d in &program.tests {
        builder.lower_test(d)?;
    }

    builder.drain_specializations()?;
    if calls {
        builder.lower_calls()?;
    }

    Ok(builder.unit)
}
