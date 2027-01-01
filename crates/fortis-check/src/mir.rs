//! Typed MIR collection shared by semantic analyses (`write_analysis`, `moves`).

use std::collections::{BTreeMap, HashMap, VecDeque};

use fortis_graph::{
    Graph, Lifted, LowerMeta, MirMeta, NodesBySpan, TypedContext,
    lower_body_for_analysis, verify_graph_analysis,
};
use fortis_tree::{
    BindingId, Block, ChainOp, ExprKind, NodeId, NodeTable, Program, Resolution, SearchHead, SearchOp, Stmt,
};

use crate::{
    Layout, Notes, Signature, Ty, TypeInfo, Types, generics_around,
    nested_key, requires_control_flow, resolve_in,
};

/// Verified typed MIR and analysis metadata for a single lowered body.
pub(crate) struct MirBody {
    pub(crate) graph: Graph,
    pub(crate) meta: MirMeta,
}

/// Lowered typed MIR cache for every body analyzed by `fortis-check`.
pub(crate) struct ProgramMir {
    pub(crate) bodies: BTreeMap<String, MirBody>,
    /// Maps compiler-lifted nested function names (e.g. `outer$0`) to
    /// checker vertex keys (e.g. `inner@0$12`).
    pub(crate) lifted_keys: HashMap<String, String>,
    /// Field default expressions keyed by `(type_name, field_name)`, with the
    /// file of the module that declares the type.
    pub(crate) defaults: HashMap<(String, String), (u32, MirBody)>,
    /// `requires ...` precondition MIR keyed by condition `Expr.id`.
    pub(crate) requires: NodeTable<MirBody>,
    /// `.when { |...| body }` condition MIR keyed by `block.body.id`.
    pub(crate) whens: NodeTable<MirBody>,
}

impl ProgramMir {
    /// Lowers all functions, constructors, methods, nested functions, field defaults,
    /// `requires` preconditions, and `.when` blocks into verified typed MIR.
    ///
    /// When `has_errors` is `false`, any lowering or verification failure panics so
    /// no valid body can silently drop out of semantic analysis.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn build(
        program: &Program,
        resolution: &Resolution,
        typed: &Types,
        notes: &Notes,
        functions: &HashMap<&str, Signature>,
        enums: &HashMap<String, Vec<String>>,
        types: &HashMap<String, TypeInfo>,
        has_errors: bool,
    ) -> Self {
        let nodes = NodesBySpan::new(program);
        let meta = LowerMeta {
            resolution,
            types: typed,
            injections: &notes.injections,
            sites: &notes.sites,
            instances: &notes.instances,
            undo_old: &notes.undo_old,
            resets: &notes.resets,
            peels: &notes.peels,
            shown: &notes.shown,
            lazy_stops: &notes.lazy_stops,
            predicates: &notes.predicates,
            variant_fields: &notes.variant_fields,
            fault_atoms: &notes.fault_atoms,
            passed_faults: &notes.passed_faults,
            places: &notes.places,
            place_bases: &notes.place_bases,
            never_success: &notes.never_success,
        };
        let empty_bound = HashMap::new();
        let mut out = Self {
            bodies: BTreeMap::new(),
            lifted_keys: HashMap::new(),
            defaults: HashMap::new(),
            requires: NodeTable::new(),
            whens: NodeTable::new(),
        };
        let mut queue: VecDeque<Lifted> = VecDeque::new();

        let lower_one = |kind: &'static str,
                         key: &str,
                         lower_name: &str,
                         body: &Block,
                         binding: Option<BindingId>,
                         params: &[(BindingId, String, Ty)],
                         result: Option<&Ty>|
         -> Option<(MirBody, Vec<Lifted>)> {
            let ctx = TypedContext {
                params,
                result,
                meta,
                bound: &empty_bound,
                program: Some(program),
                field_type: Layout::program_field_type,
                nodes: &nodes,
            };
            let (graph, lifted, mir_meta) =
                match lower_body_for_analysis(kind, lower_name, body, binding, &ctx) {
                    Ok(ok) => ok,
                    Err(err) => {
                        if !has_errors {
                            panic!(
                                "failed to lower `{key}` to typed MIR at {:?}",
                                err.0
                            );
                        }
                        return None;
                    }
                };
            if let Err(err) = verify_graph_analysis(&graph, Some(&notes.sites)) {
                if !has_errors {
                    panic!("typed MIR verification failed for `{key}`: {err}");
                }
                return None;
            }
            Some((MirBody { graph, meta: mir_meta }, lifted))
        };

        for f in &program.functions {
            let sig = functions.get(f.name.as_str());
            let param_tys = sig.map(|s| s.params.as_slice()).unwrap_or(&[]);
            let result = sig.and_then(|s| s.result.as_ref());
            let params = typed_params(resolution, &f.params, param_tys);
            if !out.bodies.contains_key(&f.name)
                && let Some((mir, lifted)) =
                    lower_one("function", &f.name, &f.name, &f.body, None, &params, result)
            {
                out.bodies.insert(f.name.clone(), mir);
                record_lifted(&mut out.lifted_keys, &mut queue, lifted);
            }
            for cond in &f.requires {
                if requires_control_flow(cond, "`requires`").is_some() || cond.id.is_dummy() {
                    continue;
                }
                let block = Block {
                    id: NodeId::DUMMY,
                    span: cond.span,
                    statements: vec![Stmt::Expr(cond.clone())],
                    tail: true,
                };
                let key = format!("{}#requires", f.name);
                if let Some((mir, lifted)) =
                    lower_one("requires", &key, &key, &block, None, &params, None)
                {
                    out.requires.insert(cond.id, mir);
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
        }

        for d in &program.types {
            let info = types.get(&d.name);
            if let Some(m) = &d.make {
                let key = format!("{}.make", d.name);
                let param_tys = info.and_then(|i| i.make.as_deref()).unwrap_or(&[]);
                let params = typed_params(resolution, &m.params, param_tys);
                let result = info.map(|i| i.make_type(&d.name));
                if let Some((mir, lifted)) =
                    lower_one("constructor", &key, &key, &m.body, None, &params, result.as_ref())
                {
                    out.bodies.insert(key, mir);
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
            for m in &d.methods {
                let key = format!("{}.{}", d.name, m.name);
                let sig = info.and_then(|i| i.methods.get(&m.name));
                let param_tys = sig.map(|s| s.params.as_slice()).unwrap_or(&[]);
                let result = sig.and_then(|s| s.result.as_ref());
                let kind = if d.kind == fortis_tree::TypeKind::Cell { "cell handler" } else { "method" };
                let params = typed_params(resolution, &m.params, param_tys);
                if let Some((mir, lifted)) =
                    lower_one(kind, &key, &key, &m.body, None, &params, result)
                {
                    out.bodies.insert(key, mir);
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
            for field in &d.fields {
                let Some(def) = &field.default else { continue };
                let block = Block {
                    id: NodeId::DUMMY,
                    span: def.span,
                    statements: vec![Stmt::Expr(def.clone())],
                    tail: true,
                };
                let key = format!("__default.{}.{}", d.name, field.name);
                if let Some((mir, lifted)) =
                    lower_one("default", &key, &key, &block, None, &[], None)
                {
                    out.defaults.insert((d.name.clone(), field.name.clone()), (def.span.file, mir));
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
        }

        for t in &program.tests {
            let key = format!("#{}:{}@{}:{}", t.kind.word(), t.name, t.name_span.file, t.name_span.start);
            if let Some((mir, lifted)) = lower_one(t.kind.word(), &key, &key, &t.body, None, &[], None) {
                out.bodies.insert(key, mir);
                record_lifted(&mut out.lifted_keys, &mut queue, lifted);
            }
        }

        fortis_tree::walk::expressions(program, &mut |e| {
            if let ExprKind::ChainCall { op: ChainOp::When, block, .. } = &e.kind
                && !block.body.id.is_dummy()
                && !out.whens.contains(block.body.id)
            {
                let key = format!("#when@{}:{}", e.span.file, e.span.start);
                if let Some((mir, lifted)) =
                    lower_one("when", &key, &key, &block.body, None, &[], None)
                {
                    out.whens.insert(block.body.id, mir);
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
            if let ExprKind::SearchCall {
                op: SearchOp::Sort | SearchOp::SortDescending,
                head,
                ..
            } = &e.kind
                && let SearchHead::Bind { cond, .. } = &**head
                && !cond.id.is_dummy()
                && !out.whens.contains(cond.id)
            {
                let block = Block {
                    id: NodeId::DUMMY,
                    span: cond.span,
                    statements: vec![Stmt::Expr((**cond).clone())],
                    tail: true,
                };
                let key = format!("#sort@{}:{}", e.span.file, e.span.start);
                if let Some((mir, lifted)) =
                    lower_one("sort key", &key, &key, &block, None, &[], None)
                {
                    out.whens.insert(cond.id, mir);
                    record_lifted(&mut out.lifted_keys, &mut queue, lifted);
                }
            }
        });

        while let Some(item) = queue.pop_front() {
            let f = &item.function;
            let key = nested_key(f);
            let generics = generics_around(program, f.name_span);
            let fallback_tys: Vec<Ty> = f
                .params
                .iter()
                .map(|p| {
                    resolve_in(&p.ty, enums, types, &generics, &[])
                        .unwrap_or_else(|| Ty::Var("?".into()))
                })
                .collect();
            let (param_tys, result) = match notes.nested.get(f.id) {
                Some((ps, res)) => (ps.as_slice(), res.as_ref()),
                None => (fallback_tys.as_slice(), None),
            };
            let params = typed_params(resolution, &f.params, param_tys);
            let binding = resolution.declared_at(f.name_span, &f.name);
            if !out.bodies.contains_key(&key)
                && let Some((mir, lifted)) = lower_one(
                    "function",
                    &key,
                    &item.name,
                    &f.body,
                    binding,
                    &params,
                    result,
                )
            {
                out.bodies.insert(key, mir);
                record_lifted(&mut out.lifted_keys, &mut queue, lifted);
            }
        }

        out
    }
}

fn record_lifted(
    lifted_keys: &mut HashMap<String, String>,
    queue: &mut VecDeque<Lifted>,
    lifted: Vec<Lifted>,
) {
    for item in lifted {
        lifted_keys.insert(item.name.clone(), nested_key(&item.function));
        queue.push_back(item);
    }
}

fn typed_params(
    resolution: &Resolution,
    params: &[fortis_tree::Param],
    tys: &[Ty],
) -> Vec<(BindingId, String, Ty)> {
    params
        .iter()
        .enumerate()
        .filter_map(|(i, p)| {
            let id = resolution.declared_at(p.name_span, &p.name)?;
            let ty = tys.get(i).cloned().unwrap_or_else(|| Ty::Var("?".into()));
            Some((id, p.name.clone(), ty))
        })
        .collect()
}
