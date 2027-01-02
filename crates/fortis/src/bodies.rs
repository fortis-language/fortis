//! Typed MIR for the graph view, postconditions, and free placement.
use std::collections::HashMap;

use fortis_check::{CheckArtifact, Layout, Ty};
use fortis_diagnostics::{Diagnostic, Sink, Span, codes};
use fortis_graph::ensures::{self, Contract, Unproved};
use fortis_graph::facts::CheckDisposition;
use fortis_graph::{Graph, Instr, MirMeta, Op, TypedContext, facts};
use fortis_trap::Reason;
use fortis_tree::Program;

type TypedSignatures = HashMap<String, (Vec<Ty>, Option<Ty>)>;

fn typed_signatures(program: &Program) -> TypedSignatures {
    let mut signatures: TypedSignatures = fortis_check::signatures(program)
        .into_iter().map(|(n, p, r)| (n, (p, r))).collect();
    signatures.extend(fortis_check::generic_signatures(program)
        .into_iter().map(|(n, _, p, r)| (n, (p, r))));
    signatures
}

/// Typed MIR with the same parameter types and specialization as execution.
fn typed_routine(
    r: &crate::Routine<'_>,
    name: &str,
    program: &Program,
    layout: &Layout,
    checked: &CheckArtifact,
    nodes: &fortis_check::NodesBySpan,
    signatures: &TypedSignatures,
    nested_result: Option<&Ty>,
    bound: &HashMap<String, Ty>,
) -> Option<(Graph, MirMeta)> {
    let (tys, result) = if let Some(params) = r.param_tys {
        (params.to_vec(), r.result.cloned().or_else(|| nested_result.cloned()))
    } else {
        signatures.get(&r.name).cloned()
            .or_else(|| type_copy_types(layout, &r.name))
            .unwrap_or_default()
    };
    let skip = usize::from(r.kind == "method");
    let mut params: Vec<_> = r.params.iter().zip(tys.iter().skip(skip)).filter_map(|(p, ty)| {
        let id = checked.resolution.declared_at(p.name_span, &p.name)?;
        Some((id, p.name.clone(), ty.clone()))
    }).collect();
    if let Some(id) = receiver_of(program, r, &checked.resolution)
        && let Some(ty) = tys.first()
    {
        params.push((fortis_tree::BindingId(id), "state".into(), ty.clone()));
    }
    let ctx = TypedContext {
        params: &params,
        result: result.as_ref(),
        meta: checked.lower_meta(),
        bound,
        program: Some(program),
        field_type: Layout::program_field_type,
        nodes,
    };
    let (graph, _, meta) =
        fortis_graph::lower_body_for_analysis(r.kind, name, r.body, r.binding, &ctx).ok()?;
    Some((graph, meta))
}

/// Returns annotated MIR dumps in declaration order.
pub fn checked_graphs(
    program: &Program,
    checked: &CheckArtifact,
    constants: &fortis_interp::ConstValues,
) -> Vec<String> {
    let nodes = fortis_check::NodesBySpan::new(program);
    let layout = Layout::new(program);
    let signatures = typed_signatures(program);
    crate::routines(program, checked).iter().filter_map(|r| {
        let (graph, meta) = typed_routine(
            r, &r.name, program, &layout, checked, &nodes, &signatures, None, &HashMap::new(),
        )?;
        let result = facts::analyze_with(
            &graph, &meta, &|name| constants.fact(name), &checked.contracts,
        );
        Some(fortis_graph::print_graph_with_facts(&graph, &result))
    }).collect()
}

/// Proves the postconditions of every function on every exit.
///
/// A contract joins `checked.contracts` only after its own proof, and later
/// proofs may use it. Functions that need each other's clauses stay unproved.
pub(crate) fn prove_postconditions(
    program: &Program,
    checked: &mut CheckArtifact,
    constants: &fortis_interp::ConstValues,
    sink: &mut Sink,
) {
    // Every body starts with only its `writes` fact known, so a caller never
    // learns clauses before they are proved.
    for (name, contract) in &checked.ensures.0 {
        if name.contains('@') {
            continue;
        }
        let entry = if contract.ensures.is_empty() {
            contract.clone()
        } else {
            Contract {
                requires: Vec::new(),
                ensures: Vec::new(),
                writes: contract.writes,
            }
        };
        checked.contracts.0.insert(name.clone(), entry);
    }
    let has_ensures = checked
        .ensures
        .0
        .iter()
        .any(|(name, c)| !name.contains('@') && !c.ensures.is_empty());
    let routines = crate::routines(program, checked);
    // A nested function is checked under its declaration name and called
    // under the name lifting gave it.
    let mut nested = Vec::new();
    for r in &routines {
        let Some(binding) = r.binding else {
            continue;
        };
        let Some(info) = checked
            .resolution
            .bindings
            .iter()
            .find(|b| b.id == binding)
        else {
            continue;
        };
        let key = format!(
            "{}@{}${}",
            info.name, info.span.file, info.span.start
        );
        if let Some(contract) = checked.ensures.0.get(&key) {
            nested.push((r.name.clone(), contract.writes));
        }
    }
    let mut open = Vec::new();
    if has_ensures {
        let nodes = fortis_check::NodesBySpan::new(program);
        let layout = Layout::new(program);
        let signatures = typed_signatures(program);
        open = program
            .functions
            .iter()
            .zip(&routines)
            .filter_map(|(f, r)| {
                let contract = checked.ensures.0.get(&f.name)?;
                if contract.ensures.is_empty() {
                    return None;
                }
                let body = typed_routine(
                    r, &r.name, program, &layout, checked, &nodes, &signatures, None, &HashMap::new(),
                );
                Some((f, body, Vec::new()))
            })
            .collect();
    }
    for (name, writes) in nested {
        let entry = checked
            .contracts
            .0
            .entry(name)
            .or_insert_with(Contract::default);
        entry.writes |= writes;
    }
    if !has_ensures {
        return;
    }
    loop {
        let before = open.len();
        open.retain_mut(|(f, body, unproved)| {
            let contract = &checked.ensures.0[&f.name];
            *unproved = match body {
                Some((graph, meta)) => ensures::unproved(
                    graph, meta, &|name| constants.fact(name), &checked.contracts, contract,
                ),
                None => (0..contract.ensures.len())
                    .map(|clause| Unproved { clause, exit: None })
                    .collect(),
            };
            if unproved.is_empty() {
                checked.contracts.0.insert(f.name.clone(), contract.clone());
            }
            !unproved.is_empty()
        });
        if open.len() == before || open.is_empty() {
            break;
        }
    }
    for (f, _, unproved) in &open {
        for (at, (_, span)) in checked.ensures.0[&f.name].ensures.iter().enumerate() {
            let exits: Vec<_> = unproved.iter().filter(|u| u.clause == at).collect();
            if exits.is_empty() {
                continue;
            }
            let mut said = Diagnostic::error(
                codes::E6021,
                format!("this postcondition of `{}` is not proved", f.name),
                *span,
            );
            for u in exits {
                let end = f.body.span.end;
                let brace = Span::new(f.body.span.file, end.saturating_sub(1), end);
                said = said.with_place(
                    u.exit.unwrap_or(brace),
                    "it may be false when the body ends here",
                );
            }
            sink.push(said.with_note(
                "it is proved from the conditions on the way to the exit; nothing \
                 is checked at run time",
            ));
        }
    }
}

/// Spans of direct `requires` checks in `atomic` bodies that stayed
/// `Runtime(ContractUnmet)`. Calls inside helpers and lifted nested bodies
/// live in other graphs and are not included.
pub(crate) fn unproved_entries(
    program: &Program,
    checked: &CheckArtifact,
    constants: &fortis_interp::ConstValues,
) -> Vec<Span> {
    let nodes = fortis_check::NodesBySpan::new(program);
    let layout = Layout::new(program);
    let signatures = typed_signatures(program);
    let mut out = Vec::new();
    for d in &program.types {
        for m in &d.methods {
            if !m.atomic {
                continue;
            }
            let r = crate::Routine {
                kind: "method",
                name: format!("{}.{}", d.name, m.name),
                params: &m.params,
                param_tys: None,
                result: None,
                binding: None,
                body: &m.body,
            };
            let Some((graph, meta)) = typed_routine(
                &r,
                &r.name,
                program,
                &layout,
                checked,
                &nodes,
                &signatures,
                None,
                &HashMap::new(),
            ) else {
                continue;
            };
            let facts = facts::analyze_with(
                &graph,
                &meta,
                &|name| constants.fact(name),
                &checked.contracts,
            );
            for (&(block, index), check) in &facts.instrs {
                if *check != CheckDisposition::Runtime(Reason::ContractUnmet) {
                    continue;
                }
                if graph
                    .condition_calls
                    .get(&(block.0, index))
                    .is_some_and(|c| c.len() > 1)
                {
                    continue;
                }
                let Some(Instr::Set {
                    op: Op::Require(_),
                    span,
                    ..
                }) = graph
                    .blocks
                    .get(block.0 as usize)
                    .and_then(|b| b.instrs.get(index))
                else {
                    continue;
                };
                if !out.contains(span) {
                    out.push(*span);
                }
            }
        }
    }
    out
}

/// Signature types of a generic type's constructor or method, with `T` substituted.
fn type_copy_types(
    layout: &Layout,
    name: &str,
) -> Option<(Vec<Ty>, Option<Ty>)> {
    match name.split_once('.') {
        None => layout
            .constructor_types(name)
            .map(|(p, res)| (p, Some(res))),
        Some((owner, method)) => layout.method_types(owner, method),
    }
}

/// Receiver binding of a method; constructors have no receiver.
fn receiver_of(
    program: &Program,
    r: &crate::Routine<'_>,
    resolution: &fortis_tree::Resolution,
) -> Option<u32> {
    match r.kind {
        "method" => {
            let (t_name, m_name) = r
                .name
                .split_once('.')
                .unwrap_or((&r.name, ""));
            program
                .types
                .iter()
                .find(|t| t.name == t_name)
                .and_then(|t| {
                    t.methods.iter().find(|m| m.name == m_name)
                })
                .and_then(|m| {
                    resolution.declared_at(m.name_span, "state")
                })
                .map(|b| b.0)
        }
        _ => None,
    }
}

/// On the empty branch edge of an ordinary `.then`, the parameter holds only
/// the absence reason. Both `fortis free` and codegen skip freeing it.
pub fn placed_frees(
    r: &crate::Routine<'_>,
    graph: &fortis_graph::Graph,
    resolution: &fortis_tree::Resolution,
    freeing: Vec<fortis_graph::Freed>,
) -> Vec<fortis_graph::Freed> {
    let mut freeing = freeing;
    let mut then_params = std::collections::BTreeSet::new();
    find_then_params(r.body, resolution, &mut then_params);
    let empty_edges = empty_inside_edges(graph, &then_params);
    freeing.retain(|f| {
        if let fortis_graph::Where::OnEdge(from, to) = f.at {
            if empty_edges.contains(&(f.binding.0, from, to)) {
                return false;
            }
        }
        true
    });
    freeing
}

/// Empty-branch edges of `.then` where the parameter holds only the absence reason.
fn empty_inside_edges(
    graph: &fortis_graph::Graph,
    then_params: &std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<(
    u32,
    fortis_graph::BlockId,
    fortis_graph::BlockId,
)> {
    let mut out = std::collections::BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let fortis_graph::End::Branch { cond, other, .. } = block.end
        else {
            continue;
        };
        let Some(asked) = block.instrs.iter().find_map(|i| match i {
            fortis_graph::Instr::Set {
                dest,
                op: fortis_graph::Op::Present(held),
                ..
            } if *dest == cond => Some(*held),
            _ => None,
        }) else {
            continue;
        };
        for instr in &block.instrs {
            let fortis_graph::Instr::Store { binding, value, .. } = instr
            else {
                continue;
            };
            if !then_params.contains(&binding.0) {
                continue;
            }
            let is_inside = block.instrs.iter().any(|j| {
                matches!(
                    j,
                    fortis_graph::Instr::Set {
                        dest,
                        op:
                            fortis_graph::Op::Inside(of)
                            | fortis_graph::Op::FaultPart {
                                value: of,
                                ..
                            },
                        ..
                    } if dest == value && *of == asked
                )
            });
            if is_inside {
                out.insert((
                    binding.0,
                    fortis_graph::BlockId(no as u32),
                    other,
                ));
            }
        }
    }
    out
}

fn find_then_params(
    block: &fortis_tree::Block,
    resolution: &fortis_tree::Resolution,
    out: &mut std::collections::BTreeSet<u32>,
) {
    for s in &block.statements {
        match s {
            fortis_tree::Stmt::Expr(e)
            | fortis_tree::Stmt::Discard(e) => {
                find_then_params_expr(e, resolution, out);
            }
            fortis_tree::Stmt::Let(l) => {
                find_then_params_expr(&l.value, resolution, out);
            }
            fortis_tree::Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    find_then_params_expr(ptr, resolution, out);
                }
                find_then_params_expr(&a.value, resolution, out);
            }
            fortis_tree::Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    find_then_params_expr(e, resolution, out);
                }
            }
            fortis_tree::Stmt::If(i) => {
                find_then_params_expr(&i.cond, resolution, out);
                find_then_params(&i.then_block, resolution, out);
                if let Some(e) = &i.else_block {
                    find_then_params(e, resolution, out);
                }
            }
            fortis_tree::Stmt::While(w) => {
                find_then_params_expr(&w.cond, resolution, out);
                find_then_params(&w.body, resolution, out);
            }
            fortis_tree::Stmt::For(f) => {
                find_then_params_expr(&f.source, resolution, out);
                find_then_params(&f.body, resolution, out);
            }
            _ => {}
        }
    }
}

fn find_then_params_expr(
    expr: &fortis_tree::Expr,
    resolution: &fortis_tree::Resolution,
    out: &mut std::collections::BTreeSet<u32>,
) {
    match &expr.kind {
        fortis_tree::ExprKind::ChainCall { op, base, block, .. } => {
            if *op == fortis_tree::ChainOp::Then {
                for (name, at) in &block.params {
                    if let Some(id) =
                        resolution.declared_at(*at, name)
                    {
                        out.insert(id.0);
                    }
                }
            }
            find_then_params_expr(base, resolution, out);
            find_then_params(&block.body, resolution, out);
        }
        fortis_tree::ExprKind::Binary { left, right, .. } => {
            find_then_params_expr(left, resolution, out);
            find_then_params_expr(right, resolution, out);
        }
        fortis_tree::ExprKind::Unary { value, .. } => {
            find_then_params_expr(value, resolution, out);
        }
        fortis_tree::ExprKind::Try { base, fault, .. } => {
            find_then_params_expr(base, resolution, out);
            if let Some(fault) = fault {
                find_then_params_expr(fault, resolution, out);
            }
        }
        fortis_tree::ExprKind::Call { args, .. } => {
            for a in args {
                find_then_params_expr(a, resolution, out);
            }
        }
        fortis_tree::ExprKind::CallValue { callee: base, args }
        | fortis_tree::ExprKind::MethodCall { base, args, .. } => {
            find_then_params_expr(base, resolution, out);
            for a in args {
                find_then_params_expr(a, resolution, out);
            }
        }
        _ => {}
    }
}
