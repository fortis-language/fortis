//! Assembly for function bodies: shape from the graph, value kinds from the checker.
//!
//! The graph does not know types, and the code generator does not know our
//! checker; the caller that invokes all three combines them here.
use std::collections::{HashMap, HashSet};

use fortis_check::{CheckArtifact, Layout, Ty, copy_name};
use fortis_codegen::{
    Body, CellMessage, ConstLit, EnvField, FileText, Held, Kind, Refusal,
    Signature, Ungenerated,
};
use fortis_diagnostics::{Diagnostic, Sink, SourceFile, Span, codes};
use fortis_graph::ensures::{self, Unproved};
use fortis_graph::facts::{self, FactResult};
use fortis_graph::{Graph, MirMeta, TypedContext};
use fortis_tree::{Capture, Program};

fn cell_method<'a>(
    program: &'a Program,
    cell: &str,
    method: &str,
) -> Option<&'a fortis_tree::Method> {
    program.types.iter()
        .find(|decl| decl.name == cell && decl.kind == fortis_tree::TypeKind::Cell)?
        .methods.iter().find(|m| m.name == method)
}

/// Everything assembled for one function: its graph and the kinds of its slots.
pub struct Ready {
    pub signature: Signature,
    pub graph: fortis_graph::Graph,
    pub facts: FactResult,
    pub places: HashMap<u32, Kind>,
    pub names: HashMap<u32, Kind>,
    pub params: Vec<u32>,
    /// Where to free values, computed by the freeing pass and emitted by codegen.
    pub freeing: Vec<fortis_graph::Freed>,
    /// Slots whose value is wrapped into `~T` as a single layer.
    pub injected: HashMap<u32, Kind>,
    /// Step records: keyed by `(binding, slot)`, holding the step layer and kind.
    pub stepped: HashMap<(u32, u32), (fortis_graph::Layer, Kind)>,
    pub held: HashMap<u32, Held>,
    pub held_places: HashMap<u32, Held>,
    /// Ownership behind a reference in a slot: the reference itself owns
    /// nothing, but writing to a map or truncating a list through it frees
    /// what the elements hold.
    pub behind: HashMap<u32, Held>,
    /// Kind of the pointee for a raw pointer in a slot.
    pub pointee_kinds: HashMap<u32, Kind>,
    pub function_places: HashMap<u32, Signature>,
    pub handle_shapes: HashMap<u32, u32>,
    /// State layout behind a cell slot: a `Cell<C>` handle carries only an
    /// address, while its state is closed using layout `C`.
    pub cell_states: HashMap<u32, u32>,
    pub cell_messages: HashMap<u32, CellMessage>,
    pub atomic_state: Option<(u32, bool)>,
    pub const_places: HashMap<u32, ConstLit>,
    pub defaults: HashMap<u32, Vec<(u32, ConstLit)>>,
    pub routine_kind: &'static str,
    pub receiver_id: Option<u32>,
    pub map_types: HashMap<u32, (Kind, Kind)>,
    /// Element kind of a list or view, keyed by slot or binding id.
    pub list_types: HashMap<u32, Kind>,
    /// Element cost charged by an arena against its capacity per view element,
    /// keyed by the view's slot.
    pub arena_costs: HashMap<u32, u64>,
    /// Slots whose name read transfers ownership onward.
    pub given: HashSet<u32>,
    /// How the value in a slot is formatted for display.
    pub forms: HashMap<u32, fortis_codegen::Form>,
    /// Captured environment fields of a lifted closure; empty for non-capturing bodies.
    pub env: Vec<EnvField>,
}

/// Module IR text containing bodies for functions that lower and generate.
///
/// A function without a graph receives no body and stays a declaration.
/// This is explicit: `declare` remains visible in the printed module so it
/// is clear what is missing.
pub fn module_with_bodies(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    files: &[SourceFile],
) -> Result<String, Ungenerated> {
    let (signatures, ready, skipped, shapes) =
        assembled(program, checked);
    let bodies = borrowed(&ready, &shapes);
    let texts = file_texts(files);
    let sites = planned(checked);
    fortis_codegen::module(
        unit,
        &signatures,
        &bodies,
        &texts,
        &sites,
        &shapes,
    )
    .map_err(|why| explained(why, &skipped))
}

/// Why a function has no generated body and where it appears.
///
/// The code generator knows only that no body was provided. Assembly records
/// the reason so refusals report it instead of stating only that the body is
/// missing.
#[derive(Debug, Clone)]
pub struct Skipped {
    pub why: String,
    pub at: Option<(u32, u32, u32)>,
    pub kind: Refusal,
}

/// Report a missing body using the reason recorded during assembly.
pub(crate) fn explained(
    why: Ungenerated,
    skipped: &HashMap<String, Skipped>,
) -> Ungenerated {
    if why.kind != Refusal::NoBody {
        return why;
    }
    match skipped.get(&why.name) {
        Some(said) => Ungenerated {
            name: why.name,
            why: said.why.clone(),
            kind: said.kind,
            at: said.at,
        },
        None => why,
    }
}

/// Convert checker site entries into the representation needed by codegen,
/// which has no dependency on the checker.
pub(crate) fn planned(
    checked: &CheckArtifact,
) -> Vec<fortis_codegen::Planned> {
    checked
        .sites
        .entries()
        .iter()
        .map(|site| fortis_codegen::Planned {
            at: site.at,
            reason: site.reason,
            said: site.said.clone(),
        })
        .collect()
}

/// Source texts for the location table.
///
/// Codegen needs only each file's name and text to format trap locations.
/// Keeping this separate avoids dragging line indices and diagnostics into
/// the generator.
pub(crate) fn file_texts(files: &[SourceFile]) -> Vec<FileText<'_>> {
    files
        .iter()
        .map(|f| FileText {
            id: f.id,
            name: &f.name,
            source: &f.src,
        })
        .collect()
}

/// Signatures and ready bodies assembled without printing.
///
/// Separated from printing because three callers share it: module text,
/// JIT execution, and object emission.
pub(crate) fn assembled(
    program: &Program,
    checked: &CheckArtifact,
) -> (
    Vec<Signature>,
    Vec<Ready>,
    HashMap<String, Skipped>,
    Vec<fortis_codegen::Shape>,
) {
    let resolution = &checked.resolution;
    let layout = Layout::new(program);
    let nodes = fortis_check::NodesBySpan::new(program);
    let owns = fortis_check::ownership(program);
    let mut ctx =
        crate::codegen::ShapesContext::new(&layout, program);
    let plain = program.types.iter().filter(|d| d.generics.is_empty());
    for decl in plain {
        let ty = Ty::Data(decl.name.clone(), Vec::new());
        ctx.kind_of(&ty);
    }
    for decl in &program.enums {
        let ty = Ty::Enum(decl.name.clone());
        ctx.kind_of(&ty);
    }
    let typed = fortis_check::signatures(program);
    let mut typed_signatures: TypedSignatures = typed.iter()
        .map(|(name, params, result)| (name.clone(), (params.clone(), result.clone()))).collect();
    let mut signatures: Vec<Signature> =
        typed.into_iter()
            .map(|(name, params, result)| Signature {
                name,
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: match &result {
                    Some(ty) => ctx.kind_of(ty),
                    None => Kind::Unit,
                },
            })
            .collect();
    for t in program.types.iter().filter(|t| t.generics.is_empty()) {
        if let Some((params, res)) =
            layout.constructor_types(&t.name)
        {
            signatures.push(Signature {
                name: t.name.clone(),
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: ctx.kind_of(&res),
            });
        }
        for m in &t.methods {
            if let Some((params, res)) =
                layout.method_types(&t.name, &m.name)
            {
                signatures.push(Signature {
                    name: format!("{}.{}", t.name, m.name),
                    params: params
                        .iter()
                        .map(|ty| ctx.kind_of(ty))
                        .collect(),
                    result: match &res {
                        Some(ty) => ctx.kind_of(ty),
                        None => Kind::Unit,
                    },
                });
            }
        }
    }
    let const_eval = fortis_interp::prepare_consts(
        program,
        checked,
        fortis_interp::CONST_BUDGET,
    )
    .ok();
    let mut constants = HashMap::new();
    if let Some(cv) = &const_eval {
        for (name, val, _) in cv.entries() {
            let ty = program
                .consts
                .iter()
                .find(|c| &c.name == name)
                .and_then(|c| {
                    checked
                        .injections
                        .get(c.value.id)
                        .or_else(|| checked.types.get(c.value.id))
                });
            if let Some(lit) = freeze_to_lit(val, ty, &mut ctx) {
                constants.insert(name.clone(), lit);
            }
        }
    }
    let computed = computed_defaults(program, &layout, false);
    for (name, ty, _) in &computed {
        signatures.push(Signature {
            name: name.clone(),
            params: Vec::new(),
            result: ctx.kind_of(ty),
        });
    }
    let shared = computed_defaults(program, &layout, true);
    let mut ready = Vec::new();
    let mut skipped = HashMap::new();
    let mut routines = crate::routines(program);
    for (name, _, body) in computed.iter().chain(&shared) {
        routines.push(crate::Routine {
            kind: "default",
            name: name.clone(),
            params: &[],
            param_tys: None,
            binding: None,
            body,
        });
    }
    let mut queue = Vec::new();
    let none = HashMap::new();
    for r in &routines {
        if r.kind == "test" || r.kind == "scenario" {
            continue;
        }
        let Some(signature) =
            signatures.iter().find(|s| s.name == r.name).cloned()
        else {
            continue;
        };
        let params =
            crate::owning_params_of(program, r.params, resolution);
        let mut each = Each {
            checked,
            nodes: &nodes,
            owns: &owns,
            ctx: &mut ctx,
            program,
            constants: &constants,
            evaluated: const_eval.as_ref(),
            typed_signatures: &typed_signatures,
            queue: &mut queue,
            signatures: &mut signatures,
        };
        match built(r, signature, params, &[], None, &none, &mut each) {
            Ok(mut bodies) => ready.append(&mut bodies),
            Err(why) => {
                skipped.insert(r.name.clone(), why);
            }
        }
    }
    let generic = fortis_check::generic_signatures(program);
    typed_signatures.extend(generic.iter().map(|(name, _, params, result)| {
        (name.clone(), (params.clone(), result.clone()))
    }));
    let mut copies: HashSet<String> = HashSet::new();
    while let Some((name, got)) = queue.pop() {
        let copy = copy_name(&name, &got);
        if copies.contains(&copy) || copies.len() >= COPIES {
            continue;
        }
        copies.insert(copy.clone());
        let bound: HashMap<String, Ty> = got.into_iter().collect();
        let declared = generic
            .iter()
            .find(|g| g.0 == name)
            .map(|(_, _, p, r)| (p.clone(), r.clone()))
            .or_else(|| type_copy_types(&layout, &name))
            .or_else(|| {
                let (_, ty, _) = shared.iter().find(|d| d.0 == name)?;
                Some((Vec::new(), Some(ty.clone())))
            });
        let r = routines.iter().find(|r| {
            r.name == name && r.kind != "test" && r.kind != "scenario"
        });
        let (Some((tys, result)), Some(r)) = (declared, r) else {
            continue;
        };
        let put = |t: &Ty| fortis_check::substituted(t, &bound);
        let tys: Vec<Ty> = tys.iter().map(put).collect();
        let signature = Signature {
            name: copy.clone(),
            params: tys.iter().map(|t| ctx.kind_of(t)).collect(),
            result: match &result {
                Some(t) => ctx.kind_of(&put(t)),
                None => Kind::Unit,
            },
        };
        signatures.push(signature.clone());
        let skip = usize::from(r.kind == "method");
        let params = r
            .params
            .iter()
            .zip(tys.iter().skip(skip))
            .filter(|(_, t)| fortis_check::owns_memory(program, t))
            .filter_map(|(p, _)| {
                checked.resolution.declared_at(p.name_span, &p.name)
            })
            .collect();
        let mut each = Each {
            checked,
            nodes: &nodes,
            owns: &owns,
            ctx: &mut ctx,
            program,
            constants: &constants,
            evaluated: const_eval.as_ref(),
            typed_signatures: &typed_signatures,
            queue: &mut queue,
            signatures: &mut signatures,
        };
        match built(r, signature, params, &[], None, &bound, &mut each) {
            Ok(mut bodies) => ready.append(&mut bodies),
            Err(why) => {
                skipped.insert(copy, why);
            }
        }
    }
    (signatures, ready, skipped, ctx.finish())
}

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
        (params.to_vec(), nested_result.cloned())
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
    crate::routines(program).iter().filter_map(|r| {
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
    if checked.ensures.0.is_empty() {
        return;
    }
    let nodes = fortis_check::NodesBySpan::new(program);
    let layout = Layout::new(program);
    let signatures = typed_signatures(program);
    let routines = crate::routines(program);
    let mut open: Vec<_> = program
        .functions
        .iter()
        .zip(&routines)
        .filter_map(|(f, r)| {
            checked.ensures.0.get(&f.name)?;
            let body = typed_routine(
                r, &r.name, program, &layout, checked, &nodes, &signatures, None, &HashMap::new(),
            );
            Some((f, body, Vec::new()))
        })
        .collect();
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

/// Maximum number of generic function specializations assembled per program.
const COPIES: usize = 256;

/// Context needed per body: shared assembly state plus the specialization's
/// type arguments.
struct Each<'a, 'p> {
    checked: &'a CheckArtifact,
    nodes: &'a fortis_check::NodesBySpan,
    owns: &'a dyn Fn(&Ty) -> bool,
    ctx: &'a mut crate::codegen::ShapesContext<'p>,
    program: &'a Program,
    constants: &'a HashMap<String, ConstLit>,
    evaluated: Option<&'a fortis_interp::ConstValues>,
    typed_signatures: &'a TypedSignatures,
    queue: &'a mut Vec<(String, Vec<(String, Ty)>)>,
    /// Signatures of lifted bodies are declared in the module before body generation.
    signatures: &'a mut Vec<Signature>,
}

/// Build one body: its graph, freeing sites, and slot kinds.
///
/// Regular functions and generic specializations follow the same path. A
/// specialization differs only in having substituted type information and
/// its own owning parameters.
fn built(
    r: &crate::Routine<'_>,
    signature: Signature,
    params: Vec<fortis_tree::BindingId>,
    captures: &[Capture],
    nested_result: Option<&Ty>,
    bound: &HashMap<String, Ty>,
    each: &mut Each<'_, '_>,
) -> Result<Vec<Ready>, Skipped> {
    let mut env: Vec<EnvField> = Vec::new();
    let mut env_tys: Vec<(u32, Ty)> = Vec::new();
    for c in captures {
        let key = (c.span.file, c.span.start, c.span.end);
        let Some(ty) = each.checked.types.get(c.id) else {
            return Err(Skipped {
                why: format!("the captured name `{}` has no \
                              type", c.name),
                at: Some(key),
                kind: Refusal::Internal,
            });
        };
        let binding = each
            .checked
            .resolution
            .declared_at(c.name_span, &c.name)
            .ok_or_else(|| Skipped {
                why: format!("the captured name `{}` is not \
                              bound", c.name),
                at: Some((c.name_span.file, c.name_span.start, c.name_span.end)),
                kind: Refusal::Internal,
            })?;
        let ty = fortis_check::substituted(ty, bound);
        let kind = each.ctx.kind_of(&ty);
        env.push(EnvField {
            binding: binding.0,
            kind,
        });
        env_tys.push((binding.0, ty));
    }
    let resolution = &each.checked.resolution;
    let type_at = |span| each.nodes.get(&each.checked.types, span)
        .map(|ty| fortis_check::substituted(ty, bound));
    let held = |span| {
        each.nodes.at(span).filter_map(|id| each.checked.types.get(id))
            .chain(each.nodes.undo_at(span).filter_map(|id| each.checked.undo_old.get(id)))
            .any(|ty| (each.owns)(&fortis_check::substituted(ty, bound)))
    };
    let mut_ref = |span| matches!(type_at(span), Some(Ty::MutRef(_)));
    let lowered = fortis_graph::lower_body_lifted_with_requires(
        r.kind,
        &signature.name,
        r.body,
        each.checked.lower_meta(),
        &mut_ref,
        r.binding,
    );
    let (mut graph, nested, requires) = match lowered {
        Ok(pair) => pair,
        Err(fortis_graph::Untranslated(at)) => {
            return Err(Skipped {
                why: "this form is not translated for machine code \
                      yet"
                .to_string(),
                at: Some((at.file, at.start, at.end)),
                kind: Refusal::Form,
            });
        }
    };
    let facts = typed_routine(
        r,
        &signature.name,
        each.program,
        each.ctx.layout,
        each.checked,
        each.nodes,
        each.typed_signatures,
        nested_result,
        bound,
    ).map_or_else(FactResult::default, |(typed, meta)| {
        let result = facts::analyze_with(
            &typed,
            &meta,
            &|name| each.evaluated?.fact(name),
            &each.checked.contracts,
        );
        facts::for_native(&typed, &meta, &result, &graph, &requires)
    });
    facts.apply_requires(&mut graph);
    copies_called(
        &mut graph,
        each.checked,
        each.nodes,
        bound,
        each.queue,
    );
    let reach = fortis_graph::reachable(&graph);
    let mut looking =
        crate::looking_names(&graph, &held, &params, resolution);
    looking.extend(crate::ref_bindings(&graph, &|span| {
        matches!(type_at(span), Some(Ty::Ref(_) | Ty::MutRef(_)))
    }));
    let owning = crate::owning_names(&graph, &held, &params, &looking);
    let given = crate::given_reads(&graph, &held, &looking);
    let freeing = fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    #[cfg(debug_assertions)]
    {
        let owning_set: std::collections::BTreeSet<_> =
            owning.iter().copied().collect();
        if let Err(err) = fortis_graph::verify_graph(
            &graph,
            Some(&owning_set),
            Some(&each.checked.sites),
            false,
        ) {
            panic!("MIR verify failed for `{}`: {err}", signature.name);
        }
    }
    let mut given = given_places(&graph, &given);
    given.extend(crate::given_parts(&graph, &held, &looking));
    let mut one = prepared(
        r,
        signature,
        graph,
        each.checked,
        each.nodes,
        each.ctx,
        freeing,
        given,
        each.program,
        each.constants,
        bound,
        each.queue,
        &env,
        &env_tys,
    )?;
    one.facts = facts;
    let mut out = vec![one];
    for fortis_graph::Lifted { name, function: f, captures, condition_calls } in nested {
        let local = each.checked.condition_bound(&condition_calls, bound);
        let bound = local.as_ref().unwrap_or(bound);
        let key = (f.name_span.file, f.name_span.start, f.name_span.end);
        let Some((tys, result)) = each.checked.nested.get(f.id)
        else {
            return Err(Skipped {
                why: format!(
                    "the nested function `{}` has no types",
                    f.name
                ),
                at: Some(key),
                kind: Refusal::Internal,
            });
        };
        let tys: Vec<Ty> = tys
            .iter()
            .map(|t| fortis_check::substituted(t, bound))
            .collect();
        let result = result
            .as_ref()
            .map(|t| fortis_check::substituted(t, bound));
        let mut lifted = Signature {
            name: name.clone(),
            params: tys.iter().map(|t| each.ctx.kind_of(t)).collect(),
            result: result
                .as_ref()
                .map_or(Kind::Unit, |t| each.ctx.kind_of(t)),
        };
        if !captures.is_empty() {
            lifted.params.insert(0, Kind::Handle);
        }
        each.signatures.push(lifted.clone());
        let binding = resolution.declared_at(f.name_span, &f.name);
        let owning = f
            .params
            .iter()
            .zip(tys.iter())
            .filter(|(_, t)| fortis_check::owns_memory(each.program, t))
            .filter_map(|(p, _)| {
                resolution.declared_at(p.name_span, &p.name)
            })
            .collect();
        let routine = crate::Routine {
            kind: "function",
            name,
            params: &f.params,
            param_tys: Some(&tys),
            binding,
            body: &f.body,
        };
        out.extend(built(&routine, lifted, owning, &captures, result.as_ref(), bound, each)?);
    }
    Ok(out)
}

/// Route a generic function call to its specialization.
///
/// The specialization name combines the function name with its concrete type
/// arguments (e.g. `identity<int>`), drawn from the checker record at the call
/// site and substituted if inside another specialization. Missing copies are
/// queued. Also substitutes type parameters at nested `requires` sites.
fn copies_called(
    graph: &mut fortis_graph::Graph,
    checked: &CheckArtifact,
    nodes: &fortis_check::NodesBySpan,
    bound: &HashMap<String, Ty>,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
) {
    for (b_idx, block) in graph.blocks.iter_mut().enumerate() {
        for (i_idx, instr) in block.instrs.iter_mut().enumerate() {
            let fortis_graph::Instr::Set { op, span, .. } = instr else {
                continue;
            };
            let Some((name, got)) = nodes.get(&checked.instances, *span) else {
                continue;
            };
            let local = graph
                .condition_calls
                .get(&(b_idx as u32, i_idx))
                .and_then(|chain| checked.condition_bound(chain, bound));
            let active = local.as_ref().unwrap_or(bound);
            let got: Vec<(String, Ty)> = got
                .iter()
                .map(|(g, ty)| {
                    (g.clone(), fortis_check::substituted(ty, active))
                })
                .collect();
            if let fortis_graph::Op::Call { callee, .. } = op {
                *callee = copy_name(name, &got);
            }
            queue.push((name.clone(), got));
        }
    }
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

/// Signature types of a generic specialization with `T` substituted.
fn copy_types(
    program: &Program,
    name: &str,
    bound: &HashMap<String, Ty>,
) -> Option<(Vec<Ty>, Option<Ty>)> {
    let put = |t: &Ty| fortis_check::substituted(t, bound);
    fortis_check::generic_signatures(program)
        .into_iter()
        .find(|(n, _, _, _)| n == name)
        .map(|(_, _, p, res)| {
            (p.iter().map(put).collect(), res.as_ref().map(put))
        })
}

/// Borrowed view of ready bodies passed to the code generator.
pub(crate) fn borrowed<'a>(
    ready: &'a [Ready],
    shapes: &'a [fortis_codegen::Shape],
) -> Vec<Body<'a>> {
    ready
        .iter()
        .map(|r| Body {
            signature: &r.signature,
            graph: &r.graph,
            facts: &r.facts,
            places: &r.places,
            names: &r.names,
            params: &r.params,
            freeing: &r.freeing,
            injected: &r.injected,
            stepped: &r.stepped,
            held: &r.held,
            held_places: &r.held_places,
            behind: &r.behind,
            pointee_kinds: &r.pointee_kinds,
            function_places: &r.function_places,
            shapes,
            handle_shapes: &r.handle_shapes,
            cell_states: &r.cell_states,
            cell_messages: &r.cell_messages,
            atomic_state: r.atomic_state,
            const_places: &r.const_places,
            defaults: &r.defaults,
            routine_kind: r.routine_kind,
            receiver_id: r.receiver_id,
            map_types: &r.map_types,
            list_types: &r.list_types,
            arena_costs: &r.arena_costs,
            given: &r.given,
            forms: &r.forms,
            env: if r.env.is_empty() {
                None
            } else {
                Some(&r.env)
            },
        })
        .collect()
}

/// Slot and binding kinds for a single body: function, constructor, or method.
fn prepared(
    r: &crate::Routine<'_>,
    signature: Signature,
    graph: fortis_graph::Graph,
    checked: &CheckArtifact,
    nodes: &fortis_check::NodesBySpan,
    ctx: &mut crate::codegen::ShapesContext,
    freeing: Vec<fortis_graph::Freed>,
    given: HashSet<u32>,
    program: &Program,
    constants: &HashMap<String, ConstLit>,
    bound: &HashMap<String, Ty>,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
    env: &[EnvField],
    env_tys: &[(u32, Ty)],
) -> Result<Ready, Skipped> {
    let layout = ctx.layout;
    let resolution = &checked.resolution;
    let type_at = |span, bound: &HashMap<String, Ty>| nodes.get(&checked.types, span)
        .map(|ty| fortis_check::substituted(ty, bound));
    let lost = |at: Span| Skipped {
        why: "the generator lost the type of this expression".into(),
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Internal,
    };
    let mut places = HashMap::new();
    let mut injected = HashMap::new();
    let mut made_at = HashMap::new();
    let mut names = HashMap::new();
    let mut held = HashMap::new();
    let mut held_places = HashMap::new();
    let mut behind: HashMap<u32, Held> = HashMap::new();
    let mut behind_names: HashMap<u32, Held> = HashMap::new();
    let mut pointee_kinds: HashMap<u32, Kind> = HashMap::new();
    let mut function_places = HashMap::new();
    let mut pointee_names: HashMap<u32, Kind> = HashMap::new();
    let mut handle_shapes: HashMap<u32, u32> = HashMap::new();
    let mut handle_names: HashMap<u32, u32> = HashMap::new();
    let mut cell_states: HashMap<u32, u32> = HashMap::new();
    let mut cell_names: HashMap<u32, u32> = HashMap::new();
    let mut cell_messages = HashMap::new();
    let mut const_places: HashMap<u32, ConstLit> = HashMap::new();
    let mut defaults: HashMap<u32, Vec<(u32, ConstLit)>> =
        HashMap::new();
    let mut map_types: HashMap<u32, (Kind, Kind)> = HashMap::new();
    let mut list_types: HashMap<u32, Kind> = HashMap::new();
    let mut arena_costs: HashMap<u32, u64> = HashMap::new();
    let mut forms: HashMap<u32, fortis_codegen::Form> = HashMap::new();
    let mut form_names: HashMap<u32, fortis_codegen::Form> =
        HashMap::new();
    let mut stray_empty: HashSet<u32> = HashSet::new();
    let mut counters: HashSet<u32> = HashSet::new();
    let mut map_names: HashMap<u32, (Kind, Kind)> = HashMap::new();
    let mut list_names: HashMap<u32, Kind> = HashMap::new();
    let mut fn_names: HashMap<u32, Signature> = HashMap::new();
    let receiver_id = receiver_of(program, r, resolution);
    let all_sigs = fortis_check::signatures(program);
    let (param_tys, _): (Vec<Ty>, Option<Ty>) =
        if let Some(tys) = r.param_tys {
            (tys.to_vec(), None)
        } else {
            match r.kind {
                "constructor" => layout
                    .constructor_types(&r.name)
                    .map(|(p, res)| (p, Some(res)))
                    .unwrap_or_default(),
                "method" => {
                    let (t_name, m_name) = r
                        .name
                        .split_once('.')
                        .unwrap_or((&r.name, ""));
                    layout
                        .method_types(t_name, m_name)
                        .unwrap_or_default()
                }
                _ => all_sigs
                    .iter()
                    .find(|(n, _, _)| n == &r.name)
                    .map(|(_, p, res)| (p.clone(), res.clone()))
                    .or_else(|| copy_types(program, &r.name, bound))
                    .unwrap_or_default(),
            }
        };
    let param_tys: Vec<Ty> = param_tys
        .iter()
        .map(|t| fortis_check::substituted(t, bound))
        .collect();
    let mut params = Vec::new();
    let env_offset = usize::from(!env.is_empty());
    if r.kind == "method" {
        if let Some(rec_id) = receiver_id {
            params.push(rec_id);
            let kind = *signature
                .params
                .get(env_offset)
                .ok_or_else(|| lost(r.body.span))?;
            names.insert(rec_id, kind);
            let rec_ty = param_tys.first();
            let rec_h = rec_ty
                .map(|ty| ctx.held_of(ty))
                .unwrap_or(Held::Flat);
            held.insert(rec_id, rec_h);
            if let Some(pos) = rec_ty.and_then(|t| shape_for(ctx, t)) {
                handle_names.insert(rec_id, pos);
            }
            if let Some(ty) = rec_ty {
                let unref = match ty {
                    Ty::Ref(inner) | Ty::MutRef(inner) => {
                        inner.as_ref()
                    }
                    other => other,
                };
                if let Ty::Map(k, v) = unref {
                    let k_k = ctx.kind_of(k);
                    let v_k = ctx.kind_of(v);
                    map_names.insert(rec_id, (k_k, v_k));
                }
                if let Some(item) = element_of(unref) {
                    list_names.insert(rec_id, ctx.kind_of(item));
                }
                form_names.insert(rec_id, ctx.form_of(ty));
            }
        }
    }
    let p_offset = if r.kind == "method" { 1 } else { 0 };
    for (i, p) in r.params.iter().enumerate() {
        let id = resolution
            .declared_at(p.name_span, &p.name)
            .ok_or_else(|| lost(p.name_span))?;
        params.push(id.0);
        let kind = *signature
            .params
            .get(env_offset + p_offset + i)
            .ok_or_else(|| lost(p.name_span))?;
        names.insert(id.0, kind);
        let p_ty = param_tys.get(p_offset + i);
        let p_held = p_ty
            .map(|ty| ctx.held_of(ty))
            .unwrap_or(Held::Flat);
        held.insert(id.0, p_held);
        if let Some(pos) = p_ty.and_then(|t| shape_for(ctx, t)) {
            handle_names.insert(id.0, pos);
        }
        if let Some(ty) = p_ty {
            if let Ty::Ptr(inner)
            | Ty::MutPtr(inner)
            | Ty::MutRef(inner) = ty
            {
                pointee_names.insert(id.0, ctx.kind_of(inner));
            }
            if let Ty::Ref(inner) | Ty::MutRef(inner)
            | Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
                behind_names.insert(id.0, ctx.held_of(inner));
            }
            let unref = match ty {
                Ty::Ref(inner)
                | Ty::MutRef(inner)
                | Ty::Ptr(inner)
                | Ty::MutPtr(inner) => inner.as_ref(),
                other => other,
            };
            if let Ty::Map(k, v) = unref {
                let k_k = ctx.kind_of(k);
                let v_k = ctx.kind_of(v);
                map_names.insert(id.0, (k_k, v_k));
            }
            if let Some(item) = element_of(unref) {
                list_names.insert(id.0, ctx.kind_of(item));
            }
            if let Some(sig) = fn_sig_of(unref, ctx) {
                fn_names.insert(id.0, sig);
            }
            form_names.insert(id.0, ctx.form_of(ty));
        }
    }
    for (id, ty) in env_tys {
        names.insert(*id, ctx.kind_of(ty));
        held.insert(*id, ctx.held_of(ty));
        if let Some(pos) = shape_for(ctx, ty) {
            handle_names.insert(*id, pos);
        }
        let unref = match ty {
            Ty::Ref(inner)
            | Ty::MutRef(inner)
            | Ty::Ptr(inner)
            | Ty::MutPtr(inner) => inner.as_ref(),
            other => other,
        };
        if let Ty::Map(k, v) = unref {
            let k_k = ctx.kind_of(k);
            let v_k = ctx.kind_of(v);
            map_names.insert(*id, (k_k, v_k));
        }
        if let Some(item) = element_of(unref) {
            list_names.insert(*id, ctx.kind_of(item));
        }
        if let Some(sig) = fn_sig_of(unref, ctx) {
            fn_names.insert(*id, sig);
        }
        form_names.insert(*id, ctx.form_of(ty));
    }
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            let local = graph.condition_calls.get(&(b_idx as u32, i_idx))
                .and_then(|chain| checked.condition_bound(chain, bound));
            let active = local.as_ref().unwrap_or(bound);
            match instr {
                fortis_graph::Instr::Set { dest, op, span } => {
                    if let fortis_graph::Op::BeforeRun { name } = op {
                        if let Some(lit) = constants.get(name) {
                            const_places.insert(dest.0, lit.clone());
                        }
                    }
                    let ty = type_at(*span, active);
                    let typed = ty.as_ref().map(|ty| match op {
                        // For a reset through a reference, the span also names its root.
                        fortis_graph::Op::Const(text) if text == "empty" => ty.behind(),
                        _ => ty,
                    });
                    if let fortis_graph::Op::Message { base, name, .. } = op {
                        let cell = cell_states.get(&base.0)
                            .map(|id| ctx.shapes[*id as usize].name.clone())
                            .ok_or_else(|| lost(*span))?;
                        let (params, _) = layout.method_types(&cell, name)
                            .ok_or_else(|| lost(*span))?;
                        cell_messages.insert(dest.0, CellMessage {
                            handler: format!("{cell}.{name}"),
                            params: params.iter().skip(1)
                                .map(|ty| (ctx.kind_of(ty), ctx.held_of(ty)))
                                .collect(),
                        });
                    }
                    if let Some(sig) = typed.and_then(|ty| fn_sig_of(ty, ctx))
                    {
                        function_places.insert(dest.0, sig);
                    }
                    let inner_part = match op {
                        fortis_graph::Op::More { .. }
                        | fortis_graph::Op::Inside(_)
                        | fortis_graph::Op::Present(_) => true,
                        fortis_graph::Op::Load { name, binding } => {
                            name == "place" && graph.is_minted(*binding)
                        }
                        _ => false,
                    };
                    let target = nodes.get(&checked.injections, *span)
                        .map(|ty| fortis_check::substituted(ty, active));
                    if let Some(target) = target.as_ref().filter(|_| !inner_part) {
                        let inner = kind_at(typed, ctx)
                            .ok_or_else(|| lost(*span))?;
                        let outer = ctx.kind_of(target);
                        if outer == Kind::Other {
                            return Err(not_generated(typed, *span));
                        }
                        injected.insert(dest.0, inner);
                        places.insert(dest.0, outer);
                        made_at.insert(dest.0, *span);
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                        let h = ctx.held_of(target);
                        if h != Held::Flat {
                            held_places.insert(dest.0, h);
                        }
                        forms.insert(dest.0, ctx.form_of(target));
                        if let Some(own) = typed {
                            if inner == Kind::Handle {
                                if let Some(pos) = shape_for(ctx, own) {
                                    handle_shapes.insert(dest.0, pos);
                                }
                            }
                            if let Ty::Map(k, v) = own {
                                map_types.insert(
                                    dest.0,
                                    (ctx.kind_of(k), ctx.kind_of(v)),
                                );
                            }
                            if let Some(item) = element_of(own) {
                                list_types
                                    .insert(dest.0, ctx.kind_of(item));
                            }
                            if let Ty::Span(item) | Ty::MutSpan(item) =
                                own
                            {
                                if let fortis_check::Size::Fixed(n) =
                                    layout.size_of(item)
                                {
                                    arena_costs
                                        .insert(dest.0, n.max(1));
                                }
                            }
                        }
                        continue;
                    }
                    let is_undo_old = matches!(
                        op,
                        fortis_graph::Op::MethodCall { name, .. }
                            if name == "swap~"
                    ) || matches!(
                        op,
                        fortis_graph::Op::Const(t) if t == "empty"
                    ) || matches!(
                        op,
                        fortis_graph::Op::Load { name, binding }
                            if name == "old"
                                && graph.is_minted(*binding)
                    );
                    let old_ty = is_undo_old.then(|| {
                        nodes.undo_at(*span).find_map(|id| checked.undo_old.get(id))
                            .map(|ty| fortis_check::substituted(ty, active))
                    }).flatten();
                    let held_ty = target.as_ref().or(typed).or(old_ty.as_ref());
                    let kind = match op {
                        fortis_graph::Op::BeforeRun { name } => {
                            kind_at(typed, ctx)
                                .or_else(|| {
                                    program
                                        .consts
                                        .iter()
                                        .find(|c| &c.name == name)
                                        .and_then(|c| {
                                            checked.types.get(c.value.id)
                                        })
                                        .map(|ty| ctx.kind_of(ty))
                                })
                                .ok_or_else(|| lost(*span))?
                        }
                        fortis_graph::Op::Present(held)
                        | fortis_graph::Op::Inside(held) => {
                            unwrapped(&places, op, *held).ok_or_else(
                                || not_generated(typed, *span),
                            )?
                        }
                        fortis_graph::Op::Binary {
                            op:
                                fortis_tree::BinOp::Eq
                                | fortis_tree::BinOp::Ne
                                | fortis_tree::BinOp::Lt
                                | fortis_tree::BinOp::Le
                                | fortis_tree::BinOp::Gt
                                | fortis_tree::BinOp::Ge,
                            ..
                        } => Kind::Bool,
                        fortis_graph::Op::Binary { left, right, .. }
                            if counters.contains(&left.0) =>
                        {
                            let step =
                                Kind::Int { bits: 64, signed: true };
                            places.insert(right.0, step);
                            step
                        }
                        fortis_graph::Op::Is { .. } => Kind::Bool,
                        fortis_graph::Op::Arena { .. } => Kind::Handle,
                        fortis_graph::Op::More { .. } => Kind::Bool,
                        fortis_graph::Op::MethodCall {
                            name, ..
                        } if matches!(
                            name.as_str(),
                            "push" | "cut~" | "back~"
                        ) => Kind::Unit,
                        fortis_graph::Op::MethodCall {
                            name, ..
                        } if name == "find~" => {
                            Kind::Int { bits: 64, signed: true }
                        }
                        fortis_graph::Op::MethodCall {
                            name, ..
                        } if name == "len" => {
                            kind_at(typed, ctx).unwrap_or(
                                Kind::Int { bits: 64, signed: true },
                            )
                        }
                        fortis_graph::Op::MethodCall {
                            base,
                            name,
                            args,
                        } if name == "ref" && args.is_empty() => {
                            kind_at(typed, ctx)
                                .or_else(|| places.get(&base.0).copied())
                                .ok_or_else(|| lost(*span))?
                        }
                        fortis_graph::Op::MethodCall {
                            name, ..
                        } if name == "swap~" => old_ty.as_ref()
                            .map(|ty| ctx.kind_of(ty))
                            .or_else(|| kind_at(typed, ctx))
                            .ok_or_else(|| lost(*span))?,
                        fortis_graph::Op::Index { base, .. } => {
                            kind_at(typed, ctx)
                                .or_else(|| {
                                    list_types.get(&base.0).copied()
                                })
                                .or_else(|| {
                                    map_types
                                        .get(&base.0)
                                        .map(|(_, v)| *v)
                                })
                                .ok_or_else(|| lost(*span))?
                        }
                        fortis_graph::Op::Next { source, .. } => {
                            kind_at(typed, ctx)
                                .or_else(|| {
                                    list_types.get(&source.0).copied()
                                })
                                .ok_or_else(|| lost(*span))?
                        }
                        fortis_graph::Op::Call { callee, .. } => {
                            kind_at(typed, ctx)
                                .or_else(|| {
                                    all_sigs
                                        .iter()
                                        .find(|(n, _, _)| n == callee)
                                        .map(|(_, _, res)| match res {
                                            Some(ty) => ctx.kind_of(
                                                &fortis_check::substituted(
                                                    ty, active,
                                                ),
                                            ),
                                            None => Kind::Unit,
                                        })
                                })
                                .ok_or_else(|| lost(*span))?
                        }
                        fortis_graph::Op::Field { base, name } => {
                            if matches!(held_ty, Some(Ty::MutRef(_))) {
                                Kind::Handle
                            } else if let Some(Kind::Record(id)) =
                                places.get(&base.0)
                            {
                                let shape = &ctx.shapes[*id as usize];
                                let idx = shape
                                    .field_index(name)
                                    .ok_or_else(|| lost(*span))?;
                                match shape.boxed[idx] {
                                    true => kind_at(typed, ctx)
                                        .ok_or_else(|| lost(*span))?,
                                    false => shape.fields[idx],
                                }
                            } else if places.get(&base.0)
                                == Some(&Kind::Handle)
                                && handle_shapes.contains_key(&base.0)
                            {
                                let sid = handle_shapes[&base.0];
                                let shape = &ctx.shapes[sid as usize];
                                match shape.field_index(name) {
                                    Some(idx) if shape.boxed[idx] => {
                                        kind_at(typed, ctx)
                                            .ok_or_else(|| lost(*span))?
                                    }
                                    Some(idx) => shape.fields[idx],
                                    None => kind_at(typed, ctx)
                                        .ok_or_else(|| lost(*span))?,
                                }
                            } else if let Some(Kind::Variant(id)) =
                                places.get(&base.0)
                            {
                                let shape = &ctx.shapes[*id as usize];
                                let (v, idx) = shape
                                    .variant_field(name)
                                    .ok_or_else(|| lost(*span))?;
                                match v.boxed[idx] {
                                    true => kind_at(typed, ctx)
                                        .ok_or_else(|| lost(*span))?,
                                    false => v.fields[idx],
                                }
                            } else {
                                kind_at(typed, ctx)
                                    .ok_or_else(|| lost(*span))?
                            }
                        }
                        fortis_graph::Op::Load { name, binding } => {
                            if name == "place" && graph.is_minted(*binding) {
                                counters.insert(dest.0);
                                Kind::Int { bits: 64, signed: true }
                            } else {
                                kind_at(typed, ctx)
                                    .filter(|k| *k != Kind::Other)
                                    .or_else(|| {
                                        names.get(&binding.0).copied()
                                    })
                                    .ok_or_else(|| lost(*span))?
                            }
                        }
                        fortis_graph::Op::Const(text)
                            if text
                                .replace('_', "")
                                .parse::<i64>()
                                .is_ok()
                                && !matches!(
                                    kind_at(typed, ctx),
                                    Some(
                                        Kind::Int { .. }
                                            | Kind::Float { .. }
                                            | Kind::Decimal
                                    )
                                ) =>
                        {
                            Kind::Int { bits: 64, signed: true }
                        }
                        fortis_graph::Op::Const(text)
                            if text.starts_with('"')
                                && kind_at(typed, ctx)
                                    .is_none() =>
                        {
                            Kind::Text
                        }
                        fortis_graph::Op::Const(text)
                            if text == "empty"
                                && !matches!(
                                    kind_at(typed, ctx),
                                    Some(Kind::Maybe(_))
                                ) =>
                        {
                            if let Some(ty) = old_ty.as_ref() {
                                ctx.kind_of(ty)
                            } else {
                                stray_empty.insert(dest.0);
                                Kind::Unit
                            }
                        }
                        fortis_graph::Op::Replace { base, .. } => places
                            .get(&base.0)
                            .copied()
                            .ok_or_else(|| lost(*span))?,
                        fortis_graph::Op::WriteThrough { .. } => {
                            Kind::Unit
                        }
                        fortis_graph::Op::Message {
                            letter: fortis_graph::Letter::Post
                                | fortis_graph::Letter::Emit,
                            ..
                        } => Kind::Unit,
                        _ => kind_at(typed, ctx)
                            .ok_or_else(|| lost(*span))?,
                    };
                    if kind == Kind::Other {
                        return Err(not_generated(typed, *span));
                    }
                    places.insert(dest.0, kind);
                    made_at.insert(dest.0, *span);
                    if let Some(ty) = held_ty {
                        if let Ty::Ref(inner)
                        | Ty::MutRef(inner)
                        | Ty::Ptr(inner)
                        | Ty::MutPtr(inner) = ty
                        {
                            behind.insert(dest.0, ctx.held_of(inner));
                        }
                        if let Ty::Ptr(inner) | Ty::MutPtr(inner)
                        | Ty::MutRef(inner) = ty {
                            pointee_kinds
                                .insert(dest.0, ctx.kind_of(inner));
                        }
                        let unref = match ty {
                            Ty::Ref(inner)
                            | Ty::MutRef(inner)
                            | Ty::Ptr(inner)
                            | Ty::MutPtr(inner) => inner.as_ref(),
                            other => other,
                        };
                        if let Ty::Map(k, v) = unref {
                            let k_k = ctx.kind_of(k);
                            let v_k = ctx.kind_of(v);
                            map_types.insert(dest.0, (k_k, v_k));
                        }
                        if let Some(item) = element_of(unref) {
                            list_types
                                .insert(dest.0, ctx.kind_of(item));
                        }
                        if let Ty::Span(item) | Ty::MutSpan(item) =
                            unref
                        {
                            if let fortis_check::Size::Fixed(n) =
                                layout.size_of(item)
                            {
                                arena_costs.insert(dest.0, n.max(1));
                            }
                        }
                        if let Ty::Range(w) = unref {
                            let item = Kind::Int {
                                bits: w.bits,
                                signed: w.signed,
                            };
                            list_types.insert(dest.0, item);
                        }
                        forms.insert(dest.0, ctx.form_of(ty));
                        if let Some(pos) = cell_shape_of(ctx, ty) {
                            cell_states.insert(dest.0, pos);
                        }
                        let mut h = ctx.held_of(ty);
                        if let (
                            fortis_graph::Op::Inside(_),
                            Held::Maybe(inner),
                        ) = (op, &h)
                        {
                            h = (**inner).clone();
                        }
                        if let Some(Kind::Maybe(_)) =
                            places.get(&dest.0)
                        {
                            if h != Held::Flat
                                && !matches!(h, Held::Maybe(_))
                            {
                                h = Held::Maybe(Box::new(h));
                            }
                        }
                        held_places.insert(dest.0, h);
                    }
                    let addressed =
                        places.get(&dest.0) == Some(&Kind::Handle);
                    if let Some(ty) = held_ty {
                        if entity_name(ty).is_some() || addressed {
                            if let Some(pos) = shape_for(ctx, ty) {
                                handle_shapes.insert(dest.0, pos);
                            }
                        }
                    }
                    if let fortis_graph::Op::Load { binding, .. } = op {
                        if let Some(h) =
                            held.get(&binding.0).cloned()
                        {
                            held_places.insert(dest.0, h);
                        }
                        if let Some(&sid) = cell_names
                            .get(&binding.0)
                        {
                            cell_states.insert(dest.0, sid);
                        }
                        if let Some(h) =
                            behind_names.get(&binding.0).cloned()
                        {
                            behind.entry(dest.0).or_insert(h);
                        }
                        if let Some(&pk) =
                            pointee_names.get(&binding.0)
                        {
                            pointee_kinds.entry(dest.0).or_insert(pk);
                        }
                        if let Some(&sid) =
                            handle_names.get(&binding.0)
                        {
                            handle_shapes.insert(dest.0, sid);
                        }
                        if let Some(&pair) = map_names.get(&binding.0)
                        {
                            map_types.insert(dest.0, pair);
                        }
                        if let Some(&item) = list_names.get(&binding.0)
                        {
                            list_types.insert(dest.0, item);
                        }
                        if let Some(f) = form_names.get(&binding.0) {
                            forms.entry(dest.0).or_insert(f.clone());
                        }
                        if !function_places.contains_key(&dest.0) {
                            if let Some(sig) = fn_names.get(&binding.0) {
                                function_places
                                    .insert(dest.0, sig.clone());
                            }
                        }
                    }
                    if let fortis_graph::Op::Inside(value) = op {
                        if let Some(&sid) = cell_states.get(&value.0) {
                            cell_states.insert(dest.0, sid);
                        }
                    }
                    if let fortis_graph::Op::Replace { base, .. } = op {
                        if let Some(h) =
                            held_places.get(&base.0).cloned()
                        {
                            held_places.insert(dest.0, h);
                        }
                        if let Some(&sid) =
                            handle_shapes.get(&base.0)
                        {
                            handle_shapes.insert(dest.0, sid);
                        }
                        if let Some(&pair) = map_types.get(&base.0) {
                            map_types.insert(dest.0, pair);
                        }
                        if let Some(&item) = list_types.get(&base.0) {
                            list_types.insert(dest.0, item);
                        }
                    }
                    if let fortis_graph::Op::Record { name, fields } = op
                    {
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                        let built = typed
                            .filter(|t| entity_name(t) == Some(name))
                            .cloned()
                            .unwrap_or_else(|| {
                                Ty::Data(name.clone(), Vec::new())
                            });
                        let is_handle = layout.handle(&built);
                        let shape = shape_for(ctx, &built);
                        if let Some(pos) = shape {
                            handle_shapes.insert(dest.0, pos);
                        }
                        let mut field_held = Vec::new();
                        let mut any_non_flat = false;
                        for (_, r) in fields {
                            let h = held_places
                                .get(&r.0)
                                .cloned()
                                .unwrap_or(Held::Flat);
                            if h != Held::Flat {
                                any_non_flat = true;
                            }
                            field_held.push(h);
                        }
                        if held_places.contains_key(&dest.0) {
                        } else if is_handle {
                            let pos = shape.unwrap_or(0);
                            held_places.insert(
                                dest.0,
                                Held::Object(pos, field_held),
                            );
                        } else if any_non_flat {
                            if let Some(pos) = shape {
                                held_places.insert(
                                    dest.0,
                                    Held::Record(pos, field_held),
                                );
                            }
                        }
                    }
                    if let fortis_graph::Op::Create { .. } = op {
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                    }
                    if let fortis_graph::Op::Field { base, name } = op {
                        if let Some(Kind::Record(id)) =
                            places.get(&base.0)
                        {
                            if let Some(shape) =
                                ctx.shapes.get(*id as usize)
                            {
                                if let Some(idx) = shape
                                    .field_index(name)
                                    .filter(|i| !shape.boxed[*i])
                                {
                                    if let Some(Held::Record(
                                        _,
                                        fields,
                                    )) = held_places.get(&base.0)
                                    {
                                        if let Some(h) =
                                            fields.get(idx)
                                        {
                                            held_places.insert(
                                                dest.0,
                                                h.clone(),
                                            );
                                        }
                                    }
                                }
                            }
                        } else if places.get(&base.0)
                            == Some(&Kind::Handle)
                        {
                            if let Some(&sid) =
                                handle_shapes.get(&base.0)
                            {
                                if let Some(shape) =
                                    ctx.shapes.get(sid as usize)
                                {
                                    if let Some(idx) = shape
                                        .field_index(name)
                                        .filter(|i| !shape.boxed[*i])
                                    {
                                        if let Some(Held::Object(
                                            _,
                                            fields,
                                        )) = held_places.get(&base.0)
                                        {
                                            if let Some(h) =
                                                fields.get(idx)
                                            {
                                                held_places.insert(
                                                    dest.0,
                                                    h.clone(),
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let fortis_graph::Op::MethodCall {
                        base,
                        name,
                        ..
                    } = op
                    {
                        let handle = Some(&Kind::Handle);
                        let by_address = places.get(&base.0) == handle
                            && places.get(&dest.0) != handle;
                        if name == "copy" && !by_address {
                            if let Some(h) =
                                held_places.get(&base.0).cloned()
                            {
                                held_places.insert(dest.0, h);
                            }
                        }
                        if matches!(
                            name.as_str(),
                            "ref" | "mut_ref" | "copy"
                        ) {
                            if let Some(&pair) =
                                map_types.get(&base.0)
                            {
                                map_types.insert(dest.0, pair);
                            }
                            if let Some(&item) =
                                list_types.get(&base.0)
                            {
                                list_types.insert(dest.0, item);
                            }
                            if let Some(&sid) =
                                handle_shapes.get(&base.0)
                            {
                                handle_shapes
                                    .entry(dest.0)
                                    .or_insert(sid);
                            }
                            if let Some(f) = forms.get(&base.0).cloned() {
                                forms.entry(dest.0).or_insert(f);
                            }
                        }
                        if name == "len"
                            && places.get(&base.0) != Some(&Kind::Text)
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                        {
                            return Err(Skipped {
                                why: "method `len` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                        if name == "copy"
                            && places.get(&base.0) != Some(&Kind::Text)
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                            && !matches!(
                                places.get(&base.0),
                                Some(
                                    Kind::Record(_)
                                        | Kind::Variant(_)
                                        | Kind::Maybe(_)
                                        | Kind::Closure
                                )
                            )
                        {
                            return Err(Skipped {
                                why: "method `copy` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                        if name == "push"
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                        {
                            return Err(Skipped {
                                why: "method `push` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                    }
                }
                fortis_graph::Instr::Store {
                    binding,
                    value,
                    name,
                    span,
                    ..
                } => {
                    let ty = type_at(*span, active);
                    let typed = ty.as_ref();
                    let is_reason_park = name == fortis_graph::PARKED
                        && span.start == span.end;
                    let minted_place =
                        name == "place" && graph.is_minted(*binding);
                    let kind = if is_reason_park {
                        Kind::Int { bits: 64, signed: false }
                    } else if minted_place {
                        Kind::Int { bits: 64, signed: true }
                    } else if let Some(ty) = typed {
                        ctx.kind_of(ty)
                    } else {
                        places
                            .get(&value.0)
                            .copied()
                            .or_else(|| kind_at(typed, ctx))
                            .ok_or_else(|| lost(*span))?
                    };
                    if kind == Kind::Other {
                        let at = made_at.get(&value.0).unwrap_or(span);
                        return Err(not_generated(type_at(*at, active).as_ref(), *at));
                    }
                    if !names.contains_key(&binding.0) {
                        names.insert(binding.0, kind);
                    }
                    if stray_empty.contains(&value.0) {
                        if let Some(&k) = names.get(&binding.0) {
                            places.insert(value.0, k);
                        }
                    }
                    if !handle_names.contains_key(&binding.0) {
                        if let Some(&sid) = handle_shapes.get(&value.0)
                        {
                            handle_names.insert(binding.0, sid);
                        } else if let Some(ty) = typed {
                            if let Some(pos) = shape_for(ctx, ty) {
                                handle_names.insert(binding.0, pos);
                            }
                        }
                    }
                    if !cell_names.contains_key(&binding.0) {
                        if let Some(&sid) = cell_states.get(&value.0) {
                            cell_names.insert(binding.0, sid);
                        } else if let Some(pos) = typed
                            .and_then(|ty| cell_shape_of(ctx, ty))
                        {
                            cell_names.insert(binding.0, pos);
                        }
                    }
                    if !map_names.contains_key(&binding.0) {
                        if let Some(&pair) = map_types.get(&value.0) {
                            map_names.insert(binding.0, pair);
                        } else if let Some(ty) = typed {
                            let unref = match ty {
                                Ty::Ref(inner) | Ty::MutRef(inner) => {
                                    inner.as_ref()
                                }
                                other => other,
                            };
                            if let Ty::Map(k, v) = unref {
                                let k_k = ctx.kind_of(k);
                                let v_k = ctx.kind_of(v);
                                map_names.insert(
                                    binding.0,
                                    (k_k, v_k),
                                );
                            }
                        }
                    }
                    if !list_names.contains_key(&binding.0) {
                        if let Some(&item) = list_types.get(&value.0) {
                            list_names.insert(binding.0, item);
                        }
                    }
                    if !fn_names.contains_key(&binding.0) {
                        if let Some(sig) = function_places.get(&value.0) {
                            fn_names.insert(binding.0, sig.clone());
                        } else if let Some(sig) = typed
                            .and_then(|ty| fn_sig_of(ty, ctx))
                        {
                            fn_names.insert(binding.0, sig);
                        }
                    }
                    if !pointee_names.contains_key(&binding.0) {
                        if let Some(&pk) = pointee_kinds.get(&value.0)
                        {
                            pointee_names.insert(binding.0, pk);
                        }
                    }
                    if !behind_names.contains_key(&binding.0) {
                        if let Some(h) = behind.get(&value.0).cloned()
                        {
                            behind_names.insert(binding.0, h);
                        }
                    }
                    if !form_names.contains_key(&binding.0) {
                        if is_reason_park {
                            form_names.insert(
                                binding.0,
                                fortis_codegen::Form::Cause,
                            );
                        } else if let Some(f) = forms.get(&value.0) {
                            form_names.insert(binding.0, f.clone());
                        }
                    }
                    let mut h = if is_reason_park || minted_place {
                        Held::Flat
                    } else if let Some(ty) = typed {
                        ctx.held_of(ty)
                    } else {
                        held_places
                            .get(&value.0)
                            .cloned()
                            .unwrap_or(Held::Flat)
                    };
                    match (kind, &h) {
                        (Kind::Maybe(_), Held::Text)
                        | (Kind::Maybe(_), Held::List(..)) => {
                            h = Held::Maybe(Box::new(h));
                        }
                        (Kind::Int { .. } | Kind::Bool, _) => {
                            h = Held::Flat;
                        }
                        _ => {}
                    }
                    if !held.contains_key(&binding.0) {
                        held.insert(binding.0, h);
                    }
                }
                fortis_graph::Instr::Drop { .. } => {}
            }
        }
    }
    let mut stepped = HashMap::new();
    for s in &graph.stepped {
        let local = checked.condition_bound(&s.condition_calls, bound);
        let active = local.as_ref().unwrap_or(bound);
        let kind = kind_at(type_at(s.step, active).as_ref(), ctx)
            .ok_or_else(|| lost(s.step))?;
        stepped.insert((s.binding.0, s.value.0), (s.layer, kind));
    }
    let mut freeing =
        placed_frees(r, &graph, resolution, freeing);
    freeing.retain(|f| {
        matches!(held.get(&f.binding.0), Some(h) if *h != Held::Flat)
    });
    closed_all(ctx, &mut held);
    closed_all(ctx, &mut held_places);
    let atomic_state = if r.kind == "method"
        && let Some((cell, name)) = r.name.split_once('.')
        && let Some(method) = cell_method(program, cell, name)
        && method.atomic
    {
        let state = cell_shape_of(ctx, &Ty::Cell(cell.to_string()))
            .ok_or_else(|| lost(method.name_span))?;
        Some((state, method.writes))
    } else {
        None
    };
    Ok(Ready {
        signature,
        graph,
        facts: FactResult::default(),
        places,
        names,
        params,
        freeing,
        injected,
        stepped,
        held,
        held_places,
        behind,
        pointee_kinds,
        function_places,
        handle_shapes,
        cell_states,
        cell_messages,
        atomic_state,
        const_places,
        defaults,
        routine_kind: r.kind,
        receiver_id,
        map_types,
        list_types,
        arena_costs,
        given,
        forms,
        env: env.to_vec(),
    })
}

/// Signature of an already instantiated function value type.
fn fn_sig_of(
    ty: &Ty,
    ctx: &mut crate::codegen::ShapesContext,
) -> Option<Signature> {
    let Ty::Fn(sig) = ty else { return None };
    let params = sig.params.iter().map(|t| ctx.kind_of(t)).collect();
    let result = sig.result.as_deref().map_or(Kind::Unit, |t| ctx.kind_of(t));
    Some(Signature {
        name: String::new(),
        params,
        result,
    })
}

/// Element type of a list or an arena view.
fn element_of(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::List(item) | Ty::Span(item) | Ty::MutSpan(item) => {
            Some(item)
        }
        _ => None,
    }
}

/// Ownership kinds in a body with no dangling `Again` outside its object.
fn closed_all(
    ctx: &mut crate::codegen::ShapesContext,
    table: &mut HashMap<u32, Held>,
) {
    for h in table.values_mut() {
        *h = ctx.closed(h);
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
                        op: fortis_graph::Op::Inside(of),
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

/// Default field values for a record construction that were omitted at the site.
///
/// Type arguments come from the checker (e.g. `Box { v = 1 }` resolves to
/// `Box<int>`). A cell without `make` is built the same way by zeroing its
/// fields and applying defaults; a cell with `make` constructs its state in
/// the constructor and needs no defaults.
fn built_defaults(
    program: &Program,
    op: &fortis_graph::Op,
    typed: Option<&Ty>,
    ctx: &mut crate::codegen::ShapesContext,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
    at: Span,
) -> Result<Vec<(u32, ConstLit)>, Skipped> {
    let (name, named): (&String, Vec<&str>) = match op {
        fortis_graph::Op::Record { name, fields } => {
            (name, fields.iter().map(|(n, _)| n.as_str()).collect())
        }
        fortis_graph::Op::Create { name, .. }
            if program
                .types
                .iter()
                .any(|t| &t.name == name && t.make.is_none()) =>
        {
            (name, Vec::new())
        }
        _ => return Ok(Vec::new()),
    };
    let args = match typed {
        Some(ty) => args_of(ty).to_vec(),
        None => Vec::new(),
    };
    defaults_of(program, name, &args, &named, ctx, queue)
        .ok_or_else(|| field_default(at))
}

/// Type arguments of an entity type after stripping references and `~T`.
fn args_of(ty: &Ty) -> &[Ty] {
    match ty {
        Ty::Data(_, args) => args,
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner) => args_of(inner),
        _ => &[],
    }
}

/// Computed default bodies: one zero-argument helper function per field
/// returning the default expression.
///
/// The return type is the field type (already verified by the checker) and
/// spans match the declaration so the graph and assembly resolve names and
/// types. `generic` selects generic types, whose helpers are specialized per
/// construction site.
fn computed_defaults(
    program: &Program,
    layout: &Layout,
    generic: bool,
) -> Vec<(String, Ty, fortis_tree::Block)> {
    let mut out = Vec::new();
    let types = program.types.iter();
    for t in types.filter(|t| t.generics.is_empty() != generic) {
        let own = t.generics.iter().map(|(g, _)| Ty::Var(g.clone()));
        let ty = Ty::Data(t.name.clone(), own.collect());
        let typed = layout.field_types(&ty).unwrap_or_default();
        for f in &t.fields {
            let Some(e) = &f.default else {
                continue;
            };
            let found = typed.iter().find(|(n, _)| *n == f.name);
            let (Some((_, f_ty)), None) = (found, literal_of(e)) else {
                continue;
            };
            let back = fortis_tree::ReturnStmt {
                value: Some(e.clone()),
                span: e.span,
            };
            let body = fortis_tree::Block {
                id: fortis_tree::NodeId::DUMMY,
                statements: vec![fortis_tree::Stmt::Return(back)],
                span: e.span,
                tail: false,
            };
            let name = default_name(&t.name, &f.name);
            out.push((name, f_ty.clone(), body));
        }
    }
    out
}

/// Helper function name for a field default: uses `=`, which cannot appear
/// in user function names, preventing collisions.
fn default_name(owner: &str, field: &str) -> String {
    format!("{owner}.{field}=")
}

/// Default values for fields omitted at a construction site.
///
/// Literal defaults (numbers, bools, chars, uninterpolated strings, `empty`,
/// `[]`, `Map()`) are emitted inline. Other expressions call their helper from
/// `computed_defaults` on each construction. Generic types instantiate a
/// specialization per copy (e.g. `Box<string>.n=`) queued by the constructor
/// site.
fn defaults_of(
    program: &Program,
    name: &str,
    args: &[Ty],
    named: &[&str],
    ctx: &mut crate::codegen::ShapesContext,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
) -> Option<Vec<(u32, ConstLit)>> {
    let Some(decl) = program.types.iter().find(|t| t.name == name)
    else {
        return Some(Vec::new());
    };
    if decl.generics.len() != args.len() {
        return None;
    }
    let got: Vec<(String, Ty)> = decl
        .generics
        .iter()
        .map(|(g, _)| g.clone())
        .zip(args.iter().cloned())
        .collect();
    let ty = Ty::Data(name.to_string(), args.to_vec());
    let id = shape_for(ctx, &ty)?;
    let shape = ctx.shapes[id as usize].clone();
    let mut out = Vec::new();
    for f in &decl.fields {
        if named.contains(&f.name.as_str()) {
            continue;
        }
        let Some(e) = &f.default else {
            continue;
        };
        let idx = shape.field_index(&f.name)? as u32;
        let lit = match literal_of(e) {
            Some(lit) => lit,
            None => {
                let mut call = default_name(name, &f.name);
                if !got.is_empty() {
                    queue.push((call.clone(), got.clone()));
                    call = copy_name(&call, &got);
                }
                out.push((idx, ConstLit::Call(call)));
                continue;
            }
        };
        let lit = match (shape.fields[idx as usize], lit) {
            (Kind::Maybe(_), ConstLit::Empty) => ConstLit::Empty,
            (Kind::Maybe(_), other) => ConstLit::Some(Box::new(other)),
            (_, other) => other,
        };
        out.push((idx, lit));
    }
    Some(out)
}

/// Extract a constant literal from a field default expression.
fn literal_of(e: &fortis_tree::Expr) -> Option<ConstLit> {
    use fortis_tree::ExprKind;
    let int = |text: &str| text.replace('_', "").parse::<i128>().ok();
    match &e.kind {
        ExprKind::Float(text) => text
            .replace('_', "")
            .parse::<f64>()
            .ok()
            .map(ConstLit::Float),
        ExprKind::Int(text) => int(text).map(ConstLit::Int),
        ExprKind::Unary {
            op: fortis_tree::UnOp::Neg,
            value,
        } => match &value.kind {
            ExprKind::Int(text) => {
                int(text).map(|n| ConstLit::Int(-n))
            }
            _ => None,
        },
        ExprKind::Bool(b) => Some(ConstLit::Bool(*b)),
        ExprKind::Char(c) => Some(ConstLit::Char(*c)),
        ExprKind::Str(parts) => {
            let mut text = String::new();
            for p in parts {
                match p {
                    fortis_tree::StrPart::Text(s) => text.push_str(s),
                    fortis_tree::StrPart::Expr(_) |
                    fortis_tree::StrPart::Why(_) => {
                        return None
                    }
                }
            }
            Some(ConstLit::Text(text))
        }
        ExprKind::Empty => Some(ConstLit::Empty),
        ExprKind::ListLit(items) if items.is_empty() => {
            Some(ConstLit::NewList)
        }
        ExprKind::Call { callee, args, .. }
            if callee == "Map" && args.is_empty() =>
        {
            Some(ConstLit::NewMap)
        }
        _ => None,
    }
}

/// Refusal for a field default that cannot be emitted as a literal.
fn field_default(at: Span) -> Skipped {
    Skipped {
        why: "this field default is not generated yet".into(),
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Form,
    }
}

/// Slots of ownership-transferring reads taken from bindings.
///
/// Freeing tracks these as graph points while codegen needs slots: `.or` on
/// a moved `~T` yields an owned value, whereas on a retained binding it yields
/// only a view.
fn given_places(
    graph: &fortis_graph::Graph,
    given: &std::collections::BTreeSet<(fortis_graph::BlockId, usize)>,
) -> HashSet<u32> {
    let mut out = HashSet::new();
    for (block, at) in given {
        let instr = &graph.blocks[block.0 as usize].instrs[*at];
        if let fortis_graph::Instr::Set { dest, .. } = instr {
            out.insert(dest.0);
        }
    }
    out
}

/// Refusal for a binding whose type is not yet supported by codegen.
fn not_generated(
    typed: Option<&Ty>,
    at: Span,
) -> Skipped {
    let why = match typed {
        Some(ty) => format!(
            "values of type `{}` are not generated yet",
            ty.name()
        ),
        None => "values of this type are not generated yet".into(),
    };
    Skipped {
        why,
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Form,
    }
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
        fortis_tree::ExprKind::Unary { value, .. }
        | fortis_tree::ExprKind::OrReturn { base: value } => {
            find_then_params_expr(value, resolution, out);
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

/// Kind of the presence flag and inner value for a `~T` query.
///
/// A span alone does not suffice: `x.then { |v| ... }` has one expression
/// span but two slots (presence flag and inner value). The queried value
/// must be `~T`.
fn unwrapped(
    places: &HashMap<u32, Kind>,
    op: &fortis_graph::Op,
    asked: fortis_graph::Reg,
) -> Option<Kind> {
    let asked = *places.get(&asked.0)?;
    let inside = match asked {
        Kind::Handle => Kind::Handle,
        other => other.held()?,
    };
    match op {
        fortis_graph::Op::Present(_) => Some(Kind::Bool),
        _ => Some(inside),
    }
}

/// Look up a record or object layout by full type rather than bare name:
/// generic types have one layout per argument list (e.g. `Box<i8>` vs
/// `Box<string>`) under the same name.
fn shape_for(
    ctx: &mut crate::codegen::ShapesContext,
    ty: &Ty,
) -> Option<u32> {
    let ty = match ty {
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) => {
            return shape_for(ctx, inner);
        }
        Ty::Data(..) | Ty::Enum(_) => ty,
        _ => return None,
    };
    ctx.kind_of(ty);
    ctx.shape_id(ty)
}

/// Entity name behind a type after stripping references and `~T`.
fn entity_name(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Data(name, _) => Some(name.as_str()),
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) => entity_name(inner),
        _ => None,
    }
}

/// State layout behind a cell owner or handle: a cell's state uses the
/// regular `Shape` of type `C`.
fn cell_shape_of(
    ctx: &crate::codegen::ShapesContext,
    ty: &Ty,
) -> Option<u32> {
    match ty {
        Ty::Cell(name) | Ty::Addr(name) => {
            ctx.shape_id(&Ty::Data(name.clone(), Vec::new()))
        }
        Ty::Optional(inner) => cell_shape_of(ctx, inner),
        _ => None,
    }
}

/// Value kind for an expression span.
fn kind_at(
    typed: Option<&Ty>,
    ctx: &mut crate::codegen::ShapesContext,
) -> Option<Kind> {
    typed.map(|ty| ctx.kind_of(ty))
}

/// Convert a frozen constant value into a constant literal.
///
/// `ty` supplies the exact instantiated type including generic arguments so
/// generic records are laid out with the right shape.
fn freeze_to_lit(
    frozen: &fortis_interp::Frozen,
    ty: Option<&Ty>,
    ctx: &mut crate::codegen::ShapesContext,
) -> Option<ConstLit> {
    match frozen {
        fortis_interp::Frozen::Bool(b) => Some(ConstLit::Bool(*b)),
        fortis_interp::Frozen::Int(n, _) => Some(ConstLit::Int(*n)),
        fortis_interp::Frozen::Resource(n) => Some(ConstLit::Int(*n)),
        fortis_interp::Frozen::Float(v, _) => Some(ConstLit::Float(*v)),
        fortis_interp::Frozen::Dec(d) => {
            let (units, scale) = d.parts();
            Some(ConstLit::Decimal(units, scale))
        }
        fortis_interp::Frozen::Char(c) => Some(ConstLit::Char(*c)),
        fortis_interp::Frozen::Str(s) => {
            Some(ConstLit::Text(s.clone()))
        }
        fortis_interp::Frozen::Opt { payload, .. } => match payload {
            Some(inner) => {
                let inner_ty = ty.and_then(|t| match t {
                    Ty::Optional(inner) => Some(inner.as_ref()),
                    _ => None,
                });
                let lit = freeze_to_lit(inner, inner_ty, ctx)?;
                Some(ConstLit::Some(Box::new(lit)))
            }
            None => Some(ConstLit::Empty),
        },
        fortis_interp::Frozen::Struct { type_name, fields } => {
            let ty = ty.cloned().unwrap_or_else(|| {
                Ty::Data(type_name.clone(), Vec::new())
            });
            let kind = ctx.kind_of(&ty);
            let shape_id = match kind {
                Kind::Record(id) => id,
                _ => return None,
            };
            let shape = ctx.shapes.get(shape_id as usize)?;
            if shape.boxed.contains(&true) {
                return None;
            }
            let field_names = shape.field_names.clone();
            let field_types = ctx.layout.field_types(&ty);
            let mut field_lits = Vec::new();
            for f_name in &field_names {
                let (_, f_val) =
                    fields.iter().find(|(n, _)| n == f_name)?;
                let f_ty = field_types.as_ref().and_then(|types| {
                    types
                        .iter()
                        .find(|(n, _)| n == f_name)
                        .map(|(_, ty)| ty)
                });
                field_lits.push(freeze_to_lit(f_val, f_ty, ctx)?);
            }
            Some(ConstLit::Record(shape_id, field_lits))
        }
        fortis_interp::Frozen::Variant {
            enum_name,
            variant,
            fields,
        } => {
            let ty = Ty::Enum(enum_name.clone());
            let kind = ctx.kind_of(&ty);
            let shape_id = match kind {
                Kind::Variant(id) => id,
                _ => return None,
            };
            let (var_idx, field_names) = {
                let shape = ctx.shapes.get(shape_id as usize)?;
                let idx = shape
                    .variants
                    .iter()
                    .position(|v| &v.name == variant)? as u32;
                let case = &shape.variants[idx as usize];
                if case.boxed.contains(&true) {
                    return None;
                }
                (idx, case.field_names.clone())
            };
            let mut field_lits = Vec::new();
            let field_types = ctx
                .layout
                .variant_types(enum_name, variant);
            for f_name in &field_names {
                let (_, f_val) =
                    fields.iter().find(|(n, _)| n == f_name)?;
                let f_ty = field_types.as_ref().and_then(|types| {
                    types
                        .iter()
                        .find(|(n, _)| n == f_name)
                        .map(|(_, ty)| ty)
                });
                field_lits.push(freeze_to_lit(f_val, f_ty, ctx)?);
            }
            Some(ConstLit::Variant(shape_id, var_idx, field_lits))
        }
    }
}
