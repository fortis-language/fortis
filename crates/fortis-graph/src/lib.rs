//! Typed MIR / control-flow IR: linear code decomposed into basic blocks.
//!
//! Lowered from the AST with optional type and site annotations, this layer
//! answers whole-function analyses, drives code generation, and is executed
//! directly by the `fortis-interp` MIR-VM.

pub mod contracts;
pub mod decimal;
mod primitives;
mod sites;
mod ty;
mod faults;

pub use contracts::{ContractSpec, EffectMask, EffectParamId, EffectScope, EffectSet, EffectSubst};
pub use decimal::Decimal;
pub use primitives::{
    ArgMode, Builtin, PrimAlloc, STD_PRIMITIVES, StdPrimitive, builtin_constructor,
    builtin_reads, is_io_primitive, is_nondet_primitive, is_pure_primitive,
    is_time_primitive, primitive,
};
pub use sites::{Site, SiteTable};
pub use faults::{FaultAtom, Faults};
pub use ty::{FnType, IntWidth, MapKind, Ty, substituted, substituted_with_effects};

pub mod ensures;
pub mod facts;
mod ir;
mod print;

pub use ir::{
    Block, BlockId, End, Graph, Instr, Layer, Letter, Op, Part, Piece,
    Reg, RegionId, Stepped, UNPLACED,
};
pub use print::{print_graph, print_graph_with_facts, shown_end, shown_instr, shown_op, sign};

mod lower;

pub use lower::{
    ARMED, Access, CallValueMeta, Instances, Lifted, LowerMeta, MirMeta, NodesBySpan, PARKED, SEARCH_VIEW, PlaceUse, StoreRole,
    TypedContext, Untranslated, lower, lower_body, lower_body_for_analysis,
    lower_body_lifted, lower_body_typed, lower_body_with_refs, lower_stmt_typed,
    lower_stmt_for_analysis, RequiresClause,
    node_spans, text_at_its_turn,
};

mod lifetimes;
mod liveness;

pub use lifetimes::{ends_on_edge, last_needed};
pub use liveness::{Reach, reachable, reachable_on};
pub use print::print_reach;

mod regions;

pub use regions::{Leaves, leaves, print_leaves, region_at};

mod freeing;

pub use freeing::{
    Freed, Where, freeing, freeing_all, materialize_drops,
    placeholders, print_freed, print_freeing, returned_reads, views_of,
};

pub mod owning;
pub use owning::{
    given_parts, given_reads, looking_names, owning_names,
    ref_bindings,
};

mod verify;

pub use verify::{VerifiedMir, VerifyError, bodiless_from, reachable_blocks, verify_graph, verify_graph_analysis};

/// Resolves a body's `Op::MethodCall` sites to specialized routine names.
pub type MethodTargets = std::collections::HashMap<(u32, usize), String>;

/// Whether a body reachable from `starts` or from a field default calls the
/// named primitive.
pub fn reaches_primitive<'a>(
    bodies: impl IntoIterator<
        Item = (&'a str, &'a Graph, Option<&'a MethodTargets>),
    >,
    starts: &[&str],
    primitive: &str,
) -> bool {
    let bodies: std::collections::HashMap<&str, (&Graph, Option<&MethodTargets>)> =
        bodies.into_iter().map(|(name, graph, methods)| (name, (graph, methods))).collect();
    let mut seen = std::collections::HashSet::new();
    let mut queue: Vec<String> =
        starts.iter().filter(|s| bodies.contains_key(*s)).map(|s| (*s).to_string()).collect();
    queue.extend(
        bodies
            .iter()
            .filter(|(_, (graph, _))| graph.kind == "default")
            .map(|(name, _)| (*name).to_string()),
    );
    while let Some(name) = queue.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some((graph, methods)) = bodies.get(name.as_str()) else { continue };
        for (block, entry) in graph.blocks.iter().enumerate() {
            for (index, instr) in entry.instrs.iter().enumerate() {
                let Instr::Set { op, .. } = instr else { continue };
                let target = match op {
                    Op::Call { callee, .. } => {
                        if callee == primitive {
                            return true;
                        }
                        Some(callee.clone())
                    }
                    Op::FnValue { name, .. } => Some(name.clone()),
                    Op::MethodCall { base, name, .. } => {
                        methods
                            .and_then(|m| {
                                m.get(&(block as u32, index)).cloned()
                            })
                            .or_else(|| {
                                let ty = graph
                                    .reg_types
                                    .get(base.0 as usize)?
                                    .as_ref()?;
                                Some(format!(
                                    "{}.{name}",
                                    owner_name(ty)?,
                                ))
                            })
                    }
                    Op::Create { name, .. } => Some(name.clone()),
                    Op::Message { base, name, .. } => graph
                        .reg_types
                        .get(base.0 as usize)
                        .and_then(Option::as_ref)
                        .and_then(owner_name)
                        .map(|owner| format!("{owner}.{name}")),
                    _ => None,
                };
                if let Some(target) = target
                    && bodies.contains_key(target.as_str())
                {
                    queue.push(target);
                }
            }
        }
    }
    false
}

/// The type whose methods a receiver value carries.
fn owner_name(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Data(name, _) | Ty::Enum(name) | Ty::Cell(name) | Ty::Addr(name) => {
            Some(name)
        }
        Ty::Ref(inner) | Ty::MutRef(inner) => owner_name(inner),
        Ty::Optional(inner, _) => owner_name(inner),
        _ => None,
    }
}

/// Decodes a character literal from its MIR spelling.
pub fn parse_char_literal(text: &str) -> Option<char> {
    let text = text.strip_prefix('\'')?.strip_suffix('\'')?;
    if let Some(hex) = text.strip_prefix("\\u{").and_then(|s| s.strip_suffix('}')) {
        return char::from_u32(u32::from_str_radix(hex, 16).ok()?);
    }
    let mut chars = text.chars();
    let value = match chars.next()? {
        '\\' => match chars.next()? {
            'n' => '\n', 'r' => '\r', 't' => '\t', '0' => '\0',
            c => c,
        },
        c => c,
    };
    chars.next().is_none().then_some(value)
}
