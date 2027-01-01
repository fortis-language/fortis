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
    ArgMode, Builtin, PrimAlloc, StdPrimitive, builtin_reads, is_io_primitive,
    is_nondet_primitive, is_pure_primitive, primitive, with_std,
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
