//! Typed MIR / control-flow IR: linear code decomposed into basic blocks.
//!
//! Lowered from the AST with optional type and site annotations, this layer
//! answers whole-function analyses, drives code generation, and is executed
//! directly by the `fortis-interp` MIR-VM.

mod ir;
mod print;

pub use ir::{
    Block, BlockId, End, Graph, Instr, Layer, Letter, Op, Part, Piece,
    Reg, RegionId, Stepped, UNPLACED,
};
pub use print::{print_graph, shown_end, shown_instr, shown_op, sign};

mod lower;

pub use lower::{
    Lifted, PARKED, TypedContext, Untranslated, lower, lower_body,
    lower_body_lifted, lower_body_typed, lower_body_with_refs,
    lower_stmt_typed,
};

mod lifetimes;
mod liveness;

pub use lifetimes::{ends_on_edge, last_needed};
pub use liveness::{Reach, reachable};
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
    owning_params, owning_params_of, ref_bindings,
};

mod verify;

pub use verify::{VerifyError, bodiless_from, verify_graph};
