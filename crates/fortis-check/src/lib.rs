//! Semantic checker: the layer between parsing and execution.
//!
//! Parsed code is not yet meaningful code. `zzz("a");` is syntactically
//! valid while calling a function that does not exist. Running this layer
//! before execution catches errors up front instead of mid-run.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use fortis_diagnostics::{codes, Diagnostic, Sink, Span};
use fortis_tree::{
    const_index_text, pattern_span, Anonymous, ArenaExpr, AssignStmt, BinOp, BindingId, BindingKind,
    Block, ChainOp, EnsureClause, Expr, ExprKind, FieldPattern, ForStmt, Function,
    GenericParam, GenericParamKind, IfStmt, InlineBlock, LetStmt,
    Make, MatchExpr, NodeId, NodeTable, Numeric, Param, Pattern, PlaceKey, PlaceStep, Program,
    Resolution, ReturnStmt, ScopeId, SearchHead, SearchOp, Step, Stmt, StrPart, TestKind,
    TypeDecl, TypeKind, UnOp, Vis, WhileStmt,
};
use fortis_tree::{Capability, Caps, FaultExpr, TypeExpr, TypeExprKind};
use fortis_trap::{Part, Reason};

mod capabilities;
mod const_rules;
mod const_scalars;
mod contracts;
mod lost;
mod mir;
mod moves;
mod proof_lifetimes;
mod specializations;
mod static_arena;
mod type_sizes;
mod visibility;
mod write_analysis;
mod cost;
mod api;
mod arena;
mod artifact;
mod atomic_check;
mod cells;
mod chains;
mod collections;
mod data;
mod effects;
mod ensures;
mod functions;
mod generics;
mod infer;
mod methods;
mod names;
mod patterns;
mod proof;
mod reach;
mod types;

pub use const_scalars::{ConstScalar, ConstScalars};
pub use contracts::effect_scope;
pub use fortis_graph::{
    ArgMode, Builtin, ContractSpec, Decimal, EffectMask, EffectParamId, EffectScope,
    EffectSet, EffectSubst, FaultAtom, Faults, FnType, Instances, IntWidth, MapKind, NodesBySpan, PrimAlloc,
    Site, SiteTable, StdPrimitive, Ty, builtin_constructor, builtin_reads,
    is_io_primitive, is_nondet_primitive, is_pure_primitive, is_time_primitive,
    node_spans, primitive, substituted,
};
pub use fortis_graph::contracts::{CONTRACT_WORDS, OBSERVABLE, WRITE};
pub(crate) use fortis_graph::contracts::covers;
pub use specializations::copy_name;
pub use static_arena::check_constants;
pub use cost::{
    search_walks, spending, spending_in, spending_with_constants,
    SearchWalk, Spend, SpendKind,
};
pub use type_sizes::{Layout, Size, tag_bytes};
pub use api::*;
pub use artifact::*;
pub use collections::*;
pub use data::*;
pub use effects::*;
pub use proof::*;
pub use types::*;
pub(crate) use cells::*;
pub(crate) use generics::*;
pub(crate) use infer::*;
pub(crate) use patterns::*;
pub(crate) use reach::*;

#[cfg(test)]
mod tests;
