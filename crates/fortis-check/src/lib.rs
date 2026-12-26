//! Semantic checker: the layer between parsing and execution.
//!
//! Parsed code is not yet meaningful code. `zzz("a");` is syntactically
//! valid while calling a function that does not exist. Running this layer
//! before execution catches errors up front instead of mid-run.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use fortis_diagnostics::{codes, Diagnostic, Sink, SourceFile, Span};
use fortis_tree::{
    pattern_span, Anonymous, ArenaExpr, AssignStmt, BinOp, Block,
    ChainOp, Expr, ExprKind, FieldPattern, ForStmt, Function,
    GenericParam, GenericParamKind, IfStmt, InlineBlock, LetStmt,
    Make, MatchExpr, NodeId, NodeTable, Numeric, Param, Pattern, Program, Resolution,
    ReturnStmt, SearchHead, SearchOp, Step, Stmt, StrPart, TestKind,
    TypeDecl, TypeKind, UnOp, Vis, WhileStmt,
};
use fortis_tree::{Capability, Caps, TypeExpr, TypeExprKind};
use fortis_trap::{Part, Reason};

mod capabilities;
mod const_rules;
mod const_scalars;
mod contracts;
mod decimal;
mod lost;
mod moves;
mod primitives;
mod proof_lifetimes;
mod specializations;
mod static_arena;
mod ty;
mod type_sizes;
mod visibility;
mod write_analysis;
mod cost;
mod api;
mod arena;
mod artifact;
mod cells;
mod chains;
mod collections;
mod data;
mod effects;
mod functions;
mod generics;
mod infer;
mod methods;
mod patterns;
mod proof;
mod reach;
mod types;

pub use const_scalars::{ConstScalar, ConstScalars};
pub use contracts::{
    effect_scope, ContractSpec, EffectMask, EffectParamId, EffectScope,
    EffectSet, EffectSubst,
};
pub use decimal::Decimal;
pub use primitives::{
    ArgMode, PrimAlloc, StdPrimitive, builtin_reads, is_io_primitive,
    is_nondet_primitive, is_pure_primitive, primitive, with_std,
};
pub use specializations::copy_name;
pub use static_arena::check_constants;
pub use ty::{FnType, IntWidth, Ty};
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
