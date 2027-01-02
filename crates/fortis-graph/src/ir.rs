use std::collections::BTreeMap;

use crate::Ty;
use fortis_diagnostics::Span;
use fortis_tree::{BinOp, BindingId, UnOp};

/// Sentinel site index used when no [`crate::SiteTable`] entry is attached.
pub const UNPLACED: u32 = fortis_trap::UNPLACED;

/// Virtual register holding the result of a single lowered operation.
///
/// Unlike a source variable (which may be reassigned and overwrite its previous
/// value), a register is assigned once, giving every intermediate value a unique
/// definition point.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reg(pub u32);

/// Identifier of a basic block within a [`Graph`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct BlockId(pub u32);

/// Segment of an interpolated string: either literal text or a computed register.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    Value(Reg),
}

/// Operation performed by a single instruction.
///
/// All operands are registers rather than nested expressions, so every
/// intermediate value has its own definition point and number.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    /// Literal rendered as text, matching the AST. Width is decided by the type
    /// checker. Uninterpolated strings are also literals with quoted text.
    Const(String),
    /// Reads a local or parameter binding.
    Load {
        binding: BindingId,
        name: String,
    },
    /// Reads a compile-time constant (`const`) evaluated before program start.
    ///
    /// This load carries no binding ID because constants are not function-local
    /// values that can end or be freed inside the function body.
    BeforeRun {
        name: String,
    },
    Unary {
        op: UnOp,
        value: Reg,
    },
    Binary {
        op: BinOp,
        left: Reg,
        right: Reg,
    },
    Call {
        callee: String,
        args: Vec<Reg>,
    },
    FnValue {
        name: String,
        captured: Vec<Reg>,
    },
    CallValue {
        callee: Reg,
        args: Vec<Reg>,
    },
    /// Method call.
    ///
    /// The receiver is stored separately from arguments so ownership analysis can
    /// distinguish `mut` receivers from ordinary arguments.
    MethodCall {
        base: Reg,
        name: String,
        args: Vec<Reg>,
    },
    /// Indexed read: `items[i]`.
    Index {
        base: Reg,
        at: Reg,
    },
    /// List literal built from evaluated registers.
    List(Vec<Reg>),
    /// Field read: `p::x`.
    Field {
        base: Reg,
        name: String,
    },
    /// Record literal built from evaluated fields: `Point { x = 1 }`.
    ///
    /// Fields are stored by name in source evaluation order. Declaration defaults are
    /// omitted because they read nothing in the caller.
    Record {
        name: String,
        fields: Vec<(String, Reg)>,
    },
    /// Enum variant construction: `Answer::Yes`, `Answer::Later { days = r1 }`.
    ///
    /// The name contains the enum and variant separated by a dot. Payloads follow
    /// source order by field name.
    Variant {
        name: String,
        fields: Vec<(String, Reg)>,
    },
    /// Variant tag test used when lowering `match` arms.
    Is {
        value: Reg,
        variant: String,
    },
    /// Cell creation: `create Worker(r0)`.
    ///
    /// Arguments are moved into the cell across an ownership boundary.
    Create {
        name: String,
        args: Vec<Reg>,
    },
    /// Cell message: `ask`, `post`, or `emit` invoking a handler.
    ///
    /// The receiver is the cell handle (read), and arguments travel in the message.
    /// [`Letter`] records whether the message waits for a reply, fires without one,
    /// or is deferred until transaction commit.
    Message {
        letter: Letter,
        base: Reg,
        name: String,
        args: Vec<Reg>,
    },
    /// Cell shutdown: `drain`.
    ///
    /// `explicit` is `true` for a written `drain` call and `false` for implicit
    /// scope-exit closing. Draining an already-stopped cell explicitly raises
    /// `R1009`; implicit scope closing skips it silently.
    Drain {
        cell: Reg,
        explicit: bool,
    },
    /// Key presence check for `m.has(k)`.
    Within {
        at: Reg,
        list: Reg,
    },
    /// Range value: `a..b` or `a..`.
    Range {
        start: Reg,
        end: Option<Reg>,
    },
    /// Iterator check indicating whether a `for` walk has another element at `at`.
    More {
        source: Reg,
        at: Reg,
    },
    /// Fetches the next key or value of a walk at position `at`.
    Next {
        source: Reg,
        at: Reg,
        /// Take the map value part instead of the key.
        value: bool,
    },
    /// Asks a sort for the next key index, or `-1` when sorted. `at` is the
    /// minted place value (`-1` starts fresh) and `before` answers the previous
    /// comparison. The state lives in a side table keyed by the place binding.
    SortNext {
        list: Reg,
        at: Reg,
        before: Reg,
    },
    /// Copy-with-updated-part used to lower path assignments like `p::x = 9`.
    ///
    /// There is no separate field-store instruction: bindings are always written as a
    /// whole so liveness and overwrite freeing treat field updates uniformly.
    /// `inserts` is true only for a simple assignment whose path ends with an index.
    Replace {
        base: Reg,
        path: Vec<Part>,
        value: Reg,
        inserts: bool,
    },
    /// Write through a raw pointer: `*p = v`, `(*p).x = v`, `(*p)[i] = v`.
    /// `inserts` is true only for a simple assignment whose path ends with an index.
    WriteThrough {
        ptr: Reg,
        path: Vec<Part>,
        value: Reg,
        inserts: bool,
    },
    /// Creates an arena with the given byte capacity and site tag.
    ///
    /// Both operands are evaluated outside the arena's own memory region.
    Arena {
        cap: Reg,
        site: Reg,
    },
    /// String concatenation from interpolated pieces in source order.
    Join(Vec<Piece>),
    /// Presence test for an optional value (`~T`): `true` when non-empty.
    ///
    /// The graph carries no types; emptiness is checked directly against the slot.
    Present(Reg),
    /// Extracts the inner payload of a `~T`. Valid only where `Present` succeeded.
    Inside(Reg),
    /// Builds a named fault of `T ~ E`. The fault is the type of `value`.
    /// `cause` keeps the origin of a fault passed on by `return ~c;`.
    Fault {
        value: Reg,
        cause: Option<Reg>,
        site: u32,
    },
    /// Whether `T ~ E` holds this fault; `None` asks about the unnamed one.
    IsFault {
        value: Reg,
        fault: Option<String>,
    },
    /// Payload of a named fault. Valid only where `IsFault` succeeded.
    FaultPart {
        value: Reg,
        fault: String,
    },
    /// Moves `T ~ A` into `T ~ A | B`: same bytes, larger slot. With equal fault sets
    /// it gives the function inside another contract: same bytes, same slot.
    /// From `Ref<T ~ A>` or `MutRef<T ~ A>` it gives the value behind, which stays
    /// with its owner.
    Widen {
        value: Reg,
    },
    /// `assert` statement: halts the program if the operand is `false`.
    ///
    /// Modeled as an action rather than a branch because failure does not transfer
    /// control to another block in the function.
    Assert(Reg),
    /// `requires` check: halts the program with `R1020` if the operand is
    /// `false`, and otherwise assumes it for the following code.
    Require(Reg),
    /// Explicit single-layer injection `T -> ~T`.
    WrapMaybe {
        value: Reg,
    },
    /// Explicit empty optional carrying a [`crate::SiteTable`] index,
    /// or [`UNPLACED`] when no site is assigned.
    EmptyMaybe {
        site: u32,
    },
}

/// Kind of cell message.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Letter {
    /// `ask`: waits for the handler's reply.
    Ask,
    /// `post`: fire-and-forget without waiting for a reply.
    Post,
    /// `emit`: deferred until the end of the transaction.
    Emit,
}

/// One segment of a write path: a named field or a computed index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Field(String),
    Index(Reg),
}

impl Op {
    /// Returns all registers read by this operation.
    pub fn operands(&self) -> Vec<Reg> {
        match self {
            Op::Const(_)
            | Op::Load { .. }
            | Op::BeforeRun { .. }
            | Op::EmptyMaybe { .. } => Vec::new(),
            Op::Unary { value, .. }
            | Op::Present(value)
            | Op::Inside(value)
            | Op::IsFault { value, .. }
            | Op::FaultPart { value, .. }
            | Op::Widen { value }
            | Op::Assert(value)
            | Op::Require(value)
            | Op::WrapMaybe { value } => vec![*value],
            Op::Fault { value, cause, .. } => {
                let mut out = vec![*value];
                out.extend(cause.iter().copied());
                out
            }
            Op::Binary { left, right, .. } => vec![*left, *right],
            Op::Call { args, .. } => args.clone(),
            Op::FnValue { captured, .. } => captured.clone(),
            Op::CallValue { callee: base, args }
            | Op::MethodCall { base, args, .. } => {
                let mut out = Vec::with_capacity(args.len() + 1);
                out.push(*base);
                out.extend(args.iter().copied());
                out
            }
            Op::Index { base, at } => vec![*base, *at],
            Op::List(elements) => elements.clone(),
            Op::Field { base, .. } => vec![*base],
            Op::Range { start, end } => {
                let mut out = vec![*start];
                out.extend(end.iter().copied());
                out
            }
            Op::More { source, at } | Op::Next { source, at, .. } => {
                vec![*source, *at]
            }
            Op::SortNext { list, at, before } => vec![*list, *at, *before],
            Op::Record { fields, .. } | Op::Variant { fields, .. } => {
                fields.iter().map(|(_, r)| *r).collect()
            }
            Op::Is { value, .. } => vec![*value],
            Op::Within { at, list } => vec![*at, *list],
            Op::Create { args, .. } => args.clone(),
            Op::Message { base, args, .. } => {
                let mut out = vec![*base];
                out.extend(args.iter().copied());
                out
            }
            Op::Drain { cell, .. } => vec![*cell],
            Op::Replace { base, path, value, .. } => {
                let mut out = vec![*base];
                for p in path {
                    if let Part::Index(at) = p {
                        out.push(*at);
                    }
                }
                out.push(*value);
                out
            }
            Op::WriteThrough { ptr, path, value, .. } => {
                let mut out = vec![*ptr];
                for p in path {
                    if let Part::Index(at) = p {
                        out.push(*at);
                    }
                }
                out.push(*value);
                out
            }
            Op::Arena { cap, site } => vec![*cap, *site],
            Op::Join(pieces) => pieces
                .iter()
                .filter_map(|p| match p {
                    Piece::Value(r) => Some(*r),
                    Piece::Text(_) => None,
                })
                .collect(),
        }
    }
}

/// Single instruction within a basic block.
///
/// `Set` writes a computed value into a fresh register without mutating bindings.
/// `Store` assigns to a binding, overwriting any prior value; ownership and
/// liveness analyses query `Store` specifically.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Instr {
    Set {
        dest: Reg,
        op: Op,
        span: Span,
    },
    Store {
        binding: BindingId,
        name: String,
        value: Reg,
        span: Span,
    },
    /// Explicit end of ownership for `binding`.
    ///
    /// Emitted only by `materialize_drops` after `freeing_all`, never by
    /// initial lowering.
    Drop {
        binding: BindingId,
        span: Span,
    },
}

/// Role of the value that a chain step writes into its result binding.
///
/// Because the graph is untyped, `~(~int)` can receive `~int` either when
/// `.find` finds an element of `List<~int>` (wrapped as [`Layer::Produced`])
/// or when `.then` forwards an empty `~int` receiver ([`Layer::Carried`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layer {
    /// Step output: a found element, block result, or unwrapped inner value.
    Produced,
    /// Forwarded emptiness from an empty receiver, rejected `.when`, or missed `.find`.
    Carried,
}

/// Metadata recording a chain step's write into its result binding and role.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stepped {
    pub binding: BindingId,
    pub value: Reg,
    pub layer: Layer,
    /// Source span of the full chain step, used by type checking to resolve its type.
    pub step: Span,
    /// Call sites of the inlined `requires` conditions enclosing this step.
    pub condition_calls: Vec<fortis_tree::NodeId>,
}

/// Control-flow terminator of a basic block.
///
/// Every block ends with exactly one terminator and contains no internal
/// branches.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    /// Unconditional jump to the target block.
    Goto(BlockId),
    /// Conditional branch to one of two successor blocks.
    Branch {
        cond: Reg,
        then: BlockId,
        other: BlockId,
    },
    Return(Option<Reg>),
    /// End of a function that returns no value.
    Stop,
}

/// Basic block: straight-line instructions with a single entry and exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub end: End,
    /// Memory region containing this block.
    ///
    /// A region spans multiple blocks (branches and loops). Region `0` is the
    /// function body.
    pub region: RegionId,
}

/// Control-flow graph for a single body (function, method, constructor, or test).
///
/// Block `0` is always the entry block by convention.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
    /// Display label for the body kind (function, method, constructor, test, or scenario).
    pub kind: &'static str,
    pub name: String,
    pub blocks: Vec<Block>,
    /// Region tree storing each region's enclosing parent.
    ///
    /// Region `0` has no parent. This tree mirrors the lexical scope tree keeping
    /// only scopes with their own memory lifetime.
    pub regions: Vec<Option<RegionId>>,
    /// Chain-step write annotations (omitted from text dumps).
    pub stepped: Vec<Stepped>,
    /// First `BindingId` reserved for synthetic bindings introduced during lowering.
    pub minted_from: u32,
    /// Call-site stacks whose `requires` conditions were lowered into `(block, index)`.
    pub condition_calls:
        std::collections::HashMap<(u32, usize), Vec<fortis_tree::NodeId>>,
    /// Function parameters `(binding, name, type)` when lowered with types.
    pub params: Vec<(BindingId, String, Ty)>,
    /// Declared return type when lowered with types.
    pub result: Option<Ty>,
    /// Inferred type per register index when lowered with types.
    pub reg_types: Vec<Option<Ty>>,
    /// Inferred type per binding when lowered with types.
    pub binding_types: BTreeMap<BindingId, Ty>,
    /// Site table indices attached to `(block, instr_index)`.
    pub site_ids: BTreeMap<(u32, usize), u32>,
}

impl Graph {
    /// Reports whether `binding` was synthesized by lowering rather than written in
    /// source.
    ///
    /// Synthetic bindings (`place`, `parked`, `branch`) are identified by numeric
    /// range so user variables with the same names are never confused with them.
    pub fn is_minted(&self, binding: BindingId) -> bool {
        binding.0 >= self.minted_from
    }
}

impl Graph {
    pub fn entry(&self) -> BlockId {
        BlockId(0)
    }

    /// Returns the successor blocks reachable directly from `at`.
    pub fn after(&self, at: BlockId) -> Vec<BlockId> {
        let Some(block) = self.blocks.get(at.0 as usize) else {
            return Vec::new();
        };
        match &block.end {
            End::Goto(to) => vec![*to],
            End::Branch { then, other, .. } => vec![*then, *other],
            End::Return(_) | End::Stop => Vec::new(),
        }
    }

    /// Reachable blocks from the entry, every block before its successors
    /// except along loop edges.
    pub fn reverse_postorder(&self) -> Vec<BlockId> {
        let mut seen = vec![false; self.blocks.len()];
        let mut stack = vec![(self.entry(), false)];
        let mut output = Vec::new();
        while let Some((id, visited)) = stack.pop() {
            if visited {
                output.push(id);
            } else if !std::mem::replace(&mut seen[id.0 as usize], true) {
                stack.push((id, true));
                stack.extend(self.after(id).into_iter().map(|next| (next, false)));
            }
        }
        output.reverse();
        output
    }

    /// Returns the predecessor blocks that jump directly to `at`.
    ///
    /// Computed by scanning terminators rather than cached separately so the two
    /// views can never diverge.
    pub fn before(&self, at: BlockId) -> Vec<BlockId> {
        let mut out = Vec::new();
        for (no, _) in self.blocks.iter().enumerate() {
            let from = BlockId(no as u32);
            if self.after(from).contains(&at) {
                out.push(from);
            }
        }
        out
    }
}

/// Identifier of a lexical memory region.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RegionId(pub u32);

impl Graph {
    /// Reports whether region `outer` outlives region `inner`.
    ///
    /// An outer region outlives any region nested inside it, as well as itself.
    pub fn outlives(&self, outer: RegionId, inner: RegionId) -> bool {
        let mut at = Some(inner);
        while let Some(r) = at {
            if r == outer {
                return true;
            }
            at = *self.regions.get(r.0 as usize).unwrap_or(&None);
        }
        false
    }
}
