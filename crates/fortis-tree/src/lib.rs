//! Abstract syntax tree: nodes and nothing more.
//!
//! Separated from the parser by design. Downstream passes (type
//! checking, interpretation, graph analysis, and code generation) need
//! only the parsed structure, not how the source text was parsed.

use fortis_diagnostics::{FileId, Span};

mod resolution;
pub mod text_show;
pub mod walk;
pub use resolution::{
    const_index_text, writes_binding, BindingId,
    BindingInfo,
    BindingKind, PlaceKey, PlaceStep, Resolution, ScopeId, ScopeInfo,
};

mod type_expr;
pub use type_expr::{FaultExpr, TypeExpr, TypeExprKind, parse_canonical};

/// Stable dense identifier for an AST node within a [`Program`].
///
/// [`NodeId::DUMMY`] (`0`) marks synthetic nodes constructed outside parsing.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct NodeId(pub u32);

impl NodeId {
    pub const DUMMY: NodeId = NodeId(0);

    pub fn is_dummy(self) -> bool {
        self.0 == 0
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Compact dense table keyed by [`NodeId`].
#[derive(Clone, Debug)]
pub struct NodeTable<T>(Vec<Option<T>>);

impl<T> Default for NodeTable<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> NodeTable<T> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    pub fn get(&self, id: NodeId) -> Option<&T> {
        if id.is_dummy() {
            return None;
        }
        self.0.get(id.index()).and_then(Option::as_ref)
    }

    pub fn get_mut(&mut self, id: NodeId) -> Option<&mut T> {
        if id.is_dummy() {
            return None;
        }
        self.0.get_mut(id.index()).and_then(Option::as_mut)
    }

    pub fn insert(&mut self, id: NodeId, val: T) {
        if id.is_dummy() {
            return;
        }
        let idx = id.index();
        if self.0.len() <= idx {
            self.0.resize_with(idx + 1, || None);
        }
        self.0[idx] = Some(val);
    }

    pub fn contains(&self, id: NodeId) -> bool {
        self.get(id).is_some()
    }

    pub fn iter(&self) -> impl Iterator<Item = (NodeId, &T)> {
        self.0.iter().enumerate().filter_map(|(i, slot)| {
            if i == 0 {
                None
            } else {
                slot.as_ref().map(|v| (NodeId(i as u32), v))
            }
        })
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (NodeId, &mut T)> {
        self.0.iter_mut().enumerate().filter_map(|(i, slot)| {
            if i == 0 {
                None
            } else {
                slot.as_mut().map(|v| (NodeId(i as u32), v))
            }
        })
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn len(&self) -> usize {
        self.0.iter().skip(1).filter(|slot| slot.is_some()).count()
    }
}

/// Entire program: a list of top-level declarations.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Program {
    pub functions: Vec<Function>,
    pub enums: Vec<EnumDecl>,
    pub types: Vec<TypeDecl>,
    /// Modules imported by the program.
    pub uses: Vec<UseDecl>,
    /// Source files loaded as modules.
    pub imported_files: Vec<FileId>,
    /// Test declarations: `test` and `scenario`.
    pub tests: Vec<TestDecl>,
    /// Top-level constants.
    pub consts: Vec<ConstDecl>,
}

/// Top-level constant (`const NAME as Type = expr;`), evaluated before
/// execution.
///
/// Written like a variable declaration because it behaves like a
/// file-scoped single-assignment variable that is computed at compile
/// time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    /// Explicit type annotation; required so the checker can verify the
    /// initializer against the author's declared type.
    pub ty: TypeExpr,
    pub value: Expr,
}

/// `test name { ... }` or `scenario name { ... }`.
///
/// Both forms share one AST node because their structure is identical
/// and they differ only in runtime semantics, distinguished by a kind
/// tag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestDecl {
    pub kind: TestKind,
    pub name: String,
    pub name_span: Span,
    pub body: Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestKind {
    /// Single check: set up, act, and assert.
    Test,
    /// Multi-step check maintaining an invariant between steps.
    Scenario,
}

impl TestKind {
    pub fn word(self) -> &'static str {
        match self {
            TestKind::Test => "test",
            TestKind::Scenario => "scenario",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Vis {
    #[default]
    Unspecified,
    Public,
    Private,
}

impl Vis {
    pub fn is_public(self) -> bool {
        self == Self::Public
    }
}

/// Module import declaration (`use foo::bar;`).
///
/// Paths use `::`-separated identifiers rather than slash-separated
/// strings so module names are OS-independent and usable directly in
/// diagnostics, registries, and package names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseDecl {
    pub path: Vec<String>,
    pub span: Span,
    /// Span of each path word, parallel to `path` when parsed from source.
    pub word_spans: Vec<Span>,
}

/// Record type declaration: `struct` or `entity`.
///
/// Both share one AST node because they have identical structure
/// (name and fields) and differ only in assignment semantics, marked
/// by `TypeKind`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub vis: Vis,
    pub kind: TypeKind,
    pub name: String,
    pub name_span: Span,
    /// Generic type parameters (`struct Box<T> { ... }`). Empty for
    /// non-generic types.
    pub generics: Vec<(String, Span)>,
    pub fields: Vec<Field>,
    /// Optional constructor.
    pub make: Option<Make>,
    /// Methods declared on the type.
    pub methods: Vec<Method>,
}

/// Kind of record type: value, reference, or isolated cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeKind {
    Struct,
    Entity,
    /// Isolated cell with private memory, serialized execution, and
    /// message-only external access.
    Cell,
}

impl TypeKind {
    /// Keyword spelling of this type kind in source code.
    pub fn word(self) -> &'static str {
        match self {
            TypeKind::Struct => "struct",
            TypeKind::Entity => "entity",
            TypeKind::Cell => "cell",
        }
    }
}

/// Struct, entity, or cell field, declared with the same syntax as a
/// variable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub is_mut: bool,
    pub ty: TypeExpr,
    /// Default initializer expression, if provided.
    pub default: Option<Expr>,
}

/// Type constructor (`make`).
///
/// Unnamed and invoked via the type name (for example, `User(1)`).
/// Returns its own type (`as State`), `~State`, or `State ~ Fault` by yielding
/// a literal of that type. Has no receiver because the instance does not
/// exist yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Make {
    pub vis: Vis,
    pub params: Vec<Param>,
    /// Declared return type; `None` if omitted (reported by checking).
    pub result: Option<TypeExpr>,
    /// Constructor contract clause, e.g. `make() as State (stateless)`.
    pub effects: Option<Vec<(String, Span)>>,
    pub body: Block,
    pub span: Span,
}

impl Make {
    /// Types of the named faults the result declares, as in `State ~ Neg`.
    pub fn faults(&self) -> impl Iterator<Item = &TypeExpr> {
        let faults = match self.result.as_ref().map(|r| &r.ungrouped().kind) {
            Some(TypeExprKind::Optional(_, faults)) => faults.as_slice(),
            _ => &[],
        };
        faults.iter().filter_map(FaultExpr::ty)
    }

    /// The declared result when it names faults.
    pub fn named_faults(&self) -> Option<&TypeExpr> {
        self.result.as_ref().filter(|_| self.faults().next().is_some())
    }
}

/// Method: a function with a receiver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Method {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    pub result: Option<TypeExpr>,
    /// Whether the method may mutate receiver fields.
    pub writes: bool,
    /// Atomic handler: receiver state changes completely or not at
    /// all. Valid only on cell handlers.
    pub atomic: bool,
    /// Method contract clause, e.g. `get() as int (idempotent)`.
    pub effects: Option<Vec<(String, Span)>>,
    pub body: Block,
}

/// Enumeration declaration: a name and a set of variants.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDecl {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub variants: Vec<Variant>,
}

/// Enum variant: a name and optional named payload fields.
///
/// Payloads use named fields rather than positional type lists so
/// adjacent fields of the same type cannot be accidentally swapped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<Field>,
}

/// Generic parameter of a declaration: a type parameter or an effect
/// contract parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericParam {
    pub name: String,
    pub span: Span,
    pub kind: GenericParamKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenericParamKind {
    /// Type parameter `T` bound by type arguments.
    Type { bounds: Vec<Bound> },
    /// Contract parameter `(E)` representing a set of effects.
    Contract,
}

/// Capability bound on a type parameter specifying permitted
/// operations in the body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Capability {
    Ordered,
    Equatable,
    Copyable,
    Printable,
}

impl Capability {
    /// Keyword spelling used inside `<...>`.
    pub fn word(self) -> &'static str {
        match self {
            Capability::Ordered => "ordered",
            Capability::Equatable => "equatable",
            Capability::Copyable => "copyable",
            Capability::Printable => "printable",
        }
    }

    /// Looks up a capability from the closed set of capability names.
    pub fn named(word: &str) -> Option<Capability> {
        match word {
            "ordered" => Some(Capability::Ordered),
            "equatable" => Some(Capability::Equatable),
            "copyable" => Some(Capability::Copyable),
            "printable" => Some(Capability::Printable),
            _ => None,
        }
    }

    fn bit(self) -> u8 {
        match self {
            Capability::Ordered => 1,
            Capability::Equatable => 2,
            Capability::Copyable => 4,
            Capability::Printable => 8,
        }
    }
}

/// Bitset of type parameter capabilities including implied ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Caps(u8);

impl Caps {
    pub const NONE: Caps = Caps(0);

    pub fn has(self, capability: Capability) -> bool {
        self.0 & capability.bit() != 0
    }

    pub fn with(self, capability: Capability) -> Caps {
        Caps(self.0 | capability.bit()).elaborate()
    }

    /// Closes the set under implications (`ordered` implies
    /// `equatable`).
    pub fn elaborate(self) -> Caps {
        if self.has(Capability::Ordered) {
            Caps(self.0 | Capability::Equatable.bit())
        } else {
            self
        }
    }
}

/// Type parameter bound, e.g. `<T: ordered>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bound {
    pub capability: Capability,
}

/// Function declaration.
///
/// Type annotations remain raw syntax until the type checker resolves
/// them.
#[derive(Debug, Clone)]
pub struct Function {
    pub id: NodeId,
    pub vis: Vis,
    pub name: String,
    /// Function contract clause (for example, `(pure, no_alloc)`).
    /// Stored as raw words for the checker to validate. An explicit
    /// empty `()` (`Some(vec![])`) is distinct from omission (`None`).
    pub effects: Option<Vec<(String, Span)>>,
    /// Preconditions (`requires count > 0`) written before the body,
    /// checked at call sites in declaration order; a false condition
    /// stops the program with the trap `R1020` without entering the
    /// function.
    pub requires: Vec<Expr>,
    /// Name of the result (`out as T`), visible only in `ensures`.
    pub result_name: Option<(String, Span)>,
    /// Postconditions (`ensures condition`) written before the body,
    /// proved at every exit and absent from executable code.
    pub ensures: Vec<EnsureClause>,
    /// Generic parameters (`identity<T, (E)>(...)`); empty for ordinary
    /// functions. Stored by name until instantiated at call sites.
    pub generics: Vec<GenericParam>,
    /// Span of the function name (rather than the whole declaration)
    /// so duplicate-declaration diagnostics highlight the name.
    pub name_span: Span,
    pub params: Vec<Param>,
    /// Return type. `None` means the function returns no value.
    pub result: Option<TypeExpr>,
    pub body: Block,
}

impl PartialEq for Function {
    fn eq(&self, other: &Self) -> bool {
        self.vis == other.vis
            && self.name == other.name
            && self.effects == other.effects
            && self.requires == other.requires
            && self.result_name == other.result_name
            && self.ensures == other.ensures
            && self.generics == other.generics
            && self.name_span == other.name_span
            && self.params == other.params
            && self.result == other.result
            && self.body == other.body
    }
}

impl Eq for Function {}

impl Function {
    /// Conditions of the contract: `requires`, then `ensures`.
    pub fn conditions(&self) -> impl Iterator<Item = &Expr> {
        self.requires
            .iter()
            .chain(self.ensures.iter().map(|c| &c.condition))
    }
}

/// Postcondition `ensures condition`. The `match` form holds a match whose
/// arms are conditions.
#[derive(Debug, Clone)]
pub struct EnsureClause {
    pub id: NodeId,
    pub condition: Expr,
    pub span: Span,
}

impl PartialEq for EnsureClause {
    fn eq(&self, other: &Self) -> bool {
        self.condition == other.condition && self.span == other.span
    }
}

impl Eq for EnsureClause {}

/// Anonymous function expression: `(x as int) as int { ... }`.
///
/// Shares parameters, return type, and body with [`Function`], without
/// its own name, generics, or preconditions. Captured outer bindings
/// are listed explicitly in `captures`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Anonymous {
    /// Explicit capture list (`capture(name, other.copy())`),
    /// snapshotted at closure construction. Empty if nothing is
    /// captured.
    pub captures: Vec<Capture>,
    pub function: Function,
}

/// Single captured binding.
///
/// `copy` distinguishes `capture(s)` (moves `s` into the closure
/// environment) from `capture(s.copy())` (leaves the caller with its
/// own value).
#[derive(Debug, Clone)]
pub struct Capture {
    pub id: NodeId,
    /// Binding name inside the closure body (disambiguated by ID after
    /// resolution).
    pub name: String,
    /// Name read in the enclosing scope when constructing the closure.
    pub source: String,
    pub name_span: Span,
    pub copy: bool,
    pub span: Span,
}

impl PartialEq for Capture {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.source == other.source
            && self.name_span == other.name_span
            && self.copy == other.copy
            && self.span == other.span
    }
}

impl Eq for Capture {}

impl Anonymous {
    /// Returns the body cloned as a [`Function`] for lifting and
    /// summaries. Its name and declaration span are synthetic.
    pub fn lifted(&self) -> Function {
        self.function.clone()
    }
}

/// Function parameter, declared with the same `name as Type` syntax as
/// a local variable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub name_span: Span,
    pub is_mut: bool,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone)]
pub struct Block {
    pub id: NodeId,
    pub statements: Vec<Stmt>,
    pub span: Span,
    /// Whether the final expression is the block's result rather than
    /// a statement.
    pub tail: bool,
}

impl PartialEq for Block {
    fn eq(&self, other: &Self) -> bool {
        self.statements == other.statements
            && self.span == other.span
            && self.tail == other.tail
    }
}

impl Eq for Block {}

/// Statement node: variable binding, expression, control flow, or
/// cell/transaction action.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    /// `name as Type = expr;` (with optional `mut`).
    Let(LetStmt),
    Expr(Expr),
    /// Nested function (`inner(x as int) as int { ... }`).
    ///
    /// Reuses [`Function`]; visibility and capture restrictions are
    /// enforced by the checker.
    Fn(Box<Function>),
    /// Conditional branch (`if cond { ... } else { ... }`).
    If(IfStmt),
    /// Pre-tested loop (`while cond { ... }`).
    While(WhileStmt),
    /// Iteration loop (`for name in source { ... }`).
    For(ForStmt),
    /// Loop control (`break;` and `continue;`) targeting the nearest
    /// enclosing loop.
    Break(Span),
    Continue(Span),
    /// Assignment (`name = expr;`) to an existing binding or place.
    Assign(AssignStmt),
    /// Return from the current function (`return expr;` or `return;`).
    Return(ReturnStmt),
    /// Explicit discard (`discard expr;`) acknowledging an ignored
    /// value.
    Discard(Expr),
    /// Cell drain (`drain cell;`): finishes queued work and closes the
    /// cell.
    Drain(Expr),
    /// Deferred message (`emit`) sent only if the enclosing atomic
    /// handler commits.
    Emit(Expr),
    /// Assertion (`assert cond;`) checked immediately.
    Assert(Expr),
    /// Invariant (`invariant cond;`) that must continue to hold.
    Invariant(Expr),
    /// Fire-and-forget cell message (`post`). Contains a regular
    /// method call node validated by the checker.
    Post(Expr),
    /// Rollback block (`~{ ... }`) registered here and run in LIFO
    /// order on any exit from the function returning empty below this
    /// point.
    Undo(Block),
}

/// Local variable declaration.
///
/// The type annotation is always explicit so the checker verifies the
/// initializer against the author's stated intent rather than merely
/// inferring whatever expression was written.
#[derive(Debug, Clone)]
pub struct LetStmt {
    pub id: NodeId,
    pub name: String,
    pub name_span: Span,
    /// Whether reassignment/mutation is allowed (`false` by default).
    pub is_mut: bool,
    /// Whether shadowing of an existing binding is explicitly declared.
    pub is_shadow: bool,
    /// Declared type syntax.
    pub ty: TypeExpr,
    pub value: Expr,
}

impl PartialEq for LetStmt {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.name_span == other.name_span
            && self.is_mut == other.is_mut
            && self.is_shadow == other.is_shadow
            && self.ty == other.ty
            && self.value == other.value
    }
}

impl Eq for LetStmt {}

#[derive(Debug, Clone)]
pub struct Expr {
    pub id: NodeId,
    pub kind: ExprKind,
    pub span: Span,
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.span == other.span
    }
}

impl Eq for Expr {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    /// Integer and decimal literals stay as raw text until type
    /// checking determines their exact width.
    Int(String),
    Dec(String),
    Float(String),
    Bool(bool),
    Char(char),
    /// String literal as alternating text segments and parsed
    /// substitution expressions.
    Str(Vec<StrPart>),
    Name(String),
    Unary {
        op: UnOp,
        value: Box<Expr>,
    },
    /// Method call (`u.rename("name")`).
    ///
    /// Kept distinct from a function call because the receiver value
    /// determines which type's method is invoked.
    MethodCall {
        base: Box<Expr>,
        name: String,
        name_span: Span,
        args: Vec<Expr>,
    },
    /// Enum variant with payload (`Answer::Later { days = 3 }`).
    ///
    /// Uses named fields in braces just like struct literals, keeping
    /// parentheses exclusively for call arguments.
    VariantLit {
        base: Box<Expr>,
        variant: String,
        variant_span: Span,
        generic_args: Vec<TypeExpr>,
        fields: Vec<(String, Span, Expr)>,
    },
    /// Cell instantiation (`create Worker(1)`).
    ///
    /// Distinct from constructor calls because it produces a handle to
    /// an isolated cell rather than a plain value or reference.
    Create {
        name: String,
        args: Vec<Expr>,
    },
    /// Scoped arena expression (`arena(Resource::bytes(16), "label") { |a| ... }`).
    ///
    /// An expression form rather than a call so it introduces a scoped
    /// binding and guarantees cleanup on every exit path.
    Arena(Box<ArenaExpr>),
    /// Match arm block (`=> { ... }`). Evaluates to its trailing
    /// expression without `;`; a block that always diverges (`break`,
    /// `continue`, `return`) produces no value and fits any arm type.
    Block(Box<Block>),
    /// Block-taking chain step (`x.then { |v| v * 2 }`).
    ///
    /// Distinct from a method call because the block is evaluated
    /// lazily only when needed, unlike eager call arguments.
    ChainCall {
        base: Box<Expr>,
        op: ChainOp,
        op_span: Span,
        block: Box<InlineBlock>,
    },
    /// List search operation: `xs.find(2)`, `xs.any(10..)`,
    /// `xs.count[v](v % 2 == 0)`.
    ///
    /// Distinct from a method call because its argument is a selection
    /// rule and the optional `[v]` slot binds an element name.
    SearchCall {
        base: Box<Expr>,
        op: SearchOp,
        op_span: Span,
        head: Box<SearchHead>,
    },
    /// Indexing (`items[i]`).
    ///
    /// Distinct from field access because field names are checked
    /// statically whereas indices are computed and checked at runtime.
    Index {
        base: Box<Expr>,
        at: Box<Expr>,
    },
    /// List literal (`[1, 2, 3]`, `[]`).
    ///
    /// Square brackets are the only syntax that allocates directly,
    /// keeping allocation cost visible at the source site.
    ListLit(Vec<Expr>),
    /// Range (`0..3`, `low..`).
    ///
    /// Half-open when bounded on the right. When unbounded (`low..`),
    /// runs through the type's maximum value inclusive (for example,
    /// `low..` on `u8` reaches `255` without overflowing).
    Range {
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
    },
    /// Struct literal (`Point { x = 1, y = 2 }`).
    ///
    /// Fields are named and order-independent; positional struct
    /// literals are disallowed to prevent swapping fields of the same
    /// type.
    StructLit {
        name: String,
        generic_args: Vec<TypeExpr>,
        fields: Vec<(String, Span, Expr)>,
    },
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// Chained comparison (`0 <= i < n`).
    ///
    /// Distinct from nested binary comparisons because all links must
    /// hold and each middle operand is evaluated exactly once.
    Chain {
        first: Box<Expr>,
        rest: Vec<(BinOp, Expr)>,
    },
    Call {
        callee: String,
        generic_args: Vec<TypeExpr>,
        args: Vec<Expr>,
    },
    CallValue {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    /// Anonymous function expression: `(x as int) as int { ... }`.
    Fn(Box<Anonymous>),
    /// `match`: the sole conditional expression selecting a value by
    /// pattern.
    Match(MatchExpr),
    /// `empty`: absence of a value. Has no inherent type; its concrete
    /// `~T` is determined by context.
    Empty,
    /// A fault written in place: `~Short { missing = 1 }`, `~c`.
    Fault(Box<Expr>),
    /// Field access (`p.x`) or enum variant path (`Color::Red`, with
    /// `path == true`).
    Member {
        base: Box<Expr>,
        name: String,
        name_span: Span,
        /// `true` when written with `::` (variants only). Dot access
        /// to variants is deprecated syntax rejected by checking.
        path: bool,
    },
    /// Fault exit: `e?`, `e? ~E`, or `.or_return()`.
    ///
    /// Propagates a fault out of the enclosing function, or continues
    /// with the success value. `fault` replaces the fault on the exit
    /// edge; `question` is the span of `?` (`None` for `.or_return()`).
    Try {
        base: Box<Expr>,
        fault: Option<Box<Expr>>,
        question: Option<Span>,
    },
    /// Request-response cell message (`ask`).
    Ask(Box<Expr>),
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self {
            id: NodeId::DUMMY,
            kind,
            span,
        }
    }

    pub fn with_id(id: NodeId, kind: ExprKind, span: Span) -> Self {
        Self { id, kind, span }
    }

    pub fn call_head(name: &str, span: Span) -> Self {
        Self::new(
            ExprKind::Name(name.to_owned()),
            Span::new(span.file, span.start, span.start + name.len() as u32),
        )
    }
}

/// Inline block argument (`{ |v| body }`).
///
/// Parameters are untyped and inferred from the chain receiver. The
/// final expression without `;` is the block's result.
#[derive(Debug, Clone)]
pub struct InlineBlock {
    pub param_ids: Vec<NodeId>,
    pub params: Vec<(String, Span)>,
    pub body: Block,
}

impl PartialEq for InlineBlock {
    fn eq(&self, other: &Self) -> bool {
        self.params == other.params && self.body == other.body
    }
}

impl Eq for InlineBlock {}

/// Chain method names that accept a trailing inline block.
///
/// The set is closed at three names. User types may still define
/// methods with these names, but a block after any other name is a
/// parse error. `find` takes a parenthesized condition instead.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChainOp {
    Then,
    When,
    OrElse,
}

impl ChainOp {
    pub const ALL: [ChainOp; 3] =
        [ChainOp::Then, ChainOp::When, ChainOp::OrElse];

    pub fn name(self) -> &'static str {
        match self {
            ChainOp::Then => "then",
            ChainOp::When => "when",
            ChainOp::OrElse => "or_else",
        }
    }

    pub fn from_name(name: &str) -> Option<ChainOp> {
        ChainOp::ALL.into_iter().find(|op| op.name() == name)
    }
}

/// Search operation on `List`: not reserved keywords, so user types
/// may declare methods with the same names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchOp {
    /// First matching element (`~T`).
    Find,
    /// Whether any element matches (`bool`).
    Any,
    /// Number of matching elements (`int`).
    Count,
    /// Matching elements as a list.
    Keep,
    /// Map each element to a new value.
    Map,
    /// Sum of each element value.
    Sum,
    /// Sort a mutable list by a key.
    Sort,
    /// Sort a mutable list by a key, descending.
    SortDescending,
}

impl SearchOp {
    pub const ALL: [SearchOp; 8] = [
        SearchOp::Find,
        SearchOp::Any,
        SearchOp::Count,
        SearchOp::Keep,
        SearchOp::Map,
        SearchOp::Sum,
        SearchOp::Sort,
        SearchOp::SortDescending,
    ];

    pub fn name(self) -> &'static str {
        match self {
            SearchOp::Find => "find",
            SearchOp::Any => "any",
            SearchOp::Count => "count",
            SearchOp::Keep => "keep",
            SearchOp::Map => "map",
            SearchOp::Sum => "sum",
            SearchOp::Sort => "sort",
            SearchOp::SortDescending => "sort_descending",
        }
    }

    pub fn from_name(name: &str) -> Option<SearchOp> {
        SearchOp::ALL.into_iter().find(|op| op.name() == name)
    }
}

/// Selection rule for a list search call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchHead {
    /// Value or range (`find(2)`, `any(10..)`). Evaluated once before
    /// iteration; values compare with `==` and ranges check
    /// membership.
    Arg(Expr),
    /// Data pattern without bindings (`find(Shape::Circle(_))`).
    Pattern {
        pattern: Pattern,
        span: Span,
    },
    /// Element pattern and predicate (`find[v](v > 3)`). Bindings are
    /// scoped strictly to the predicate.
    Bind {
        pattern: Pattern,
        pattern_span: Span,
        /// Second map name (`[key, value]`), shaped like a `for` value name.
        value: Option<ForValue>,
        cond: Box<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrPart {
    Text(String),
    Expr(Expr),
    /// Reason binding (`{~}`) available where empty values are
    /// matched. The span covers the `~` token.
    Why(Span),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Addr,
    AddrMut,
    Deref,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    And,
    Or,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    /// Returns the ordering direction (`Some(true)` ascending,
    /// `Some(false)` descending) so mixed chains like `a < b > c` can
    /// be rejected.
    pub fn direction(self) -> Option<bool> {
        match self {
            BinOp::Lt | BinOp::Le => Some(true),
            BinOp::Gt | BinOp::Ge => Some(false),
            _ => None,
        }
    }

    /// Maps a fallible arithmetic method name (for example, `add` for
    /// `x.add(1)`) to its corresponding operator. These methods return
    /// an optional instead of trapping.
    pub fn from_method(name: &str) -> Option<BinOp> {
        Some(match name {
            "add" => BinOp::Add,
            "sub" => BinOp::Sub,
            "mul" => BinOp::Mul,
            "div" => BinOp::Div,
            "rem" => BinOp::Rem,
            "shl" => BinOp::Shl,
            "shr" => BinOp::Shr,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitAnd => "&",
            BinOp::BitXor => "^",
            BinOp::BitOr => "|",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
        }
    }
}

impl Stmt {
    pub fn span(&self) -> Span {
        match self {
            Stmt::Let(l) => l.name_span.to(l.value.span),
            Stmt::Expr(e) => e.span,
            Stmt::Fn(f) => f.name_span.to(f.body.span),
            Stmt::If(i) => i.cond.span,
            Stmt::While(w) => w.cond.span,
            Stmt::Undo(b) => b.span,
            Stmt::For(f) => f.name_span.to(f.source.span),
            Stmt::Break(s) | Stmt::Continue(s) => *s,
            Stmt::Assign(a) => a.whole_span(),
            Stmt::Return(r) => r.span,
            Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => e.span,
        }
    }
}

/// Formats the AST with indentation for `fortis parse`.
pub fn print_tree(program: &Program) -> String {
    let mut out = String::new();
    for f in &program.functions {
        out.push_str(&format!("{} {}\n", "function", f.name));
        for p in &f.params {
            out.push_str(&format!(
                "  {} {} as {}\n",
                "parameter", p.name, p.ty
            ));
        }
        for s in &f.body.statements {
            print_stmt(s, 1, &mut out);
        }
    }
    out
}

fn print_stmt(s: &Stmt, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match s {
        Stmt::Let(l) => {
            let m = if l.is_mut { " mut" } else { "" };
            out.push_str(&format!(
                "{pad}{}{m} {} as {}\n",
                "variable", l.name, l.ty
            ));
            print_expr(&l.value, depth + 1, out);
        }
        Stmt::Expr(e) => print_expr(e, depth, out),
        Stmt::Fn(f) => {
            out.push_str(&format!("{pad}{} {}\n", "function", f.name));
            for p in &f.params {
                out.push_str(&format!(
                    "{pad}  {} {} as {}\n",
                    "parameter", p.name, p.ty
                ));
            }
            for s in &f.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::If(i) => {
            out.push_str(&format!("{pad}{}\n", "if"));
            print_expr(&i.cond, depth + 1, out);
            out.push_str(&format!("{pad}  {}\n", "then"));
            for s in &i.then_block.statements {
                print_stmt(s, depth + 2, out);
            }
            if let Some(b) = &i.else_block {
                out.push_str(&format!("{pad}  {}\n", "else"));
                for s in &b.statements {
                    print_stmt(s, depth + 2, out);
                }
            }
        }
        Stmt::While(w) => {
            out.push_str(&format!("{pad}{}\n", "while"));
            print_expr(&w.cond, depth + 1, out);
            for s in &w.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::Undo(b) => {
            out.push_str(&format!("{pad}{}\n", "undo"));
            for s in &b.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::For(f) => {
            let value = f
                .value
                .as_ref()
                .map(|v| format!(", {}", v.name))
                .unwrap_or_default();
            out.push_str(&format!(
                "{pad}{} {}{value}\n",
                "for", f.name
            ));
            print_expr(&f.source, depth + 1, out);
            for s in &f.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                out.push_str(&format!("{pad}{} *\n", "assign"));
                print_expr(ptr, depth + 1, out);
            } else {
                out.push_str(&format!(
                    "{pad}{} {}\n",
                    "assign", a.name
                ));
            }
            print_expr(&a.value, depth + 1, out);
        }
        Stmt::Discard(e) => {
            out.push_str(&format!("{pad}{}\n", "discard"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Post(e) => {
            out.push_str(&format!("{pad}{}\n", "post"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Drain(e) => {
            out.push_str(&format!("{pad}{}\n", "drain"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Emit(e) => {
            out.push_str(&format!("{pad}{}\n", "emit"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Assert(e) => {
            out.push_str(&format!("{pad}{}\n", "assert"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Invariant(e) => {
            out.push_str(&format!("{pad}{}\n", "invariant"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Return(r) => {
            out.push_str(&format!("{pad}{}\n", "return"));
            if let Some(v) = &r.value {
                print_expr(v, depth + 1, out);
            }
        }
        Stmt::Break(_) => {
            out.push_str(&format!("{pad}{}\n", "break"))
        }
        Stmt::Continue(_) => {
            out.push_str(&format!("{pad}{}\n", "continue"))
        }
    }
}

fn print_expr(e: &Expr, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match &e.kind {
        ExprKind::Int(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "int"))
        }
        ExprKind::Dec(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "decimal"))
        }
        ExprKind::Float(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "float"))
        }
        ExprKind::Bool(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "bool"))
        }
        ExprKind::Char(v) => {
            out.push_str(&format!("{pad}{} {v:?}\n", "char"))
        }
        ExprKind::Name(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "name"))
        }
        ExprKind::Empty => {
            out.push_str(&format!("{pad}{}\n", "empty"))
        }
        ExprKind::Fault(inner) => {
            out.push_str(&format!("{pad}{}\n", "fault"));
            print_expr(inner, depth + 1, out);
        }
        ExprKind::Member { base, name, .. } => {
            out.push_str(&format!("{pad}{} {name}\n", "member"));
            print_expr(base, depth + 1, out);
        }
        ExprKind::Try { base, fault, .. } => {
            out.push_str(&format!("{pad}{}\n", "try"));
            print_expr(base, depth + 1, out);
            if let Some(fault) = fault {
                print_expr(fault, depth + 1, out);
            }
        }
        ExprKind::MethodCall {
            base, name, args, ..
        } => {
            out.push_str(&format!("{pad}{} {name}\n", "method"));
            print_expr(base, depth + 1, out);
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::VariantLit {
            variant, fields, ..
        } => {
            out.push_str(&format!("{pad}{} {variant}\n", "variant"));
            for (field, _, value) in fields {
                out.push_str(&format!("{pad}  {} {field}\n", "field"));
                print_expr(value, depth + 2, out);
            }
        }
        ExprKind::Create { name, args } => {
            out.push_str(&format!(
                "{pad}{} {name}
",
                "create"
            ));
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::Arena(a) => {
            out.push_str(&format!(
                "{pad}{} {}
",
                "arena", a.binding
            ));
            print_expr(&a.cap, depth + 1, out);
            print_expr(&a.site, depth + 1, out);
            for st in &a.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::Block(b) => {
            out.push_str(&format!("{pad}{}
", "block"));
            for st in &b.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::ChainCall {
            base, op, block, ..
        } => {
            let names: Vec<&str> =
                block.params.iter().map(|(n, _)| n.as_str()).collect();
            out.push_str(&format!(
                "{pad}{} {} |{}|\n",
                "step",
                op.name(),
                names.join(", ")
            ));
            print_expr(base, depth + 1, out);
            for st in &block.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::SearchCall {
            base, op, head, ..
        } => {
            out.push_str(&format!("{pad}{} {}\n", "search", op.name()));
            print_expr(base, depth + 1, out);
            match &**head {
                SearchHead::Arg(e) => print_expr(e, depth + 1, out),
                SearchHead::Pattern { pattern, .. } => {
                    print_pattern(pattern, depth + 1, out);
                }
                SearchHead::Bind {
                    pattern,
                    value,
                    cond,
                    ..
                } => {
                    let value = value
                        .as_ref()
                        .map(|v| format!(", {}", v.name))
                        .unwrap_or_default();
                    out.push_str(&format!("{pad}  {} {value}\n", "slot"));
                    print_pattern(pattern, depth + 2, out);
                    print_expr(cond, depth + 2, out);
                }
            }
        }
        ExprKind::Index { base, at } => {
            out.push_str(&format!("{pad}{}\n", "at"));
            print_expr(base, depth + 1, out);
            print_expr(at, depth + 1, out);
        }
        ExprKind::ListLit(items) => {
            out.push_str(&format!("{pad}{}\n", "list"));
            for item in items {
                print_expr(item, depth + 1, out);
            }
        }
        ExprKind::Range { start, end } => {
            out.push_str(&format!("{pad}{}\n", "range"));
            if let Some(start) = start {
                print_expr(start, depth + 1, out);
            }
            if let Some(end) = end {
                print_expr(end, depth + 1, out);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            out.push_str(&format!(
                "{pad}{} {name}\n",
                "record"
            ));
            for (field, _, value) in fields {
                out.push_str(&format!("{pad}  {} {field}\n", "field"));
                print_expr(value, depth + 2, out);
            }
        }
        ExprKind::Ask(inner) => {
            out.push_str(&format!("{pad}{}\n", "ask"));
            print_expr(inner, depth + 1, out);
        }
        ExprKind::Str(parts) => {
            out.push_str(&format!("{pad}{}\n", "string"));
            for p in parts {
                match p {
                    StrPart::Text(t) => out.push_str(&format!(
                        "{pad}  {} {t:?}\n",
                        "text"
                    )),
                    StrPart::Expr(x) => print_expr(x, depth + 1, out),
                    StrPart::Why(_) => {
                        out.push_str(&format!("{pad}  {}
", "why"))
                    }
                }
            }
        }
        ExprKind::Unary { op, value } => {
            let name = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::Addr => "&",
                UnOp::AddrMut => "&mut",
                UnOp::Deref => "*",
            };
            out.push_str(&format!("{pad}{} {name}\n", "unary"));
            print_expr(value, depth + 1, out);
        }
        ExprKind::Binary { op, left, right } => {
            out.push_str(&format!(
                "{pad}{} {}\n",
                "binary",
                op.name()
            ));
            print_expr(left, depth + 1, out);
            print_expr(right, depth + 1, out);
        }
        ExprKind::Chain { first, rest } => {
            out.push_str(&format!("{pad}{}\n", "chain"));
            print_expr(first, depth + 1, out);
            for (op, e) in rest {
                out.push_str(&format!(
                    "{pad}  {} {}\n",
                    "link",
                    op.name()
                ));
                print_expr(e, depth + 2, out);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            out.push_str(&format!("{pad}{} {callee}\n", "call"));
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            out.push_str(&format!("{pad}call-value\n"));
            print_expr(callee, depth + 1, out);
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::Fn(f) => {
            let mut head = String::from("function");
            if !f.captures.is_empty() {
                let names: Vec<String> = f
                    .captures
                    .iter()
                    .map(|c| {
                        if c.copy {
                            format!("{}.copy()", c.name)
                        } else {
                            c.name.clone()
                        }
                    })
                    .collect();
                head.push_str(&format!(" capture({})", names.join(", ")));
            }
            let params: Vec<String> = f
                .function
                .params
                .iter()
                .map(|p| {
                    let m = if p.is_mut { "mut " } else { "" };
                    format!("{} as {m}{}", p.name, p.ty)
                })
                .collect();
            head.push_str(&format!(" ({})", params.join(", ")));
            if let Some(result) = &f.function.result {
                head.push_str(&format!(" as {result}"));
            }
            out.push_str(&format!("{pad}{head}\n"));
            for st in &f.function.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::Match(m) => {
            out.push_str(&format!("{pad}{}\n", "match"));
            print_expr(&m.scrutinee, depth + 1, out);
            for arm in &m.arms {
                print_pattern(&arm.pattern, depth + 1, out);
                print_expr(&arm.value, depth + 2, out);
            }
        }
    }
}

fn print_pattern(pattern: &Pattern, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match pattern {
        Pattern::Wildcard => out.push_str(&format!("{pad}{}\n", "else")),
        Pattern::Absent(_) => {
            out.push_str(&format!("{pad}{}\n", "absent"))
        }
        Pattern::Unit(_) => {
            out.push_str(&format!("{pad}{}\n", "unit"))
        }
        Pattern::Fault { inner, .. } => {
            out.push_str(&format!("{pad}{}\n", "fault"));
            print_pattern(inner, depth + 1, out);
        }
        Pattern::Typed { name, ty, .. } => {
            out.push_str(&format!("{pad}{} {name} as {ty}\n", "typed"))
        }
        Pattern::Bind { name, .. } => {
            out.push_str(&format!("{pad}bind {name}\n"))
        }
        Pattern::Range { start, end, .. } => {
            out.push_str(&format!("{pad}range\n"));
            print_expr(start, depth + 1, out);
            if let Some(end) = end {
                print_expr(end, depth + 1, out);
            }
        }
        Pattern::Record { name, fields, rest, .. } => {
            out.push_str(&format!("{pad}record {name} rest={rest}\n"));
            for f in fields {
                print_pattern(&f.pattern, depth + 1, out);
            }
        }
        Pattern::VariantWith { variant, args, .. } => {
            out.push_str(&format!("{pad}{} {variant}\n", "variant"));
            for a in args {
                print_pattern(a, depth + 1, out);
            }
        }
        Pattern::Literal(v) => {
            out.push_str(&format!("{pad}{}\n", "pattern"));
            print_expr(v, depth + 1, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Hand-constructed `main` program that prints a greeting, used to
    /// test AST formatting directly.
    fn hello() -> Program {
        let at = Span::new(0, 0, 0);
        let text = StrPart::Text("Привет".to_string());
        let arg = Expr::new(ExprKind::Str(vec![text]), at);
        let call = ExprKind::Call {
            callee: "print".to_string(),
            generic_args: Vec::new(),
            args: vec![arg],
        };
        Program {
            functions: vec![Function {
                id: NodeId::DUMMY,
                vis: Vis::Unspecified,
                name: "main".to_string(),
                effects: None,
                requires: Vec::new(),
                result_name: None,
                ensures: Vec::new(),
                generics: Vec::new(),
                name_span: at,
                params: Vec::new(),
                result: None,
                body: Block {
                    id: NodeId::DUMMY,
                    statements: vec![Stmt::Expr(Expr::new(call, at))],
                    span: at,
                    tail: false,
                },
            }],
            enums: Vec::new(),
            types: Vec::new(),
            uses: Vec::new(),
            imported_files: Vec::new(),
            tests: Vec::new(),
            consts: Vec::new(),
        }
    }

    #[test]
    fn printed_tree_shows_nesting_by_indent() {
        assert_eq!(
            print_tree(&hello()),
            concat!(
                "function main\n",
                "  call print\n",
                "    string\n",
                "      text \"Привет\"\n",
            )
        );
    }
}

/// Target numeric kind for `to_...` conversion methods.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Numeric {
    Int { bits: u32, signed: bool },
    Float(u32),
    Decimal,
}

impl Numeric {
    /// Maps a conversion method name (for example, `to_i64`, `to_f64`,
    /// `to_decimal`) to its target numeric kind.
    pub fn from_method(name: &str) -> Option<Numeric> {
        let int = |bits, signed| Numeric::Int { bits, signed };
        Some(match name {
            "to_i8" => int(8, true),
            "to_i16" => int(16, true),
            "to_i32" => int(32, true),
            "to_i64" => int(64, true),
            "to_i128" => int(128, true),
            "to_u8" => int(8, false),
            "to_u16" => int(16, false),
            "to_u32" => int(32, false),
            "to_u64" => int(64, false),
            "to_f32" => Numeric::Float(32),
            "to_f64" => Numeric::Float(64),
            "to_decimal" => Numeric::Decimal,
            _ => return None,
        })
    }

    /// Returns whether a conversion exists from `from`.
    /// Floating-point to decimal conversion is disallowed because
    /// binary floats cannot represent decimal amounts exactly.
    pub fn reaches(self, from: Numeric) -> bool {
        !matches!(
            (from, self),
            (Numeric::Float(_) | Numeric::Decimal, Numeric::Decimal)
        )
    }

    /// Returns whether every value of `from` fits in `self`.
    /// Lossless conversions return the value directly; potentially
    /// lossy or out-of-range ones return `~T`. Integer-to-float always
    /// fits (rounding to the nearest float).
    pub fn holds(self, from: Numeric) -> bool {
        match (from, self) {
            (
                Numeric::Int { bits: a, signed: sa },
                Numeric::Int { bits: b, signed: sb },
            ) => (sa == sb && a <= b) || (!sa && sb && a < b),
            (Numeric::Int { .. }, _) => true,
            (Numeric::Float(a), Numeric::Float(b)) => a <= b,
            (Numeric::Decimal, Numeric::Float(_)) => true,
            _ => false,
        }
    }
}

/// Conditional branch statement.
///
/// `else if` has no dedicated node: the parser nests an `IfStmt`
/// inside the `else` branch so downstream passes handle only two
/// cases.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfStmt {
    pub cond: Expr,
    pub then_block: Block,
    pub else_block: Option<Block>,
}

/// Pre-tested `while` loop statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WhileStmt {
    pub cond: Expr,
    pub body: Block,
}

/// Assignment statement with a target name, optional dereference,
/// field/index path, and optional compound operator.
///
/// For compound assignments (`x += y`), the target place is evaluated
/// once.
#[derive(Debug, Clone)]
pub struct AssignStmt {
    pub id: NodeId,
    /// First symbol of the statement: the bracket of `(*p)::x = v`, otherwise
    /// the start of `name_span`.
    pub start: Span,
    pub root_id: NodeId,
    pub name: String,
    pub name_span: Span,
    /// Dereferenced target pointer (`*p = v`, `(*p).x = v`). `None`
    /// for plain name-based assignments.
    pub deref: Option<Box<Expr>>,
    /// Path of field/index steps from the base to the target place:
    /// empty for `p = 9`, one step for `p.x = 9`, two for
    /// `p.inner.n = 9`.
    pub path: Vec<Step>,
    /// Compound assignment operator (`+=`, `-=`, ...). `None` for
    /// plain `=`.
    pub op: Option<BinOp>,
    /// The place up to and including each step, so trap locations for
    /// places like `m["x"] += 1` and `(*p)[1] += 1` cover the full place
    /// including brackets.
    pub ends: Vec<Span>,
    pub value: Expr,
}

impl PartialEq for AssignStmt {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.name_span == other.name_span
            && self.deref == other.deref
            && self.path == other.path
            && self.op == other.op
            && self.ends == other.ends
            && self.value == other.value
    }
}

impl Eq for AssignStmt {}

impl AssignStmt {
    /// Span of the statement from its first symbol through the assigned value.
    pub fn whole_span(&self) -> Span {
        self.start.to(self.value.span)
    }

    /// Span covering the full assigned place from start through the
    /// last step (or just the variable name/`*p` when `path` is
    /// empty).
    pub fn place_span(&self) -> Span {
        match self.ends.last() {
            Some(end) => self.name_span.to(*end),
            None => self.name_span,
        }
    }
}

/// Single step in an assignment path: a statically known field or a
/// dynamically evaluated index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    Field(String, Span),
    Index(Expr),
}

impl Step {
    pub fn span(&self) -> Span {
        match self {
            Step::Field(_, span) => *span,
            Step::Index(e) => e.span,
        }
    }
}

/// Extracts the root name, span, and step path if `e` denotes a place
/// (for example, `node.next` or `xs[i]`). Returns `None` for pure
/// values such as calls, literals, or sums.
pub fn as_place(e: &Expr) -> Option<(String, Span, Vec<Step>)> {
    let (deref, root, at, path) = as_place_or_deref(e)?;
    deref.is_none().then_some((root, at, path))
}

/// Parses a place rooted at a pointer dereference (`(*p)`, `(*q).field`,
/// `(*q)[i]`), returning the pointer expression, root name, root span, and
/// step path. Named places return `None` as the pointer expression.
pub fn as_place_or_deref(
    e: &Expr,
) -> Option<(Option<Expr>, String, Span, Vec<Step>)> {
    match &e.kind {
        ExprKind::Unary { op: UnOp::Deref, value } => {
            Some((Some((**value).clone()), String::new(), e.span, Vec::new()))
        }
        ExprKind::Name(name) => Some((None, name.clone(), e.span, Vec::new())),
        ExprKind::Member { base, name, name_span, .. } => {
            let (deref, root, at, mut path) = as_place_or_deref(base)?;
            path.push(Step::Field(name.clone(), *name_span));
            Some((deref, root, at, path))
        }
        ExprKind::Index { base, at } => {
            let (deref, root, root_at, mut path) = as_place_or_deref(base)?;
            path.push(Step::Index((**at).clone()));
            Some((deref, root, root_at, path))
        }
        _ => None,
    }
}

/// Optional second binder of a `for key, value in source` loop.
#[derive(Debug, Clone)]
pub struct ForValue {
    pub id: NodeId,
    pub name: String,
    pub span: Span,
}

impl PartialEq for ForValue {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name && self.span == other.span
    }
}

impl Eq for ForValue {}

/// `for` loop statement.
///
/// The source is an arbitrary iterable expression (such as a range or
/// list) rather than special loop syntax.
#[derive(Debug, Clone)]
pub struct ForStmt {
    pub id: NodeId,
    pub name: String,
    pub name_span: Span,
    pub value: Option<ForValue>,
    pub source: Expr,
    pub body: Block,
}

impl PartialEq for ForStmt {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.name_span == other.name_span
            && self.value == other.value
            && self.source == other.source
            && self.body == other.body
    }
}

impl Eq for ForStmt {}

/// `return` statement. The value is optional for functions with no
/// return type; `return ~;` holds an `Empty` expression spanning `return ~`;
/// the span is stored explicitly for bare `return;`.
///
/// `local` marks fault exits written as statements (`~?;`, `~E { ... }?;`)
/// whose target is the nearest body: a `match { ... }` block when inside
/// one, otherwise the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReturnStmt {
    pub value: Option<Expr>,
    pub span: Span,
    pub local: bool,
}

/// `match` expression. The scrutinee is stored once so it is
/// guaranteed to be evaluated exactly once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchExpr {
    pub scrutinee: Box<Expr>,
    pub arms: Vec<Arm>,
}

/// Match arm: pattern and result expression.
#[derive(Debug, Clone)]
pub struct Arm {
    pub id: NodeId,
    pub pattern: Pattern,
    pub value: Expr,
    pub span: Span,
}

impl PartialEq for Arm {
    fn eq(&self, other: &Self) -> bool {
        self.pattern == other.pattern
            && self.value == other.value
            && self.span == other.span
    }
}

impl Eq for Arm {}

/// Match pattern: literal, wildcard, variant payload, or layered
/// `~T` patterns (`empty` and typed value).
#[derive(Debug, Clone)]
pub enum Pattern {
    Literal(Expr),
    Range {
        id: NodeId,
        start: Box<Expr>,
        end: Option<Box<Expr>>,
        span: Span,
    },
    Wildcard,
    Bind {
        id: NodeId,
        name: String,
        span: Span,
    },
    Record {
        id: NodeId,
        name: String,
        name_span: Span,
        fields: Vec<FieldPattern>,
        rest: bool,
        span: Span,
    },
    /// Variant pattern carrying bound names or nested patterns.
    VariantWith {
        id: NodeId,
        base: Expr,
        variant: String,
        variant_span: Span,
        args: Vec<Pattern>,
    },
    /// Empty pattern matching the absent outer layer of `~T`.
    Absent(Span),
    /// Success of `() ~ E`: `()`.
    Unit(Span),
    /// A fault: `~_`, `~c as Card`, `~Card::Declined(code)`,
    /// `~Limit { sku, .. }`. `inner` matches the payload; `Wildcard`
    /// takes any fault.
    Fault {
        id: NodeId,
        inner: Box<Pattern>,
        span: Span,
    },
    /// Typed value pattern, e.g. `v as int`.
    Typed {
        id: NodeId,
        name: String,
        name_span: Span,
        ty: TypeExpr,
    },
}

impl PartialEq for Pattern {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Pattern::Literal(a), Pattern::Literal(b)) => a == b,
            (
                Pattern::Range {
                    start: s1,
                    end: e1,
                    span: sp1,
                    ..
                },
                Pattern::Range {
                    start: s2,
                    end: e2,
                    span: sp2,
                    ..
                },
            ) => s1 == s2 && e1 == e2 && sp1 == sp2,
            (Pattern::Wildcard, Pattern::Wildcard) => true,
            (
                Pattern::Bind {
                    name: n1, span: s1, ..
                },
                Pattern::Bind {
                    name: n2, span: s2, ..
                },
            ) => n1 == n2 && s1 == s2,
            (
                Pattern::Record {
                    name: n1,
                    name_span: ns1,
                    fields: f1,
                    rest: r1,
                    span: sp1,
                    ..
                },
                Pattern::Record {
                    name: n2,
                    name_span: ns2,
                    fields: f2,
                    rest: r2,
                    span: sp2,
                    ..
                },
            ) => {
                n1 == n2
                    && ns1 == ns2
                    && f1 == f2
                    && r1 == r2
                    && sp1 == sp2
            }
            (
                Pattern::VariantWith {
                    base: b1,
                    variant: v1,
                    variant_span: vs1,
                    args: a1,
                    ..
                },
                Pattern::VariantWith {
                    base: b2,
                    variant: v2,
                    variant_span: vs2,
                    args: a2,
                    ..
                },
            ) => b1 == b2 && v1 == v2 && vs1 == vs2 && a1 == a2,
            (Pattern::Absent(a), Pattern::Absent(b)) => a == b,
            (Pattern::Unit(a), Pattern::Unit(b)) => a == b,
            (
                Pattern::Fault {
                    inner: a,
                    span: sa,
                    ..
                },
                Pattern::Fault {
                    inner: b,
                    span: sb,
                    ..
                },
            ) => a == b && sa == sb,
            (
                Pattern::Typed {
                    name: n1,
                    name_span: ns1,
                    ty: t1,
                    ..
                },
                Pattern::Typed {
                    name: n2,
                    name_span: ns2,
                    ty: t2,
                    ..
                },
            ) => n1 == n2 && ns1 == ns2 && t1 == t2,
            _ => false,
        }
    }
}

impl Eq for Pattern {}

#[derive(Debug, Clone)]
pub struct FieldPattern {
    pub id: NodeId,
    pub name: String,
    pub name_span: Span,
    pub pattern: Pattern,
}

impl PartialEq for FieldPattern {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.name_span == other.name_span
            && self.pattern == other.pattern
    }
}

impl Eq for FieldPattern {}

/// Returns the span named directly by a pattern (literal, range, or
/// arm label), or `None` for a bare wildcard `_`. Shared between
/// lowering and checking so comparisons and trap sites agree.
pub fn pattern_span(pattern: &Pattern) -> Option<Span> {
    match pattern {
        Pattern::Literal(e) => Some(e.span),
        Pattern::Range { span, .. }
        | Pattern::Bind { span, .. }
        | Pattern::Record { span, .. }
        | Pattern::Absent(span)
        | Pattern::Unit(span)
        | Pattern::Fault { span, .. } => Some(*span),
        Pattern::VariantWith { variant_span, .. } => {
            Some(*variant_span)
        }
        Pattern::Typed { name_span, .. } => Some(*name_span),
        Pattern::Wildcard => None,
    }
}

impl Pattern {
    /// Returns all new local bindings introduced by this pattern.
    pub fn bindings(&self) -> Vec<(String, Span)> {
        let mut out = Vec::new();
        self.collect_bindings(&mut out);
        out
    }

    pub fn collect_bindings(&self, out: &mut Vec<(String, Span)>) {
        match self {
            Pattern::Bind { name, span, .. } => {
                out.push((name.clone(), *span));
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    f.pattern.collect_bindings(out);
                }
            }
            Pattern::VariantWith { args, .. } => {
                for a in args {
                    a.collect_bindings(out);
                }
            }
            Pattern::Typed {
                name, name_span, ..
            } => out.push((name.clone(), *name_span)),
            Pattern::Fault { inner, .. } => inner.collect_bindings(out),
            Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Wildcard
            | Pattern::Absent(_)
            | Pattern::Unit(_) => {}
        }
    }

    /// Returns whether the pattern always matches an already-known
    /// type or variant (only `_` and plain name bindings).
    pub fn is_irrefutable(&self) -> bool {
        match self {
            Pattern::Wildcard | Pattern::Bind { .. } => true,
            Pattern::Record { .. }
            | Pattern::VariantWith { .. }
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Absent(_)
            | Pattern::Unit(_)
            | Pattern::Fault { .. }
            | Pattern::Typed { .. } => false,
        }
    }

    pub fn visit_exprs<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match self {
            Pattern::Literal(e) => f(e),
            Pattern::Range { start, end, .. } => {
                f(start);
                if let Some(end) = end {
                    f(end);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    field.pattern.visit_exprs(f);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                f(base);
                for arg in args {
                    arg.visit_exprs(f);
                }
            }
            Pattern::Fault { inner, .. } => inner.visit_exprs(f),
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Absent(_)
            | Pattern::Unit(_)
            | Pattern::Typed { .. } => {}
        }
    }

    pub fn visit_exprs_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        match self {
            Pattern::Literal(e) => f(e),
            Pattern::Range { start, end, .. } => {
                f(start);
                if let Some(end) = end {
                    f(end);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    field.pattern.visit_exprs_mut(f);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                f(base);
                for arg in args {
                    arg.pattern_visit_mut(f);
                }
            }
            Pattern::Fault { inner, .. } => inner.visit_exprs_mut(f),
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Absent(_)
            | Pattern::Unit(_)
            | Pattern::Typed { .. } => {}
        }
    }

    fn pattern_visit_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        self.visit_exprs_mut(f);
    }
}

/// Scoped arena expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaExpr {
    /// Fixed byte capacity (required so allocation bounds stay
    /// explicit).
    pub cap: Expr,
    /// Label identifying the arena in exhaustion reports.
    pub site: Expr,
    /// Arena binding name between `| |` inside the body.
    pub binding: String,
    pub binding_span: Span,
    pub body: Block,
}

/// Assigns deterministic dense [`NodeId`] values (`1..=N`) to every
/// ID-bearing node in `program` and returns `N`.
pub fn reassign_ids(program: &mut Program) -> u32 {
    let mut next = 1u32;
    let mut bump = || {
        let id = NodeId(next);
        next = next.checked_add(1).expect("node id overflow");
        id
    };
    for f in &mut program.functions {
        assign_function(f, &mut bump);
    }
    for d in &mut program.types {
        for field in &mut d.fields {
            if let Some(e) = &mut field.default {
                assign_expr(e, &mut bump);
            }
        }
        if let Some(m) = &mut d.make {
            assign_block(&mut m.body, &mut bump);
        }
        for m in &mut d.methods {
            assign_block(&mut m.body, &mut bump);
        }
    }
    for e in &mut program.enums {
        for v in &mut e.variants {
            for field in &mut v.fields {
                if let Some(def) = &mut field.default {
                    assign_expr(def, &mut bump);
                }
            }
        }
    }
    for c in &mut program.consts {
        assign_expr(&mut c.value, &mut bump);
    }
    for t in &mut program.tests {
        assign_block(&mut t.body, &mut bump);
    }
    next - 1
}

fn assign_function(f: &mut Function, bump: &mut impl FnMut() -> NodeId) {
    f.id = bump();
    for req in &mut f.requires {
        assign_expr(req, bump);
    }
    for clause in &mut f.ensures {
        clause.id = bump();
        assign_expr(&mut clause.condition, bump);
    }
    assign_block(&mut f.body, bump);
}

fn assign_block(b: &mut Block, bump: &mut impl FnMut() -> NodeId) {
    b.id = bump();
    for s in &mut b.statements {
        assign_stmt(s, bump);
    }
}

fn assign_stmt(s: &mut Stmt, bump: &mut impl FnMut() -> NodeId) {
    match s {
        Stmt::Let(l) => {
            l.id = bump();
            assign_expr(&mut l.value, bump);
        }
        Stmt::Fn(f) => assign_function(f, bump),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => assign_expr(e, bump),
        Stmt::If(i) => {
            assign_expr(&mut i.cond, bump);
            assign_block(&mut i.then_block, bump);
            if let Some(b) = &mut i.else_block {
                assign_block(b, bump);
            }
        }
        Stmt::While(w) => {
            assign_expr(&mut w.cond, bump);
            assign_block(&mut w.body, bump);
        }
        Stmt::Undo(b) => assign_block(b, bump),
        Stmt::For(f) => {
            f.id = bump();
            if let Some(v) = &mut f.value {
                v.id = bump();
            }
            assign_expr(&mut f.source, bump);
            assign_block(&mut f.body, bump);
        }
        Stmt::Assign(a) => {
            a.id = bump();
            a.root_id = bump();
            if let Some(ptr) = &mut a.deref {
                assign_expr(ptr, bump);
            }
            for step in &mut a.path {
                if let Step::Index(e) = step {
                    assign_expr(e, bump);
                }
            }
            assign_expr(&mut a.value, bump);
        }
        Stmt::Return(r) => {
            if let Some(e) = &mut r.value {
                assign_expr(e, bump);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn assign_pattern(p: &mut Pattern, bump: &mut impl FnMut() -> NodeId) {
    match p {
        Pattern::Literal(e) => assign_expr(e, bump),
        Pattern::Range { id, start, end, .. } => {
            *id = bump();
            assign_expr(start, bump);
            if let Some(end) = end {
                assign_expr(end, bump);
            }
        }
        Pattern::Record { id, fields, .. } => {
            *id = bump();
            for f in fields {
                f.id = bump();
                assign_pattern(&mut f.pattern, bump);
            }
        }
        Pattern::VariantWith { id, base, args, .. } => {
            *id = bump();
            assign_expr(base, bump);
            for arg in args {
                assign_pattern(arg, bump);
            }
        }
        Pattern::Fault { id, inner, .. } => {
            *id = bump();
            assign_pattern(inner, bump);
        }
        Pattern::Typed { id, .. } | Pattern::Bind { id, .. } => {
            *id = bump();
        }
        Pattern::Wildcard | Pattern::Absent(_) | Pattern::Unit(_) => {}
    }
}

fn assign_expr(e: &mut Expr, bump: &mut impl FnMut() -> NodeId) {
    e.id = bump();
    match &mut e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(inner) = part {
                    assign_expr(inner, bump);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::Fault(value) => {
            assign_expr(value, bump);
        }
        ExprKind::Member { base, .. } => assign_expr(base, bump),
        ExprKind::Try { base, fault, .. } => {
            assign_expr(base, bump);
            if let Some(fault) = fault {
                assign_expr(fault, bump);
            }
        }
        ExprKind::Binary { left, right, .. } => {
            assign_expr(left, bump);
            assign_expr(right, bump);
        }
        ExprKind::Index { base, at } => {
            assign_expr(base, bump);
            assign_expr(at, bump);
        }
        ExprKind::Chain { first, rest } => {
            assign_expr(first, bump);
            for (_, item) in rest {
                assign_expr(item, bump);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for item in args {
                assign_expr(item, bump);
            }
        }
        ExprKind::Range { start, end } => {
            if let Some(start) = start {
                assign_expr(start, bump);
            }
            if let Some(end) = end {
                assign_expr(end, bump);
            }
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            assign_expr(base, bump);
            for arg in args {
                assign_expr(arg, bump);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            assign_expr(base, bump);
            for (_, _, val) in fields {
                assign_expr(val, bump);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, val) in fields {
                assign_expr(val, bump);
            }
        }
        ExprKind::Arena(a) => {
            assign_expr(&mut a.cap, bump);
            assign_expr(&mut a.site, bump);
            assign_block(&mut a.body, bump);
        }
        ExprKind::Fn(f) => {
            for c in &mut f.captures {
                c.id = bump();
            }
            assign_function(&mut f.function, bump);
        }
        ExprKind::Block(b) => assign_block(b, bump),
        ExprKind::ChainCall { base, block, .. } => {
            assign_expr(base, bump);
            block.param_ids.resize(block.params.len(), NodeId::DUMMY);
            for pid in &mut block.param_ids {
                *pid = bump();
            }
            assign_block(&mut block.body, bump);
        }
        ExprKind::SearchCall { base, head, .. } => {
            assign_expr(base, bump);
            match &mut **head {
                SearchHead::Arg(arg) => assign_expr(arg, bump),
                SearchHead::Pattern { pattern, .. } => {
                    assign_pattern(pattern, bump);
                }
                SearchHead::Bind {
                    pattern,
                    value,
                    cond,
                    ..
                } => {
                    assign_pattern(pattern, bump);
                    if let Some(v) = value {
                        v.id = bump();
                    }
                    assign_expr(cond, bump);
                }
            }
        }
        ExprKind::Match(m) => {
            assign_expr(&mut m.scrutinee, bump);
            for arm in &mut m.arms {
                arm.id = bump();
                assign_pattern(&mut arm.pattern, bump);
                assign_expr(&mut arm.value, bump);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
    }
}
