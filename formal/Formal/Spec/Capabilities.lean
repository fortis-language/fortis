/-!
Specification of type capabilities, structural predicates, and reference/pointer
validity rules, mirroring:
- `crates/fortis-tree/src/lib.rs` (`Capability`, `Caps`)
- `crates/fortis-graph/src/ty.rs` (`Ty::is_ordered`)
- `crates/fortis-check/src/generics.rs` (`Checker::substitute`)
- `crates/fortis-check/src/capabilities.rs` (`has_capability`, `equatable`,
  `copyable`, `printable`, `holds_fn`, `ref_issue`, `ptr_issue`)
- `crates/fortis-check/src/cells.rs` (`moves_whole`, `holds_ref`,
  `holds_ptr`, `holds_cell`)

No `import Lean`. Total, pure definitions only; no `Classical.choice`.
-/

namespace Formal.Capabilities

set_option backward.match.sparseCases false

/-- Type parameter capabilities declared in `<T: ...>` (`crates/fortis-tree/src/lib.rs` (`Capability`)). -/
inductive Capability where
  | ordered
  | equatable
  | copyable
  | printable
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Capability bitset on a type parameter (`crates/fortis-tree/src/lib.rs` (`Caps`)). -/
structure Caps where
  ordered : Bool := false
  equatable : Bool := false
  copyable : Bool := false
  printable : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Caps

/-- Empty capability set (`Caps::NONE`). -/
def none : Caps := {}

/-- Check whether `cap` is present in `c` (`Caps::has`). -/
def has (c : Caps) (cap : Capability) : Bool :=
  match cap with
  | .ordered => c.ordered
  | .equatable => c.equatable
  | .copyable => c.copyable
  | .printable => c.printable

/-- `ordered` implies `equatable` (`Caps::elaborate`, `crates/fortis-tree/src/lib.rs`). -/
def elaborate (c : Caps) : Caps :=
  if c.ordered then { c with equatable := true } else c

/-- Add `cap` and close under `ordered → equatable` (`Caps::with`, `crates/fortis-tree/src/lib.rs`). -/
def withCap (c : Caps) (cap : Capability) : Caps :=
  let next :=
    match cap with
    | .ordered => { c with ordered := true }
    | .equatable => { c with equatable := true }
    | .copyable => { c with copyable := true }
    | .printable => { c with printable := true }
  next.elaborate

end Caps

/-- Algebraic model of Fortis types (`crates/fortis-graph/src/ty.rs`).
Records represent acyclic, resolved struct fields. Optional types record their
named fault types; unnamed faults carry no type to inspect. -/
inductive Ty where
  | int
  | float
  | bool
  | char
  | str
  | decimal
  | unit
  | range
  | arena
  | cause
  | resource
  | list (t : Ty)
  | map (tree : Bool) (k v : Ty)
  | opt (t : Ty) (faults : List Ty)
  | record (fields : List Ty)
  | ref (t : Ty)
  | mutRef (t : Ty)
  | ptr (t : Ty)
  | mutPtr (t : Ty)
  | span (t : Ty)
  | mutSpan (t : Ty)
  | fnTy (noCapture : Bool) (params : List Ty) (ret : Ty)
  | cell
  | addr
  | var (id : Nat)
  deriving BEq, Inhabited

namespace Ty

mutual
/-- Structural substitution for type parameters `<T>` (`crates/fortis-graph/src/ty.rs` (`substituted`)). -/
def subst (env : Nat → Ty) : Ty → Ty
  | .int => .int
  | .float => .float
  | .bool => .bool
  | .char => .char
  | .str => .str
  | .decimal => .decimal
  | .unit => .unit
  | .range => .range
  | .arena => .arena
  | .cause => .cause
  | .resource => .resource
  | .list t => .list (subst env t)
  | .map tree k v => .map tree (subst env k) (subst env v)
  | .opt t faults => .opt (subst env t) (substList env faults)
  | .record fields => .record (substList env fields)
  | .ref t => .ref (subst env t)
  | .mutRef t => .mutRef (subst env t)
  | .ptr t => .ptr (subst env t)
  | .mutPtr t => .mutPtr (subst env t)
  | .span t => .span (subst env t)
  | .mutSpan t => .mutSpan (subst env t)
  | .fnTy nc params ret => .fnTy nc (substList env params) (subst env ret)
  | .cell => .cell
  | .addr => .addr
  | .var id => env id

def substList (env : Nat → Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => subst env t :: substList env ts
end

mutual
/-- Whether a type contains no type parameter `var`. -/
def isClosed : Ty → Bool
  | .int => true
  | .float => true
  | .bool => true
  | .char => true
  | .str => true
  | .decimal => true
  | .unit => true
  | .range => true
  | .arena => true
  | .cause => true
  | .resource => true
  | .list t => isClosed t
  | .map _ k v => isClosed k && isClosed v
  | .opt t faults => isClosed t && isClosedList faults
  | .record fields => isClosedList fields
  | .ref t => isClosed t
  | .mutRef t => isClosed t
  | .ptr t => isClosed t
  | .mutPtr t => isClosed t
  | .span t => isClosed t
  | .mutSpan t => isClosed t
  | .fnTy _ params ret => isClosedList params && isClosed ret
  | .cell => true
  | .addr => true
  | .var _ => false

def isClosedList : List Ty → Bool
  | [] => true
  | t :: ts => isClosed t && isClosedList ts
end

/-- Strip outer optional wrappers (`capabilities.rs` (`ref_issue`)). -/
def unwrapOptional : Ty → Ty
  | .int => .int
  | .float => .float
  | .bool => .bool
  | .char => .char
  | .str => .str
  | .decimal => .decimal
  | .unit => .unit
  | .range => .range
  | .arena => .arena
  | .cause => .cause
  | .resource => .resource
  | .list t => .list t
  | .map tree k v => .map tree k v
  | .opt t _ => unwrapOptional t
  | .record fields => .record fields
  | .ref t => .ref t
  | .mutRef t => .mutRef t
  | .ptr t => .ptr t
  | .mutPtr t => .mutPtr t
  | .span t => .span t
  | .mutSpan t => .mutSpan t
  | .fnTy nc params ret => .fnTy nc params ret
  | .cell => .cell
  | .addr => .addr
  | .var id => .var id

mutual
def isRefHead : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list _ => false
  | .map _ _ _ => false
  | .opt _ _ => false
  | .record _ => false
  | .ref _ => true
  | .mutRef _ => true
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => false
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Whether a value moves whole instead of being copied on read (`cells.rs` (`moves_whole`)). -/
def movesWhole : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => true
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list _ => true
  | .map _ _ _ => true
  | .opt t faults => movesWhole t || movesWholeList faults
  | .record _ => true
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => true
  | .mutPtr _ => true
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy nc _ _ => !nc
  | .cell => true
  | .addr => false
  | .var _ => true

def movesWholeList : List Ty → Bool
  | [] => false
  | t :: ts => movesWhole t || movesWholeList ts
end

mutual
/-- Whether a reference appears in the type or a function return (`cells.rs` (`holds_ref`)). -/
def holdsRef : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list t => holdsRef t
  | .map _ k v => holdsRef k || holdsRef v
  | .opt t faults => holdsRef t || holdsRefList faults
  | .record fields => fields.any isRefHead
  | .ref _ => true
  | .mutRef _ => true
  | .ptr t => holdsRef t
  | .mutPtr t => holdsRef t
  | .span t => holdsRef t
  | .mutSpan t => holdsRef t
  | .fnTy _ _ ret => holdsRef ret
  | .cell => false
  | .addr => false
  | .var _ => false

def holdsRefList : List Ty → Bool
  | [] => false
  | t :: ts => holdsRef t || holdsRefList ts
end

mutual
/-- Whether a raw pointer appears in the type or a function return (`cells.rs` (`holds_ptr`)). -/
def holdsPtr : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list t => holdsPtr t
  | .map _ k v => holdsPtr k || holdsPtr v
  | .opt t faults => holdsPtr t || holdsPtrList faults
  | .record _ => false
  | .ref t => holdsPtr t
  | .mutRef t => holdsPtr t
  | .ptr _ => true
  | .mutPtr _ => true
  | .span t => holdsPtr t
  | .mutSpan t => holdsPtr t
  | .fnTy _ _ ret => holdsPtr ret
  | .cell => false
  | .addr => false
  | .var _ => false

def holdsPtrList : List Ty → Bool
  | [] => false
  | t :: ts => holdsPtr t || holdsPtrList ts
end

mutual
/-- Whether a `Cell` owner appears anywhere in the type (`cells.rs` (`holds_cell`)). -/
def holdsCell : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list t => holdsCell t
  | .map _ k v => holdsCell k || holdsCell v
  | .opt t faults => holdsCell t || holdsCellList faults
  | .record _ => false
  | .ref t => holdsCell t
  | .mutRef t => holdsCell t
  | .ptr t => holdsCell t
  | .mutPtr t => holdsCell t
  | .span t => holdsCell t
  | .mutSpan t => holdsCell t
  | .fnTy _ params ret => holdsCellList params || holdsCell ret
  | .cell => true
  | .addr => false
  | .var _ => false

def holdsCellList : List Ty → Bool
  | [] => false
  | t :: ts => holdsCell t || holdsCellList ts
end

mutual
/-- Whether a function value is reachable outside arena views (`capabilities.rs` (`holds_fn`)). -/
def holdsFn : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list t => holdsFn t
  | .map _ k v => holdsFn k || holdsFn v
  | .opt t faults => holdsFn t || holdsFnList faults
  | .record fields => holdsFnList fields
  | .ref t => holdsFn t
  | .mutRef t => holdsFn t
  | .ptr t => holdsFn t
  | .mutPtr t => holdsFn t
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => true
  | .cell => false
  | .addr => false
  | .var _ => false

def holdsFnList : List Ty → Bool
  | [] => false
  | t :: ts => holdsFn t || holdsFnList ts
end

/-- Whether a concrete type has ordering (`crates/fortis-graph/src/ty.rs` (`is_ordered`)). -/
def isOrdered : Ty → Bool
  | .int => true
  | .float => true
  | .bool => false
  | .char => true
  | .str => true
  | .decimal => true
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list _ => false
  | .map _ _ _ => false
  | .opt _ _ => false
  | .record _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => false
  | .cell => false
  | .addr => false
  | .var _ => false

mutual
/-- Equality capability (`capabilities.rs` (`equatable`)). -/
def isEquatable (env : Nat → Caps) : Ty → Bool
  | .int => true
  | .float => true
  | .bool => true
  | .char => true
  | .str => true
  | .decimal => true
  | .unit => false
  | .range => true
  | .arena => false
  | .cause => false
  | .resource => true
  | .list t => isEquatable env t
  | .map _ k v => isEquatable env k && isEquatable env v
  | .opt t faults => isEquatable env t && isEquatableList env faults
  | .record fields => isEquatableList env fields
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => true
  | .mutSpan _ => true
  | .fnTy _ _ _ => false
  | .cell => false
  | .addr => true
  | .var id => (env id).has .equatable

def isEquatableList (env : Nat → Caps) : List Ty → Bool
  | [] => true
  | t :: ts => isEquatable env t && isEquatableList env ts
end

mutual
/-- Single-word copy capability (`capabilities.rs` (`copyable`)). -/
def isCopyable (env : Nat → Caps) : Ty → Bool
  | .int => true
  | .float => true
  | .bool => true
  | .char => true
  | .str => false
  | .decimal => true
  | .unit => false
  | .range => true
  | .arena => false
  | .cause => false
  | .resource => true
  | .list _ => false
  | .map _ _ _ => false
  | .opt t faults => isCopyable env t && isCopyableList env faults
  | .record fields => isCopyableList env fields
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy nc _ _ => nc
  | .cell => false
  | .addr => true
  | .var id => (env id).has .copyable

def isCopyableList (env : Nat → Caps) : List Ty → Bool
  | [] => true
  | t :: ts => isCopyable env t && isCopyableList env ts
end

/-- Whether `MutRef<inner>` has a printable container head (`capabilities.rs`). -/
def isMutRefPrintableHead : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list _ => true
  | .map _ _ _ => true
  | .opt _ _ => false
  | .record _ => true
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => false
  | .cell => false
  | .addr => false
  | .var _ => false

mutual
/-- Printable capability (`capabilities.rs` (`printable`)). -/
def isPrintable (env : Nat → Caps) : Ty → Bool
  | .int => true
  | .float => true
  | .bool => true
  | .char => true
  | .str => true
  | .decimal => true
  | .unit => false
  | .range => true
  | .arena => false
  | .cause => true
  | .resource => true
  | .list t => isPrintable env t
  | .map _ k v => isPrintable env k && isPrintable env v
  | .opt _ _ => false
  | .record fields => isPrintableList env fields
  | .ref t => isPrintable env t
  | .mutRef t => isMutRefPrintableHead t && isPrintable env t
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => true
  | .cell => false
  | .addr => true
  | .var id => (env id).has .printable

def isPrintableList (env : Nat → Caps) : List Ty → Bool
  | [] => true
  | t :: ts => isPrintable env t && isPrintableList env ts
end

/-- Capability check before or after `<T>` substitution (`capabilities.rs` (`has_capability`)). -/
def hasCapability (ty : Ty) (cap : Capability) (env : Nat → Caps) : Bool :=
  match cap with
  | .ordered =>
    match ty with
    | .int => isOrdered .int
    | .float => isOrdered .float
    | .bool => isOrdered .bool
    | .char => isOrdered .char
    | .str => isOrdered .str
    | .decimal => isOrdered .decimal
    | .unit => isOrdered .unit
    | .range => isOrdered .range
    | .arena => isOrdered .arena
    | .cause => isOrdered .cause
    | .resource => isOrdered .resource
    | .list t => isOrdered (.list t)
    | .map tree k v => isOrdered (.map tree k v)
    | .opt _ _ | .record _ => false
    | .ref t => isOrdered (.ref t)
    | .mutRef t => isOrdered (.mutRef t)
    | .ptr t => isOrdered (.ptr t)
    | .mutPtr t => isOrdered (.mutPtr t)
    | .span t => isOrdered (.span t)
    | .mutSpan t => isOrdered (.mutSpan t)
    | .fnTy _ _ _ => false
    | .cell => isOrdered .cell
    | .addr => isOrdered .addr
    | .var id => (env id).has .ordered
  | .equatable => isEquatable env ty
  | .copyable => isCopyable env ty
  | .printable => isPrintable env ty

end Ty

/-- Why `Ref<T>` or `MutRef<T>` is rejected (`capabilities.rs`). -/
inductive RefIssue where
  | function
  | kept
  | pointer
  | cellOwner
  | copied
  deriving DecidableEq, Repr, BEq

def isFnHead : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => false
  | .range => false
  | .arena => false
  | .cause => false
  | .resource => false
  | .list _ => false
  | .map _ _ _ => false
  | .opt _ _ => false
  | .record _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ _ => true
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Check whether the inner type `ty` of `Ref<ty>` / `MutRef<ty>` is rejected
(`capabilities.rs`). -/
def refIssue (ty : Ty) : Option RefIssue :=
  if isFnHead ty.unwrapOptional then some .function
  else if ty.holdsRef then some .kept
  else if ty.holdsPtr then some .pointer
  else if ty.holdsCell then some .cellOwner
  else if !ty.movesWhole then some .copied
  else none

private def isPtrForbiddenLeaf : Ty → Bool
  | .int => false
  | .float => false
  | .bool => false
  | .char => false
  | .str => false
  | .decimal => false
  | .unit => true
  | .range => true
  | .arena => true
  | .cause => true
  | .resource => true
  | .list _ => false
  | .map _ _ _ => false
  | .opt _ _ => false
  | .record _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => true
  | .mutSpan _ => true
  | .fnTy _ _ _ => false
  | .cell => false
  | .addr => true
  | .var _ => false

/-- Whether `*ty` / `*mut ty` is allowed (`ptr_issue(ty).is_none()`,
`capabilities.rs` (`ref_issue`, `ptr_issue`)). -/
def ptrAllowed (ty : Ty) : Bool :=
  !isFnHead ty.unwrapOptional
    && !ty.holdsRef
    && !ty.holdsPtr
    && !ty.holdsCell
    && !isPtrForbiddenLeaf ty

end Formal.Capabilities
