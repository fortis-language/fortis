/-!
Specification of type capabilities, structural predicates, and reference/pointer
validity rules, mirroring:
- `crates/fortis-tree/src/lib.rs` (`Capability`, `Caps`)
- `crates/fortis-check/src/ty.rs` (`Ty::is_ordered`, `FnType::substitute`)
- `crates/fortis-check/src/capabilities.rs` (`has_capability`, `equatable`,
  `copyable`, `printable`, `holds_fn`, `ref_issue`, `ptr_issue`)
- `crates/fortis-check/src/lib.rs:15834-15927` (`moves_whole`, `holds_ref`,
  `holds_ptr`, `holds_cell`)

No `import Lean`. Total, pure definitions only; no `Classical.choice`.
-/

namespace Formal.Capabilities

/-- Type parameter capabilities declared in `<T: ...>` (`fortis-tree/src/lib.rs:248`). -/
inductive Capability where
  | ordered
  | equatable
  | copyable
  | printable
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Capability bitset on a type parameter (`fortis-tree/src/lib.rs:289`). -/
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

/-- `ordered` implies `equatable` (`Caps::elaborate`, `fortis-tree/src/lib.rs:303`). -/
def elaborate (c : Caps) : Caps :=
  if c.ordered then { c with equatable := true } else c

/-- Add `cap` and close under `ordered → equatable` (`Caps::with`, `fortis-tree/src/lib.rs:298`). -/
def withCap (c : Caps) (cap : Capability) : Caps :=
  let next :=
    match cap with
    | .ordered => { c with ordered := true }
    | .equatable => { c with equatable := true }
    | .copyable => { c with copyable := true }
    | .printable => { c with printable := true }
  next.elaborate

end Caps

/-- Algebraic model of Fortis types (`fortis-check/src/ty.rs`).
Nominal `Data`/`Enum` tables are omitted; `fnTy` models the `no_capture` flag
and return type relevant to substitution, capability checks, and `holds_*`. -/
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
  | opt (t : Ty)
  | ref (t : Ty)
  | mutRef (t : Ty)
  | ptr (t : Ty)
  | mutPtr (t : Ty)
  | span (t : Ty)
  | mutSpan (t : Ty)
  | fnTy (noCapture : Bool) (ret : Ty)
  | cell
  | addr
  | var (id : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

namespace Ty

/-- Structural substitution for type parameters `<T>` (`ty.rs:235`). -/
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
  | .opt t => .opt (subst env t)
  | .ref t => .ref (subst env t)
  | .mutRef t => .mutRef (subst env t)
  | .ptr t => .ptr (subst env t)
  | .mutPtr t => .mutPtr (subst env t)
  | .span t => .span (subst env t)
  | .mutSpan t => .mutSpan (subst env t)
  | .fnTy nc ret => .fnTy nc (subst env ret)
  | .cell => .cell
  | .addr => .addr
  | .var id => env id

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
  | .opt t => isClosed t
  | .ref t => isClosed t
  | .mutRef t => isClosed t
  | .ptr t => isClosed t
  | .mutPtr t => isClosed t
  | .span t => isClosed t
  | .mutSpan t => isClosed t
  | .fnTy _ ret => isClosed ret
  | .cell => true
  | .addr => true
  | .var _ => false

/-- Strip outer optional wrappers (`capabilities.rs:864`). -/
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
  | .opt t => unwrapOptional t
  | .ref t => .ref t
  | .mutRef t => .mutRef t
  | .ptr t => .ptr t
  | .mutPtr t => .mutPtr t
  | .span t => .span t
  | .mutSpan t => .mutSpan t
  | .fnTy nc ret => .fnTy nc ret
  | .cell => .cell
  | .addr => .addr
  | .var id => .var id

/-- Whether a value moves whole instead of being copied on read (`lib.rs:15834`). -/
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
  | .opt t => movesWhole t
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => true
  | .mutPtr _ => true
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy nc _ => !nc
  | .cell => true
  | .addr => false
  | .var _ => true

/-- Whether a reference appears in the type or a function return (`lib.rs:15865`). -/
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
  | .opt t => holdsRef t
  | .ref _ => true
  | .mutRef _ => true
  | .ptr t => holdsRef t
  | .mutPtr t => holdsRef t
  | .span t => holdsRef t
  | .mutSpan t => holdsRef t
  | .fnTy _ ret => holdsRef ret
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Whether a raw pointer appears in the type or a function return (`lib.rs:15893`). -/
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
  | .opt t => holdsPtr t
  | .ref t => holdsPtr t
  | .mutRef t => holdsPtr t
  | .ptr _ => true
  | .mutPtr _ => true
  | .span t => holdsPtr t
  | .mutSpan t => holdsPtr t
  | .fnTy _ ret => holdsPtr ret
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Whether a `Cell` owner appears anywhere in the type (`lib.rs:15912`). -/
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
  | .opt t => holdsCell t
  | .ref t => holdsCell t
  | .mutRef t => holdsCell t
  | .ptr t => holdsCell t
  | .mutPtr t => holdsCell t
  | .span t => holdsCell t
  | .mutSpan t => holdsCell t
  | .fnTy _ ret => holdsCell ret
  | .cell => true
  | .addr => false
  | .var _ => false

/-- Whether a function value is reachable outside arena views (`capabilities.rs:607`). -/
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
  | .opt t => holdsFn t
  | .ref t => holdsFn t
  | .mutRef t => holdsFn t
  | .ptr t => holdsFn t
  | .mutPtr t => holdsFn t
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ => true
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Whether a concrete type has ordering (`ty.rs:463`). -/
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
  | .opt _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ => false
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Equality capability (`capabilities.rs:229`). -/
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
  | .opt t => isEquatable env t
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => true
  | .mutSpan _ => true
  | .fnTy _ _ => false
  | .cell => false
  | .addr => true
  | .var id => (env id).has .equatable

/-- Single-word copy capability (`capabilities.rs:437`). -/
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
  | .opt t => isCopyable env t
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy nc _ => nc
  | .cell => false
  | .addr => true
  | .var id => (env id).has .copyable

/-- Whether `MutRef<inner>` has a printable container head (`capabilities.rs:498`).
In the nominal-free model, `List` and `Map` represent the allowed container heads. -/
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
  | .opt _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ => false
  | .cell => false
  | .addr => false
  | .var _ => false

/-- Printable capability (`capabilities.rs:475`). -/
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
  | .opt _ => false
  | .ref t => isPrintable env t
  | .mutRef t => isMutRefPrintableHead t && isPrintable env t
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ => true
  | .cell => false
  | .addr => true
  | .var id => (env id).has .printable

/-- Capability check before or after `<T>` substitution (`capabilities.rs:43`). -/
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
    | .opt t => isOrdered (.opt t)
    | .ref t => isOrdered (.ref t)
    | .mutRef t => isOrdered (.mutRef t)
    | .ptr t => isOrdered (.ptr t)
    | .mutPtr t => isOrdered (.mutPtr t)
    | .span t => isOrdered (.span t)
    | .mutSpan t => isOrdered (.mutSpan t)
    | .fnTy nc ret => isOrdered (.fnTy nc ret)
    | .cell => isOrdered .cell
    | .addr => isOrdered .addr
    | .var id => (env id).has .ordered
  | .equatable => isEquatable env ty
  | .copyable => isCopyable env ty
  | .printable => isPrintable env ty

end Ty

/-- Why `Ref<T>` or `MutRef<T>` is rejected (`capabilities.rs:655`).
`RefIssue::Function` is checked separately in Rust before these four cases. -/
inductive RefIssue where
  | kept
  | pointer
  | cellOwner
  | copied
  deriving DecidableEq, Repr, BEq

/-- Check whether the inner type `ty` of `Ref<ty>` / `MutRef<ty>` is rejected
(`capabilities.rs:876-896`, modeled with the four structural `RefIssue` cases). -/
def refIssue (ty : Ty) : Option RefIssue :=
  if ty.holdsRef then some .kept
  else if ty.holdsPtr then some .pointer
  else if ty.holdsCell then some .cellOwner
  else if !ty.movesWhole then some .copied
  else none

private def isFnHead : Ty → Bool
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
  | .opt _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => false
  | .mutSpan _ => false
  | .fnTy _ _ => true
  | .cell => false
  | .addr => false
  | .var _ => false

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
  | .opt _ => false
  | .ref _ => false
  | .mutRef _ => false
  | .ptr _ => false
  | .mutPtr _ => false
  | .span _ => true
  | .mutSpan _ => true
  | .fnTy _ _ => false
  | .cell => false
  | .addr => true
  | .var _ => false

/-- Whether `*ty` / `*mut ty` is allowed (`ptr_issue(ty).is_none()`,
`capabilities.rs:900-931`). -/
def ptrAllowed (ty : Ty) : Bool :=
  !isFnHead ty.unwrapOptional
    && !ty.holdsRef
    && !ty.holdsPtr
    && !ty.holdsCell
    && !isPtrForbiddenLeaf ty

end Formal.Capabilities
