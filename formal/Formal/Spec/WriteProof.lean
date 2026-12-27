/-!
Specification of interprocedural external-write analysis and scenario invariant
lifetime checking, mirroring:
- `crates/fortis-check/src/write_analysis.rs`
- `crates/fortis-check/src/proof_lifetimes.rs`

Abstraction boundary: AST expression/statement walking (which statements,
field defaults, `for` loops, `capture(...)` lists, and callbacks produce direct
writes, call edges, and invariant references) is verified by `fortis-check`
tests; this module models the pure monotone fixpoint over call-graph write
summaries (including S7 fail-closed unknown bindings and local owned writes)
and lexical scope enclosure for scenario invariants.

No imports. Total, pure definitions only.
-/

namespace Formal.WriteProof

/-! ## Interprocedural external-write analysis (`write_analysis.rs`) -/

inductive Origin where
  | owned (bindingId : Nat)
  | borrowedParam (idx : Nat)
  | borrowedReceiver
  | unknownExternal
  deriving DecidableEq, Repr, BEq, Inhabited

def Origin.isExternal : Origin → Bool
  | .owned _ => false
  | .borrowedParam _ => true
  | .borrowedReceiver => true
  | .unknownExternal => true

abbrev OriginSet := List Origin

/-- Insert a parameter index into a deduplicated list. -/
def insertNat : List Nat → Nat → List Nat
  | [], n => [n]
  | h :: t, n => if h = n then h :: t else h :: insertNat t n

def memNat (xs : List Nat) (n : Nat) : Bool :=
  xs.any (fun x => decide (x = n))

def unionNat (a b : List Nat) : List Nat :=
  b.foldl insertNat a

structure WriteSummary where
  writtenParams : List Nat
  writesReceiver : Bool
  unknownExternal : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

def WriteSummary.empty : WriteSummary :=
  { writtenParams := [], writesReceiver := false, unknownExternal := false }

def WriteSummary.join (a b : WriteSummary) : WriteSummary :=
  { writtenParams := unionNat a.writtenParams b.writtenParams,
    writesReceiver := a.writesReceiver || b.writesReceiver,
    unknownExternal := a.unknownExternal || b.unknownExternal }

/-- Partial order on write summaries (`a ≤ b` iff every write in `a` is in `b`). -/
def WriteSummary.le (a b : WriteSummary) : Prop :=
  (∀ i, i ∈ a.writtenParams → i ∈ b.writtenParams) ∧
  (a.writesReceiver = true → b.writesReceiver = true) ∧
  (a.unknownExternal = true → b.unknownExternal = true)

/-- S7 fail-closed rule: an unknown binding defaults to `unknownExternal`. -/
def originOrUnknown (known : Option OriginSet) : OriginSet :=
  match known with
  | some os => os
  | none => [.unknownExternal]

/-- Record a direct write into a set of origins. Local `owned` writes have no
external effect; borrowed params, receivers, and unknown origins do. -/
def recordWriteOrigins (s : WriteSummary) (origins : OriginSet) : WriteSummary :=
  origins.foldl (fun acc o =>
    match o with
    | .owned _ => acc
    | .borrowedParam i => { acc with writtenParams := insertNat acc.writtenParams i }
    | .borrowedReceiver => { acc with writesReceiver := true }
    | .unknownExternal => { acc with unknownExternal := true }) s

/-- A call site inside a function body: target callee index (or `none` for an
unknown external boundary call), optional receiver origins, and argument origins. -/
structure CallSite where
  callee : Option Nat
  recvOrigins : Option OriginSet
  argOrigins : List OriginSet
  deriving DecidableEq, Repr, BEq, Inhabited

structure FnBody where
  direct : WriteSummary
  calls : List CallSite
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Total list lookup without `List.getD` (which pulls `Classical.choice` in Lean 4.37). -/
def listGetD {α : Type} (xs : List α) (idx : Nat) (d : α) : α :=
  match xs, idx with
  | [], _ => d
  | h :: _, 0 => h
  | _ :: t, n + 1 => listGetD t n d

/-- Apply one call site's callee summary to the caller's summary.
An unknown external call (`callee = none`) conservatively sets `unknownExternal`
(fail-closed). -/
def applyCall (summaries : List WriteSummary) (acc : WriteSummary) (c : CallSite) :
    WriteSummary :=
  match c.callee with
  | none => { acc with unknownExternal := true }
  | some cid =>
      let calleeSum := listGetD summaries cid WriteSummary.empty
      let acc1 := calleeSum.writtenParams.foldl (fun s pIdx =>
        recordWriteOrigins s (listGetD c.argOrigins pIdx [])) acc
      let acc2 :=
        if calleeSum.writesReceiver then
          match c.recvOrigins with
          | some os => recordWriteOrigins acc1 os
          | none => acc1
        else acc1
      if calleeSum.unknownExternal then
        { acc2 with unknownExternal := true }
      else acc2

/-- One monotone propagation pass for a single function body. -/
def propagateOne (summaries : List WriteSummary) (cur : WriteSummary) (b : FnBody) :
    WriteSummary :=
  let base := WriteSummary.join cur b.direct
  b.calls.foldl (applyCall summaries) base

/-- One propagation step across all bodies in the call graph. -/
def propagateStep (bodies : List FnBody) (summaries : List WriteSummary) :
    List WriteSummary :=
  (bodies.zip summaries).map (fun (b, cur) => propagateOne summaries cur b)

/-- Fuel-bounded fixpoint iteration over call-graph write summaries. -/
def propagateFuel (bodies : List FnBody) : Nat → List WriteSummary → List WriteSummary
  | 0, summaries => summaries
  | fuel + 1, summaries =>
      let next := propagateStep bodies summaries
      if next = summaries then summaries
      else propagateFuel bodies fuel next

/-- Whether a `pure` / `idempotent` / `parallel` contract allows the summary:
no unknown external write, no receiver write, and no mutated `MutRef` parameter. -/
def pureAllows (s : WriteSummary) (paramIsMutRef : Nat → Bool) : Bool :=
  !s.unknownExternal && !s.writesReceiver &&
    s.writtenParams.all (fun i => !paramIsMutRef i)

/-! ## Conditional writes through `(E)` and the R1 signature boundary -/

/-- Bit 20 (`1 <<< 20 = 1048576`) of a contract boundary mask marks `write`,
matching `Formal.Contracts.writeBit` (`Spec/Contracts.lean:71`). -/
def writeBit : Nat := 1 <<< 20

/-- A conditional write demand from an open contract parameter `(E)`. -/
structure ConditionalDemand where
  param : Nat
  mayWrite : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Call-site substitution: an effect parameter maps to its boundary mask. -/
abbrev EffectSubst := Nat → Option Nat

/-- Whether bit 20 (`write`) is set in a 21-bit contract boundary mask. -/
def hasWrite (mask : Nat) : Bool :=
  decide ((mask / writeBit) % 2 = 1)

/-- Discharge one conditional demand. An unresolved parameter or a permitted
`writeBit` conservatively marks the caller summary as writing externally. -/
def dischargeDemand (subst : EffectSubst) (acc : WriteSummary) (d : ConditionalDemand) :
    WriteSummary :=
  if !d.mayWrite then acc
  else
    match subst d.param with
    | some mask => if hasWrite mask then { acc with unknownExternal := true } else acc
    | none => { acc with unknownExternal := true }

/-- Declared function signature: the sole input to a foreign call's write summary (R1). -/
structure Signature where
  writtenParams : List Nat := []
  writesReceiver : Bool := false
  unknownExternal : Bool := false
  demands : List ConditionalDemand := []
  deriving DecidableEq, Repr, BEq, Inhabited

def Signature.unknown : Signature :=
  { unknownExternal := true }

/-- R1: derive a foreign callee's `WriteSummary` solely from its declared
signature and the call-site substitution. A missing signature fails closed. -/
def summaryOfSignature (sigs : List Signature) (callee : Nat) (subst : EffectSubst) :
    WriteSummary :=
  let sig := listGetD sigs callee Signature.unknown
  let base : WriteSummary :=
    { writtenParams := sig.writtenParams
      writesReceiver := sig.writesReceiver
      unknownExternal := sig.unknownExternal }
  sig.demands.foldl (dischargeDemand subst) base

/-- Origins as a foreign signature sees them: a place known only as locally owned
is not proven to stay with its owner, so it counts as unknown external state. -/
def boundaryOrigins (os : OriginSet) : OriginSet :=
  if os.any Origin.isExternal then os else [.unknownExternal]

/-- Apply a foreign call site through `applyCall` using only `summaryOfSignature`. -/
def applyForeignCall (sigs : List Signature) (subst : EffectSubst)
    (acc : WriteSummary) (c : CallSite) : WriteSummary :=
  match c.callee with
  | none => { acc with unknownExternal := true }
  | some cid =>
      let foreignSum := summaryOfSignature sigs cid subst
      applyCall [foreignSum] acc
        { callee := some 0
          recvOrigins := c.recvOrigins.map boundaryOrigins
          argOrigins := c.argOrigins.map boundaryOrigins }

/-- Module-boundary call application: foreign calls consult `sigs` (R1 opaque
boundary), while intra-module calls consult `localSummaries`. -/
def applyCallWithBoundary (isForeign : Bool) (localSummaries : List WriteSummary)
    (sigs : List Signature) (subst : EffectSubst)
    (acc : WriteSummary) (c : CallSite) : WriteSummary :=
  if isForeign then applyForeignCall sigs subst acc c
  else applyCall localSummaries acc c

/-! ## Scenario invariant lifetimes (`proof_lifetimes.rs`) -/

/-- Lexical scope parent table: `parent[s] = some p` means scope `s` is nested
directly inside scope `p`. -/
structure ScopeTree where
  parent : Array (Option Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Well-formedness: every parent index is strictly smaller than its child
(acyclic lexical nesting). -/
def ScopeWF (t : ScopeTree) : Prop :=
  ∀ s : Nat, s < t.parent.size → ∀ p : Nat, t.parent[s]? = some (some p) → p < s

def parentOf (t : ScopeTree) (s : Nat) : Option Nat :=
  match t.parent[s]? with
  | some p => p
  | none => none

/-- Fuel-bounded enclosure check: `outer` encloses `inner` iff walking `parentOf`
from `inner` reaches `outer`. Mirrors `Resolution::scope_contains`. -/
def enclosesFuel (t : ScopeTree) : Nat → Nat → Nat → Bool
  | 0, outer, inner => decide (outer = inner)
  | fuel + 1, outer, inner =>
      if outer = inner then true
      else match parentOf t inner with
           | some p => enclosesFuel t fuel outer p
           | none => false

def encloses (t : ScopeTree) (outer inner : Nat) : Bool :=
  enclosesFuel t t.parent.size outer inner

/-- Classification of a name referenced inside a scenario `invariant`:
- `globalConst` / `enumSymbol`: live for the whole program;
- `temporary`: declared inside the invariant condition itself (reborn on each check);
- `lexical s`: declared in lexical scope `s` (must enclose the scenario root). -/
inductive BindingScope where
  | globalConst
  | enumSymbol
  | temporary
  | lexical (scope : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Mirrors `proof_lifetimes.rs:short_lived`: a reference in a scenario invariant
is allowed iff it is global, an enum symbol, temporary to the condition, or
declared in a scope enclosing `rootScope`. -/
def invariantRefAllowed (t : ScopeTree) (rootScope : Nat) : BindingScope → Bool
  | .globalConst => true
  | .enumSymbol => true
  | .temporary => true
  | .lexical s => encloses t s rootScope

def invariantValid (t : ScopeTree) (rootScope : Nat) (refs : List BindingScope) : Bool :=
  refs.all (invariantRefAllowed t rootScope)

end Formal.WriteProof
