/-!
Specification of contracts and effect masks, mirroring:
- `crates/fortis-check/src/contracts.rs`
- `crates/fortis-graph/src/contracts.rs` (`CONTRACT_WORDS`, `OBSERVABLE`,
  `WRITE`, `EffectMask`, `forbidden`, `contract_forbids`, `EffectParamId`)

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Contracts

-- Sparse matches in this toolchain use the standard library bitwise operators.
set_option backward.match.sparseCases false

/-- Effect mask: bits 0..19 are `OBSERVABLE` in exact Rust order, bit 20 is `WRITE`. -/
abbrev EffectMask := BitVec 21

namespace EffectMask

def empty : EffectMask := 0#21

def allObservable : EffectMask := BitVec.ofNat 21 ((1 <<< 20) - 1)

def all : EffectMask := BitVec.ofNat 21 ((1 <<< 21) - 1)

def bit (index : Nat) : EffectMask := BitVec.ofNat 21 (1 <<< index)

/-- Read a binary digit by repeated division. -/
def readBit : Nat → Nat → Bool
  | 0, n => decide (n % 2 = 1)
  | i + 1, n => readBit i (n / 2)

def getBit (mask : EffectMask) (i : Nat) : Bool :=
  readBit i mask.toNat

/-- Combine two fixed-width masks from the least significant bit up. -/
def zipBits (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | width + 1, a, b =>
    (f (readBit 0 a) (readBit 0 b)).toNat + 2 * zipBits f width (a / 2) (b / 2)

def union (a b : EffectMask) : EffectMask :=
  BitVec.ofNat 21 (zipBits (· || ·) 21 a.toNat b.toNat)

def intersect (a b : EffectMask) : EffectMask :=
  BitVec.ofNat 21 (zipBits (· && ·) 21 a.toNat b.toNat)

def contains (a b : EffectMask) : Bool := decide (intersect a b = b)

def without (a b : EffectMask) : EffectMask :=
  BitVec.ofNat 21 (zipBits (fun a b => a && !b) 21 a.toNat b.toNat)

def isEmpty (a : EffectMask) : Bool := decide (a = 0#21)

/-- Bitwise inclusion as a proposition. -/
def Subset (a b : EffectMask) : Prop := intersect a b = a

instance (a b : EffectMask) : Decidable (Subset a b) :=
  inferInstanceAs (Decidable (intersect a b = a))

end EffectMask

/-- Exact `OBSERVABLE` catalog (20 entries, indices 0..19). -/
def observableWords : List String :=
  [ "alloc", "panic", "fs", "net", "env", "proc", "signal", "hw",
    "asm", "ffi", "irq", "conc", "block", "wait", "time", "crypto",
    "rand", "nondet", "unsafe", "io" ]

def writeWord : String := "write"

def writeBitIndex : Nat := 20

def writeBit : EffectMask := EffectMask.bit writeBitIndex

def sameWord (a b : String) : Bool := @decide (a = b) (String.decEq a b)

def listIndexOf (xs : List String) (s : String) : Option Nat :=
  let rec go : List String → Nat → Option Nat
    | [], _ => none
    | x :: rest, i => if sameWord x s then some i else go rest (i + 1)
  go xs 0

def effectBitIndex (name : String) : Option Nat :=
  match listIndexOf observableWords name with
  | some i => some i
  | none => if sameWord name writeWord then some writeBitIndex else none

def effectBit (name : String) : Option EffectMask :=
  (effectBitIndex name).map EffectMask.bit

def isEffectWord (name : String) : Bool :=
  (listIndexOf observableWords name).isSome

/-- Exact `CONTRACT_WORDS` order (7 entries, indices 0..6). -/
inductive ContractWord where
  | no_alloc
  | pure
  | stateless
  | idempotent
  | thread_safe
  | parallel
  | reentrant
  deriving Repr, Inhabited

namespace ContractWord

def index : ContractWord → Nat
  | .no_alloc => 0
  | .pure => 1
  | .stateless => 2
  | .idempotent => 3
  | .thread_safe => 4
  | .parallel => 5
  | .reentrant => 6

instance : DecidableEq ContractWord := fun a b =>
  if h : a.index = b.index then
    isTrue (by cases a <;> cases b <;> simp [index] at h ⊢)
  else
    isFalse (fun same => h (congrArg index same))

def name : ContractWord → String
  | .no_alloc => "no_alloc"
  | .pure => "pure"
  | .stateless => "stateless"
  | .idempotent => "idempotent"
  | .thread_safe => "thread_safe"
  | .parallel => "parallel"
  | .reentrant => "reentrant"

def all : List ContractWord :=
  [ .no_alloc, .pure, .stateless, .idempotent, .thread_safe, .parallel, .reentrant ]

def ofString? : String → Option ContractWord
  | "no_alloc" => some .no_alloc
  | "pure" => some .pure
  | "stateless" => some .stateless
  | "idempotent" => some .idempotent
  | "thread_safe" => some .thread_safe
  | "parallel" => some .parallel
  | "reentrant" => some .reentrant
  | _ => none

end ContractWord

def isContractWordName (name : String) : Bool :=
  sameWord name "no_capture" || (ContractWord.ofString? name).isSome

/-- Add descendants once their parent bit is present. The four parent bits
are visited in topological order. The direct allocation and panic edges from
`asm` and `hw` are covered by the path through `ffi`. -/
def addWhen (m : EffectMask) (parent : Nat) (children : EffectMask) : EffectMask :=
  m.union (if m.getBit parent then children else 0#21)

def widenStep (m : EffectMask) : EffectMask :=
  let m := addWhen m 8 (EffectMask.bit 7)
  let m := addWhen m 7 (EffectMask.bit 9)
  let m := addWhen m 9 ((EffectMask.bit 19).union ((EffectMask.bit 0).union (EffectMask.bit 1)))
  addWhen m 19 ((EffectMask.bit 2).union (EffectMask.bit 3))

/-- Run five bounded passes over the four parent bits in `WIDER`. -/
def widen (m : EffectMask) : EffectMask :=
  widenStep (widenStep (widenStep (widenStep (widenStep m))))
/-- `READS` table from `crates/fortis-graph/src/contracts.rs`. -/
def readsWords : List String :=
  [ "fs", "net", "env", "time", "rand", "nondet", "conc",
    "unsafe", "ffi", "asm", "hw", "irq", "block" ]

/-- `WRITES` table from `crates/fortis-graph/src/contracts.rs`. -/
def writesWords : List String :=
  [ "fs", "net", "env", "time", "rand", "nondet", "conc",
    "unsafe", "ffi", "asm", "hw", "irq", "block", "io", "panic", "write" ]

/-- `FORBIDS` table from `crates/fortis-graph/src/contracts.rs`. -/
def forbidsList : ContractWord → List String
  | .no_alloc => ["alloc"]
  | .pure => []  -- handled specially in `forbidden`
  | .stateless => readsWords
  | .idempotent => writesWords
  | .thread_safe => ["unsafe", "ffi", "asm", "hw", "irq", "block"]
  | .parallel => writesWords
  | .reentrant => ["conc", "unsafe", "ffi", "asm", "hw", "irq", "block"]

/-- Exact `forbidden` predicate from `crates/fortis-graph/src/contracts.rs`. -/
def forbidden (word : ContractWord) (fact : String) : Bool :=
  if sameWord fact "panic" then false
  else
    match word with
    | .pure => true
    | w => (forbidsList w).any (fun word => sameWord word fact)

/-- Exact `contract_forbids` mask computation from `crates/fortis-graph/src/contracts.rs`. -/
def contractForbids (word : ContractWord) : EffectMask :=
  let obs := observableWords ++ [writeWord]
  obs.foldl (fun acc fact =>
    if forbidden word fact then
      match effectBit fact with
      | some b => acc.union b
      | none => acc
    else acc) EffectMask.empty

/-- Parameter identity `(file, start, index)` matching `crates/fortis-graph/src/contracts.rs`. -/
structure EffectParamId where
  file : Nat
  start : Nat
  index : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

namespace EffectParamId

def lt (a b : EffectParamId) : Bool :=
  if a.file != b.file then a.file < b.file
  else if a.start != b.start then a.start < b.start
  else a.index < b.index

def insertSorted (x : EffectParamId) : List EffectParamId → List EffectParamId
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if lt x y then x :: y :: rest
    else y :: insertSorted x rest

def unionSorted (a b : List EffectParamId) : List EffectParamId :=
  b.foldl (fun acc x => insertSorted x acc) a

def isSubset (a b : List EffectParamId) : Bool :=
  a.all (fun x => b.any (fun y => decide (x = y)))

end EffectParamId

abbrev EffectScope := List (String × EffectParamId)
structure EffectSet where
  mask : EffectMask := EffectMask.empty
  vars : List EffectParamId := []
  settled : Bool := false
  deriving DecidableEq, Repr

namespace EffectSet

def union (a b : EffectSet) : EffectSet :=
  ⟨a.mask.union b.mask, EffectParamId.unionSorted a.vars b.vars, a.settled && b.settled⟩

def contains (a b : EffectSet) : Bool :=
  a.mask.contains b.mask && EffectParamId.isSubset b.vars a.vars

def rawBoundary (s : EffectSet) : EffectMask :=
  if s.settled then s.mask else widen s.mask

end EffectSet

abbrev EffectSubst := EffectParamId → Option EffectSet

structure ContractSpec where
  explicitWords : List ContractWord := []
  noCapture : Bool := false
  trace : Option EffectSet := none
  deriving DecidableEq, Repr

namespace ContractSpec

def mask (s : ContractSpec) : EffectMask :=
  s.explicitWords.foldr (fun word acc => (contractForbids word).union acc) EffectMask.empty

def explicit (s : ContractSpec) (word : ContractWord) : Bool :=
  s.explicitWords.any (fun other => decide (word = other))

def hasWord (s : ContractSpec) : ContractWord → Bool
  | .no_alloc => s.explicit .no_alloc || s.explicit .pure
  | .thread_safe => s.explicit .thread_safe || s.explicit .parallel
  | other => s.explicit other

def has (s : ContractSpec) (word : String) : Bool :=
  if sameWord word "no_capture" then s.noCapture
  else (ContractWord.ofString? word).any s.hasWord

def add (s : ContractSpec) (name : String) : ContractSpec :=
  if sameWord name "no_capture" then { s with noCapture := true }
  else
    match ContractWord.ofString? name with
    | some word =>
      { s with explicitWords := ContractWord.all.filter (fun w => decide (w = word) || s.explicit w) }
    | none => s

def fromWords (words : List String) : ContractSpec :=
  words.foldl add {}

def fromEffectsStep (scope : EffectScope) :
    ContractSpec × EffectSet × Bool → String → ContractSpec × EffectSet × Bool
  | (spec, trace, seen), name =>
    if isEffectWord name then
      (spec, { trace with mask := trace.mask.union ((effectBit name).getD EffectMask.empty) }, true)
    else if isContractWordName name then
      (spec.add name, trace, seen)
    else
      match scope.find? (fun entry => sameWord entry.1 name) with
      | some (_, id) => (spec, { trace with vars := id.insertSorted trace.vars }, true)
      | none => (spec, trace, seen)

def fromEffects (effects : Option (List String)) (scope : EffectScope) : ContractSpec :=
  match effects with
  | none => {}
  | some names =>
    let (spec, trace, seen) := names.foldl (fromEffectsStep scope)
      (({} : ContractSpec), ({} : EffectSet), false)
    if names.isEmpty || seen then
      { spec with trace := some { trace with mask := trace.mask.without spec.mask } }
    else spec

def boundary (s : ContractSpec) : EffectSet :=
  match s.trace with
  | none => { mask := EffectMask.all.without s.mask }
  | some trace =>
    let writable := if trace.vars.isEmpty && !trace.settled then writeBit else EffectMask.empty
    { trace with mask := (trace.rawBoundary.union writable).without s.mask }

def substitutedStep (subst : EffectSubst) :
    EffectMask × List EffectParamId × Bool → EffectParamId →
      EffectMask × List EffectParamId × Bool
  | (mask, vars, replaced), id =>
    match subst id with
    | none => (mask, id.insertSorted vars, replaced)
    | some piece => (mask.union piece.mask, EffectParamId.unionSorted vars piece.vars, true)

def substituted (s : ContractSpec) (subst : EffectSubst) : ContractSpec :=
  match s.trace with
  | none => s
  | some trace =>
    let (mask, vars, replaced) := trace.vars.foldl (substitutedStep subst)
      (trace.rawBoundary, [], false)
    if replaced then
      { s with trace := some ⟨mask.without s.mask, vars, true⟩ }
    else s

def words (s : ContractSpec) : List String :=
  let firstWord := if s.explicit .idempotent then ["idempotent"] else []
  let middle :=
    (if s.explicit .no_alloc then ["no_alloc"] else []) ++
    (if s.noCapture then ["no_capture"] else [])
  let suffix : List ContractWord := [.parallel, .pure, .reentrant, .stateless, .thread_safe]
  firstWord ++ middle ++ (suffix.filter s.explicit).map ContractWord.name

def permits (s : ContractSpec) (effect : String) : Bool :=
  (effectBit effect).any (fun bit => s.boundary.mask.contains bit)

def forbids (s : ContractSpec) (effect : String) : Bool :=
  (effectBit effect).any (fun bit => s.mask.contains bit)

def requiresWords (want actual : ContractSpec) : Bool :=
  ContractWord.all.all (fun word => !want.hasWord word || actual.hasWord word) &&
    (!want.noCapture || actual.noCapture)

def accepts (want actual : ContractSpec) : Bool :=
  want.requiresWords actual &&
    match want.trace, actual.trace with
    | none, _ => true
    | some a, none => !a.vars.isEmpty || want.boundary.contains actual.boundary
    | some a, some b =>
      if a.vars.isEmpty then b.vars.isEmpty && want.boundary.contains actual.boundary
      else EffectParamId.isSubset b.vars a.vars

def common (a b : ContractSpec) : ContractSpec :=
  { explicitWords := ContractWord.all.filter (fun word =>
      (a.explicit word || b.explicit word) && a.hasWord word && b.hasWord word)
    noCapture := a.noCapture && b.noCapture
    trace := match a.trace, b.trace with
      | some ta, some tb =>
          let merged := ta.union tb
          some (if a.boundary.mask.contains writeBit ||
                  b.boundary.mask.contains writeBit then
                { merged with mask := merged.mask.union writeBit }
              else merged)
      | _, _ => none }

def Valid (s : ContractSpec) : Prop :=
  ∀ trace, s.trace = some trace →
    trace.vars.Pairwise (fun a b => a.lt b = true) ∧ (trace.mask.intersect s.mask) = 0#21

def hasNoVars (s : ContractSpec) : Prop :=
  ∀ trace, s.trace = some trace → trace.vars = []

end ContractSpec
end Formal.Contracts
