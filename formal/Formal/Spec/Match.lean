/-!
Pattern-matching exhaustiveness and reachability specification mirroring:
- `crates/fortis-check/src/lib.rs` (`match_expr`, `enum_exhaustive`,
  `pattern_text`, duplicate-arm diagnostics `E7001`/`E7002`)
- `crates/fortis-tree/src/lib.rs` (`Pattern::is_irrefutable`)

The coverage decision procedure is a constructive Maranget-style pattern
matrix check over `MatchTy`/`Pat`, with exact treatment of duplicate
`intLit`/`constRef`/`range` arms on infinite types.

Pure, total, constructive definitions only.
-/

set_option backward.match.sparseCases false

namespace Formal.Match

/-- Subject type for pattern matching:
- finite `bool`;
- `enumTy variants`, one list of field types per variant tag;
- `record fields`, a single product constructor;
- `infinite`, integer/constant-ref values. -/
inductive MatchTy where
  | bool
  | enumTy (variants : List (List MatchTy))
  | record (fields : List MatchTy)
  | infinite
  deriving Repr, Inhabited

/-- Abstract value used by the checker. Constant names have distinct representatives. -/
inductive MatchVal where
  | bool (b : Bool)
  | int (n : Int)
  | constRef (k : Nat)
  | variant (tag : Nat) (args : List MatchVal)
  | record (fields : List MatchVal)
  deriving Repr, Inhabited

/-- Pattern syntax mirroring the book's patterns. `range lo hi` matches
    `int n` with `lo ≤ n` and (when present) `n < hi`. -/
inductive Pat where
  | wild
  | boolLit (b : Bool)
  | intLit (n : Int)
  | constRef (k : Nat)
  | range (lo : Int) (hi : Option Int)
  | variant (tag : Nat) (args : List Pat)
  | record (fields : List Pat)
  deriving Repr, Inhabited

/-- Constructive `listAt?` (matching `Formal.Layout.listAt?`). -/
def listAt? {α : Type} : List α → Nat → Option α
  | [], 0 => none
  | [], _ + 1 => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listAt? xs i

mutual
  /-- Well-typedness of a value at a subject type. -/
  def hasType : MatchVal → MatchTy → Bool
    | .bool _, .bool => true
    | .bool _, .infinite => false
    | .bool _, .record _ => false
    | .bool _, .enumTy _ => false
    | .int _, .bool => false
    | .int _, .infinite => true
    | .int _, .record _ => false
    | .int _, .enumTy _ => false
    | .constRef _, .bool => false
    | .constRef _, .infinite => true
    | .constRef _, .record _ => false
    | .constRef _, .enumTy _ => false
    | .variant _ _, .bool => false
    | .variant _ _, .infinite => false
    | .variant _ _, .record _ => false
    | .variant tag args, .enumTy variants =>
        match listAt? variants tag with
        | some tys => allHasType args tys
        | none => false
    | .record _, .bool => false
    | .record _, .infinite => false
    | .record _, .enumTy _ => false
    | .record vals, .record tys => allHasType vals tys

  /-- Length-aligned list typing used for record/variant payloads. -/
  def allHasType : List MatchVal → List MatchTy → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | v :: vs, t :: ts => hasType v t && allHasType vs ts
end

mutual
  /-- Deep structural irrefutability: `_` is irrefutable; a record pattern is
      irrefutable iff all its fields are; everything else is refutable. -/
  def isIrrefutable : Pat → Bool
    | .wild => true
    | .boolLit _ => false
    | .intLit _ => false
    | .constRef _ => false
    | .range _ _ => false
    | .variant _ _ => false
    | .record fields => allIrrefutable fields

  /-- Conjunction of `isIrrefutable` over a pattern list. -/
  def allIrrefutable : List Pat → Bool
    | [] => true
    | p :: ps => isIrrefutable p && allIrrefutable ps
end

mutual
  /-- Pattern matching for coverage. Constants are compared by declaration identity. -/
  def symbolicMatchesPat (v : MatchVal) : Pat → Bool
    | .wild => true
    | .boolLit b =>
        match v with
        | .bool b' => decide (b = b')
        | .int _ => false
        | .constRef _ => false
        | .variant _ _ => false
        | .record _ => false
    | .intLit n =>
        match v with
        | .bool _ => false
        | .int n' => decide (n = n')
        | .constRef _ => false
        | .variant _ _ => false
        | .record _ => false
    | .constRef k =>
        match v with
        | .bool _ => false
        | .int _ => false
        | .constRef k' => decide (k = k')
        | .variant _ _ => false
        | .record _ => false
    | .range lo hi =>
        match v with
        | .bool _ => false
        | .int n =>
            decide (lo ≤ n) &&
              match hi with
              | none => true
              | some h => decide (n < h)
        | .constRef _ => false
        | .variant _ _ => false
        | .record _ => false
    | .variant tag args =>
        match v with
        | .bool _ => false
        | .int _ => false
        | .constRef _ => false
        | .variant tag' args' =>
            decide (tag = tag') && symbolicAllMatches args' args
        | .record _ => false
    | .record fields =>
        match v with
        | .bool _ => false
        | .int _ => false
        | .constRef _ => false
        | .variant _ _ => false
        | .record vals => symbolicAllMatches vals fields

  /-- Pointwise matching for coverage. -/
  def symbolicAllMatches : List MatchVal → List Pat → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | v :: vs, p :: ps => symbolicMatchesPat v p && symbolicAllMatches vs ps
end

mutual
  /-- Pattern well-typedness against a subject type (including record/variant
      arity and tag checks). -/
  def patFits (ty : MatchTy) : Pat → Bool
    | .wild => true
    | .boolLit _ =>
        match ty with
        | .bool => true
        | .infinite => false
        | .record _ => false
        | .enumTy _ => false
    | .intLit _ | .constRef _ | .range _ _ =>
        match ty with
        | .bool => false
        | .infinite => true
        | .record _ => false
        | .enumTy _ => false
    | .variant tag args =>
        match ty with
        | .bool => false
        | .infinite => false
        | .record _ => false
        | .enumTy variants =>
            match listAt? variants tag with
            | some tys => allPatFits tys args
            | none => false
    | .record fields =>
        match ty with
        | .bool => false
        | .infinite => false
        | .record tys => allPatFits tys fields
        | .enumTy _ => false

  def allPatFits : List MatchTy → List Pat → Bool
    | [], [] => true
    | [], _ :: _ => false
    | _ :: _, [] => false
    | t :: ts, p :: ps => patFits t p && allPatFits ts ps
end

/-! ## Structural size measure for the coverage matrix -/

mutual
  /-- Number of type nodes, with enum variants and variant lists counted so
      expanding a record/variant strictly decreases the measure. -/
  def MatchTy.size : MatchTy → Nat
    | .bool => 1
    | .infinite => 1
    | .record fields => 1 + tysSize fields
    | .enumTy variants => 1 + variantsSize variants + variants.length

  def tysSize : List MatchTy → Nat
    | [] => 0
    | t :: ts => t.size + tysSize ts

  def variantsSize : List (List MatchTy) → Nat
    | [] => 0
    | v :: vs => tysSize v + variantsSize vs
end

theorem tysSize_append (a b : List MatchTy) :
    tysSize (a ++ b) = tysSize a + tysSize b := by
  induction a with
  | nil => simp [tysSize]
  | cons t ts ih =>
    simp [tysSize, ih, Nat.add_assoc]

theorem listAt?_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : listAt? xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> simp [listAt?] at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp [listAt?] at h
      subst h
      exact List.mem_cons_self
    | succ n =>
      simp [listAt?] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem variantsSize_mem_le (v : List MatchTy) (vs : List (List MatchTy))
    (h : v ∈ vs) : tysSize v ≤ variantsSize vs := by
  induction vs with
  | nil => cases h
  | cons w ws ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hmem
    · simp [variantsSize]
    · have hle := ih hmem
      simp [variantsSize]
      exact Nat.le_trans hle (Nat.le_add_left (variantsSize ws) (tysSize w))

/-- `withIndices xs start` decorates each element with its tag index. -/
def withIndices {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, i => (i, x) :: withIndices xs (i + 1)

/-- Total size of indexed variant lists, used as the termination measure of
    variant enumeration. -/
def pairsSize : List (Nat × List MatchTy) → Nat
  | [] => 0
  | (_, v) :: more => tysSize v + 1 + pairsSize more

theorem pairsSize_withIndices (vs : List (List MatchTy)) (start : Nat) :
    pairsSize (withIndices vs start) = variantsSize vs + vs.length := by
  induction vs generalizing start with
  | nil => rfl
  | cons v vs ih =>
    simp only [withIndices, pairsSize, variantsSize, List.length_cons]
    rw [ih (start + 1)]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem tysSize_lt_enum_of_mem (vfields : List MatchTy)
    (variants : List (List MatchTy)) (h : vfields ∈ variants)
    (rest : List MatchTy) :
    tysSize (vfields ++ rest) < tysSize (MatchTy.enumTy variants :: rest) := by
  rw [tysSize_append]
  have hle := variantsSize_mem_le vfields variants h
  have hpos : 0 < 1 + variants.length := Nat.add_pos_left Nat.zero_lt_one _
  have hlt1 : variantsSize variants < variantsSize variants + (1 + variants.length) :=
    Nat.lt_add_of_pos_right hpos
  have hlt2 : variantsSize variants < 1 + variantsSize variants + variants.length := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlt1
  have hlt3 : tysSize vfields < 1 + variantsSize variants + variants.length :=
    Nat.lt_of_le_of_lt hle hlt2
  have hlt4 := Nat.add_lt_add_right hlt3 (tysSize rest)
  simpa [tysSize, MatchTy.size] using hlt4

/-- `a ≤ b` implies `a < 1 + b`. -/
theorem nat_lt_one_add_of_le {a b : Nat} (h : a ≤ b) : a < 1 + b := by
  have h' : a < b + 1 := Nat.lt_succ_of_le h
  simpa [Nat.add_comm] using h'

/-! ## Matrix coverage (constructive usefulness / exhaustiveness) -/

/-- All-wildcard query patterns for a list of field types. -/
def wilds (tys : List MatchTy) : List Pat :=
  tys.map (fun _ => Pat.wild)

/-- Specialize rows by a concrete value (for bool/int/constRef). -/
def specConcrete (v : MatchVal) (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | p :: ps => if symbolicMatchesPat v p then some ps else none

/-- Specialize rows by a wildcard on an infinite type: only wildcard rows
    match every infinite value. -/
def specWild (rows : List (List Pat)) : List (List Pat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | p :: ps =>
        match p with
        | .wild => some ps
        | .boolLit _ => none
        | .intLit _ => none
        | .constRef _ => none
        | .range _ _ => none
        | .variant _ _ => none
        | .record _ => none

/-- Specialize rows for a record constructor with `fields` field types. -/
def specRecord (rows : List (List Pat)) (fields : List MatchTy) : List (List Pat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | p :: ps =>
        match p with
        | .wild => some (wilds fields ++ ps)
        | .record pats =>
            if pats.length = fields.length then some (pats ++ ps) else none
        | .boolLit _ => none
        | .intLit _ => none
        | .constRef _ => none
        | .range _ _ => none
        | .variant _ _ => none

/-- Specialize rows for enum variant `tag` with `tys` field types. -/
def specVariant (rows : List (List Pat)) (tag : Nat) (tys : List MatchTy) :
    List (List Pat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | p :: ps =>
        match p with
        | .wild => some (wilds tys ++ ps)
        | .variant tag' args =>
            if decide (tag' = tag) && decide (args.length = tys.length) then
              some (args ++ ps)
            else
              none
        | .boolLit _ => none
        | .intLit _ => none
        | .constRef _ => none
        | .range _ _ => none
        | .record _ => none

/-- Is the integer range `lo .. hi` empty under `[lo, hi)` semantics? -/
def rangeEmpty (lo : Int) : Option Int → Bool
  | some h => decide (h ≤ lo)
  | none => false

/-- Does the outer range contain every integer of the inner range? -/
def rangeContains (outerLo : Int) (outerHi : Option Int)
    (innerLo : Int) (innerHi : Option Int) : Bool :=
  decide (outerLo ≤ innerLo) &&
    match outerHi, innerHi with
    | none, _ => true
    | some _, none => false
    | some ho, some hi => decide (hi ≤ ho)

/-- Prior rows whose first pattern covers the entire query range. -/
def rangeCoverRows (lo : Int) (hi : Option Int) (rows : List (List Pat)) :
    List (List Pat) :=
  rows.filterMap fun row =>
    match row with
    | [] => none
    | p :: ps =>
        match p with
        | .wild => some ps
        | .range lo' hi' =>
            if rangeContains lo' hi' lo hi then some ps else none
        | .boolLit _ => none
        | .intLit _ => none
        | .constRef _ => none
        | .variant _ _ => none
        | .record _ => none

mutual
  /-- `coversPatList tys qs rows = true` means: every type-correct tuple of
      values matching query patterns `qs` is matched by at least one row in
      `rows`. -/
  def coversPatList (tys : List MatchTy) (qs : List Pat)
      (rows : List (List Pat)) : Bool :=
    match tys, qs with
    | [], [] => rows.any (fun row => row.isEmpty)
    | [], _ :: _ => false
    | _ :: _, [] => false
    | ty :: rest, q :: qs =>
        match ty with
        | .bool =>
            match q with
            | .wild =>
                coversPatList rest qs (specConcrete (.bool false) rows) &&
                coversPatList rest qs (specConcrete (.bool true) rows)
            | .boolLit b =>
                coversPatList rest qs (specConcrete (.bool b) rows)
            | .intLit _ => true
            | .constRef _ => true
            | .range _ _ => true
            | .variant _ _ => true
            | .record _ => true
        | .record fields =>
            match q with
            | .wild =>
                coversPatList (fields ++ rest) (wilds fields ++ qs)
                  (specRecord rows fields)
            | .record pats =>
                if pats.length = fields.length then
                  coversPatList (fields ++ rest) (pats ++ qs)
                    (specRecord rows fields)
                else
                  true
            | .boolLit _ => true
            | .intLit _ => true
            | .constRef _ => true
            | .range _ _ => true
            | .variant _ _ => true
        | .enumTy variants =>
            match q with
            | .wild =>
                coversVariantList rest qs rows (withIndices variants 0)
            | .variant tag qargs =>
                coversOneVariant rest qs rows tag qargs (withIndices variants 0)
            | .boolLit _ => true
            | .intLit _ => true
            | .constRef _ => true
            | .range _ _ => true
            | .record _ => true
        | .infinite =>
            match q with
            | .wild =>
                coversPatList rest qs (specWild rows)
            | .intLit n =>
                coversPatList rest qs (specConcrete (.int n) rows)
            | .constRef k =>
                coversPatList rest qs (specConcrete (.constRef k) rows)
            | .range lo hi =>
                if rangeEmpty lo hi then
                  true
                else
                  coversPatList rest qs (rangeCoverRows lo hi rows)
            | .boolLit _ => true
            | .variant _ _ => true
            | .record _ => true
    termination_by tysSize tys
    decreasing_by
      all_goals simp_all [tysSize, MatchTy.size, tysSize_append, pairsSize_withIndices,
        Nat.add_comm, Nat.add_left_comm]
      all_goals try exact tysSize_lt_enum_of_mem _ _ (listAt?_mem (by assumption)) _

  /-- Enumerate enum variants `(tag, field types)` and require coverage of every
      variant under a wildcard query. -/
  def coversVariantList (rest : List MatchTy) (qs : List Pat)
      (rows : List (List Pat)) (pairs : List (Nat × List MatchTy)) : Bool :=
    match pairs with
    | [] => true
    | (tag, vfields) :: more =>
        coversPatList (vfields ++ rest) (wilds vfields ++ qs)
          (specVariant rows tag vfields) &&
        coversVariantList rest qs rows more
    termination_by pairsSize pairs + tysSize rest
    decreasing_by
      all_goals simp_all [tysSize_append, pairsSize, Nat.add_comm, Nat.add_left_comm]
      all_goals apply nat_lt_one_add_of_le
      all_goals first
        | exact Nat.le_add_left _ _
        | exact Nat.add_le_add_left (Nat.le_add_right _ _) _

  /-- Cover one enum variant query `(tag, qargs)` by scanning the indexed
      variant list; an absent tag matches no well-typed value (vacuous). -/
  def coversOneVariant (rest : List MatchTy) (qs : List Pat)
      (rows : List (List Pat)) (tag : Nat) (qargs : List Pat)
      (pairs : List (Nat × List MatchTy)) : Bool :=
    match pairs with
    | [] => true
    | (tag', vfields) :: more =>
        if decide (tag' = tag) then
          if qargs.length = vfields.length then
            coversPatList (vfields ++ rest) (qargs ++ qs)
              (specVariant rows tag' vfields)
          else
            true
        else
          coversOneVariant rest qs rows tag qargs more
    termination_by pairsSize pairs + tysSize rest
    decreasing_by
      all_goals simp_all [tysSize_append, pairsSize, Nat.add_comm, Nat.add_left_comm]
      all_goals apply nat_lt_one_add_of_le
      all_goals first
        | exact Nat.le_add_left _ _
        | exact Nat.add_le_add_left (Nat.le_add_right _ _) _
end

/-- A pattern arm is useful against `prior` iff there is a value matching the
    arm that no prior arm matches. -/
def isUseful (ty : MatchTy) (prior : List Pat) (arm : Pat) : Bool :=
  ! coversPatList [ty] [arm] (prior.map (fun p => [p]))

/-- A match is exhaustive iff the wildcard query is not useful. -/
def isExhaustive (ty : MatchTy) (arms : List Pat) : Bool :=
  ! isUseful ty arms .wild

/-- Exact duplicate literal check on infinite types (Bug 1): repeating
    `constRef k`, `intLit n`, or the same `range lo hi` is never reachable. -/
def isExactDupLit (ty : MatchTy) (prior : List Pat) (arm : Pat) : Bool :=
  match ty with
  | .bool => false
  | .record _ => false
  | .enumTy _ => false
  | .infinite =>
      match arm with
      | .wild => false
      | .boolLit _ => false
      | .constRef k =>
          prior.any fun p =>
            match p with
            | .wild => false
            | .boolLit _ => false
            | .intLit _ => false
            | .constRef k' => decide (k = k')
            | .range _ _ => false
            | .variant _ _ => false
            | .record _ => false
      | .intLit n =>
          prior.any fun p =>
            match p with
            | .wild => false
            | .boolLit _ => false
            | .intLit n' => decide (n = n')
            | .constRef _ => false
            | .range _ _ => false
            | .variant _ _ => false
            | .record _ => false
      | .range lo hi =>
          prior.any fun p =>
            match p with
            | .wild => false
            | .boolLit _ => false
            | .intLit _ => false
            | .constRef _ => false
            | .range lo' hi' => decide (lo = lo') && decide (hi = hi')
            | .variant _ _ => false
            | .record _ => false
      | .variant _ _ => false
      | .record _ => false

/-- An arm is reachable if useful and not an exact duplicate literal on an
    infinite type. -/
def armReachable (ty : MatchTy) (prior : List Pat) (arm : Pat) : Bool :=
  isUseful ty prior arm && ! isExactDupLit ty prior arm

/-- First arm index that is unreachable given the preceding arms, if any. -/
def firstUnreachableGo (ty : MatchTy) : List Pat → Nat → List Pat → Option Nat
  | _, _, [] => none
  | prior, i, p :: ps =>
      if armReachable ty prior p then
        firstUnreachableGo ty (prior ++ [p]) (i + 1) ps
      else
        some i

/-- Index of the first unreachable arm, or `none` if every arm is reachable. -/
def firstUnreachableArm (ty : MatchTy) (arms : List Pat) : Option Nat :=
  firstUnreachableGo ty [] 0 arms

/-- Concrete values contain the result of evaluating a constant, independent
of the declaration that supplied it. -/
inductive RuntimeVal where
  | bool (value : Bool)
  | int (value : Int)
  | variant (tag : Nat) (args : List RuntimeVal)
  | record (fields : List RuntimeVal)

mutual
  def RuntimeVal.same : RuntimeVal → RuntimeVal → Bool
    | .bool a, .bool b => decide (a = b)
    | .int a, .int b => decide (a = b)
    | .variant a xs, .variant b ys => decide (a = b) && RuntimeVal.sameFields xs ys
    | .record xs, .record ys => RuntimeVal.sameFields xs ys
    | .bool _, .int _ | .bool _, .variant _ _ | .bool _, .record _ => false
    | .int _, .bool _ | .int _, .variant _ _ | .int _, .record _ => false
    | .variant _ _, .bool _ | .variant _ _, .int _ | .variant _ _, .record _ => false
    | .record _, .bool _ | .record _, .int _ | .record _, .variant _ _ => false

  def RuntimeVal.sameFields : List RuntimeVal → List RuntimeVal → Bool
    | [], [] => true
    | a :: xs, b :: ys => a.same b && sameFields xs ys
    | [], _ :: _ => false
    | _ :: _, [] => false
end

mutual
  def matchesPat (constants : Nat → Option RuntimeVal) (v : RuntimeVal) : Pat → Bool
    | .wild => true
    | .boolLit b => match v with
      | .bool value => decide (b = value)
      | .int _ | .variant _ _ | .record _ => false
    | .intLit n => match v with
      | .int value => decide (n = value)
      | .bool _ | .variant _ _ | .record _ => false
    | .constRef name => (constants name).any v.same
    | .range lo hi => match v with
      | .int value => decide (lo ≤ value) && hi.all (fun h => decide (value < h))
      | .bool _ | .variant _ _ | .record _ => false
    | .variant tag args => match v with
      | .variant actual values => decide (tag = actual) && matchesFields constants values args
      | .bool _ | .int _ | .record _ => false
    | .record fields => match v with
      | .record values => matchesFields constants values fields
      | .bool _ | .int _ | .variant _ _ => false

  def matchesFields (constants : Nat → Option RuntimeVal) : List RuntimeVal → List Pat → Bool
    | [], [] => true
    | v :: vs, p :: ps => matchesPat constants v p && matchesFields constants vs ps
    | [], _ :: _ => false
    | _ :: _, [] => false
end

/-- The named-fault checker covers outer failure atoms independently of the
success layers. A typed success arm starts at its resolved peel depth. -/
structure FallibleSubject where
  layers : Nat
  unitSuccess : Bool
  faults : List (Option MatchTy)

inductive FalliblePat where
  | wild
  | success (peel : Nat)
  | unit
  | unnamed
  | anyFault
  | named (atom : Nat) (payload : Pat)

def successLayers (ty : FallibleSubject) (p : FalliblePat) : List Nat :=
  match p with
  | .wild => List.range' 1 ty.layers
  | .unit => if ty.unitSuccess then List.range' 1 ty.layers else []
  | .success peel => List.range' peel (ty.layers + 1 - peel)
  | _ => []

def faultSamples (atom : Nat) (ty : Option MatchTy) (arms : List FalliblePat) : List Pat :=
  arms.filterMap fun p => match p, ty with
    | .wild, _ | .anyFault, _ => some .wild
    | .unnamed, none => some .wild
    | .named namedAtom payload, some _ => if decide (atom = namedAtom) then some payload else none
    | _, _ => none

def faultCovered (ty : Option MatchTy) (samples : List Pat) : Bool :=
  match ty with
  | some inner => isExhaustive inner samples
  | none => samples.any fun | .wild => true | _ => false

def fallibleExhaustive (ty : FallibleSubject) (arms : List FalliblePat) : Bool :=
  let covered := arms.flatMap (successLayers ty)
  (List.range' 1 ty.layers).all covered.contains &&
    ty.faults.zipIdx.all (fun (fault, i) => faultCovered fault (faultSamples i fault arms))

/-- The first E7002 arm, for patterns already resolved to the subject's types. -/
def firstUnreachableFallible (ty : FallibleSubject) (arms : List FalliblePat) : Option Nat :=
  arms.zipIdx.findSome? fun (arm, i) => do
    let prior := arms.take i
    let covered := prior.flatMap (successLayers ty)
    let closesFaults (isRelevant : Option MatchTy → Bool) :=
      ty.faults.zipIdx.all fun (fault, j) =>
        !isRelevant fault || faultCovered fault (faultSamples j fault prior)
    let dead := match arm with
      | .wild => fallibleExhaustive ty prior
      | .success _ | .unit => (successLayers ty arm).all covered.contains
      | .unnamed => closesFaults Option.isNone
      | .anyFault => closesFaults (fun _ => true)
      | .named atom payload => match listAt? ty.faults atom with
        | some (some inner) => !(isUseful inner (faultSamples atom (some inner) prior) payload)
        | _ => false
    if dead then some i else none

end Formal.Match
