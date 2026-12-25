import Formal.Spec.Graph

namespace Formal.Freeing

open Formal.Graph

inductive Where where
  | entry
  | after (blk : BlockId) (idx : Nat)
  | onEdge (fromBlk toBlk : BlockId)
  deriving DecidableEq, Repr, Inhabited

instance : BEq Where where
  beq a b := decide (a = b)

structure Freed where
  binding : BindingId
  atPlace : Where
  deriving DecidableEq, Repr, Inhabited

instance : BEq Freed where
  beq a b := decide (a = b)

/-- With no views, entry release depends only on whether any instruction touches the owner. -/
def untouched (g : Graph) (_r : Reach) (b : BindingId) : Bool :=
  g.blocks.all fun blk => blk.instrs.all fun instr => !(instrTouches instr b)

def isGivenLoad (g : Graph) (givenPts : List (BlockId × Nat)) (blk idx : Nat)
    (b : BindingId) : Bool :=
  givenPts.contains (blk, idx) &&
    decide (((g.blocks.getD blk default).instrs.drop idx).head? = some (.load b))

/-- `gives_binding` also recognizes a given store to the owner, as used for placeholders. -/
def givesBinding (g : Graph) (givenPts : List (BlockId × Nat)) (blk idx : Nat)
    (b : BindingId) : Bool :=
  givenPts.contains (blk, idx) &&
    match ((g.blocks.getD blk default).instrs.drop idx).head? with
    | some (.store to) => to == b
    | some (.load _) => true
    | some .other => true
    | none => false

/-- `seen` is the last touch of the current value. A given read ends ownership,
    while a store starts a new owned value even if the store is marked given. -/
def overwriteBlock (g : Graph) (b : BindingId) (givenPts : List (BlockId × Nat))
    (blk : BlockId) (idx : Nat) (owned : Bool) (seen : Option Nat) :
    List SimpleInstr → List Freed
  | [] => []
  | instr :: rest =>
    if instrWrites instr b then
      let later := overwriteBlock g b givenPts blk (idx + 1) true (some idx) rest
      match seen with
      | none => later
      | some last =>
        if owned && !(givesBinding g givenPts blk last b) then
          ⟨b, .after blk last⟩ :: later
        else later
    else if owned && instrTouches instr b then
      overwriteBlock g b givenPts blk (idx + 1) (!(givesBinding g givenPts blk idx b)) (some idx) rest
    else
      overwriteBlock g b givenPts blk (idx + 1) owned seen rest

/-- Values replaced by another store in the same block. With no register uses,
    `needed_until` is the index of the last touch itself. -/
def overwritten (g : Graph) (r : Reach) (b : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  (List.range g.blocks.size).flatMap fun blk =>
    overwriteBlock g b givenPts blk 0 ((r.into.getD blk []).contains b) none
      (g.blocks.getD blk default).instrs

def lastNeededFreeing (g : Graph) (r : Reach) (b : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  (lastNeeded g r [b]).filterMap fun (blk, idx) =>
    if givesBinding g givenPts blk idx b then none else some ⟨b, .after blk idx⟩

def edgeFreeing (g : Graph) (r : Reach) (b : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  (List.range g.blocks.size).flatMap fun fromBlk =>
    let blk := g.blocks.getD fromBlk default
    if (lastTouchingIndex blk.instrs [b]).any (fun idx => givesBinding g givenPts fromBlk idx b) then
      []
    else
      (endsOnEdge g r fromBlk).filterMap fun (toBlk, gone) =>
        if gone.contains b && !(r.into.getD toBlk []).contains b then
          some ⟨b, .onEdge fromBlk toBlk⟩
        else none

private def whereKey : Where → Nat × Nat × Nat
  | .entry => (0, 0, 0)
  | .after blk idx => (1, blk, idx)
  | .onEdge fromBlk toBlk => (2, fromBlk, toBlk)

private def freedLE (a b : Freed) : Bool :=
  let (kindA, blkA, idxA) := whereKey a.atPlace
  let (kindB, blkB, idxB) := whereKey b.atPlace
  if a.binding != b.binding then a.binding ≤ b.binding
  else if kindA != kindB then kindA ≤ kindB
  else if blkA != blkB then blkA ≤ blkB
  else idxA ≤ idxB

/-- Insert in Rust's derived order without deduplicating, matching `out.sort()`. -/
def insertFreed (point : Freed) : List Freed → List Freed
  | [] => [point]
  | next :: rest =>
    if freedLE point next then point :: next :: rest
    else next :: insertFreed point rest

/-- The release plan for one owner in a graph without views or register uses of loads. -/
def freeing (g : Graph) (r : Reach) (b : BindingId) (givenPts : List (BlockId × Nat)) : List Freed :=
  if untouched g r b then [⟨b, .entry⟩]
  else
    let out := overwritten g r b givenPts ++ lastNeededFreeing g r b givenPts ++ edgeFreeing g r b givenPts
    out.foldr insertFreed []

end Formal.Freeing
