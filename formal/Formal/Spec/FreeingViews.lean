import Formal.Spec.Graph
import Formal.Spec.Freeing

/-!
Specification of freeing with view bindings (`views_of`), mirroring:
- `crates/fortis-graph/src/freeing.rs` (`views_of`, `freeing`, `overwritten`,
  `last_needed`, edge releases)

Each entry `(view, owner)` in `ViewMap` records that binding `view` looks at
binding `owner`. As in `freeing.rs`, `views_of` computes the transitive set of
views looking at an owner, and every live-range check for `owner` operates over
`allBindings = owner :: viewsOf vm owner`.

Pure, total definitions with no `Classical.choice`.
-/

namespace Formal.FreeingViews

open Formal.Graph Formal.Freeing

/-- Relation of `(view, owner)` pairs: `view` borrows from or looks into `owner`.
    Mirrors the output relation of `views_of` in `fortis-graph/src/freeing.rs`. -/
abbrev ViewMap := List (Nat × Nat)

/-- All owners that binding `b` views according to `vm`. -/
def ownersOf (vm : ViewMap) (b : BindingId) : List BindingId :=
  vm.filterMap fun (v, o) => if v == b then some o else none

/-- All views that look at `owner` directly in `vm`.
    When `vm` is already transitively closed (`ViewClosed vm`), as returned by
    `views_of` in `freeing.rs`, `viewsOf vm owner` contains all transitive views. -/
def viewsOf (vm : ViewMap) (owner : BindingId) : List BindingId :=
  vm.filterMap fun (v, o) => if o == owner then some v else none

/-- Transitive-closure precondition on a `ViewMap` (satisfied by `views_of` in
    `freeing.rs:103`). -/
def ViewClosed (vm : ViewMap) : Prop :=
  ∀ v1 v2 o : BindingId, (v2, v1) ∈ vm → (v1, o) ∈ vm → (v2, o) ∈ vm

def insertBinding : List BindingId → BindingId → List BindingId
  | [], b => [b]
  | h :: t, b => if h = b then h :: t else h :: insertBinding t b

/-- One transitive discovery step matching the worklist loop in `freeing.rs:103`:
    for every `(v, src) ∈ vm`, if `src` is already in `acc`, add `v`. -/
def viewsClosureStep (vm : ViewMap) (acc : List BindingId) : List BindingId :=
  vm.foldl (fun cur (v, src) =>
    if cur.contains src then insertBinding cur v else cur) acc

/-- Fuel-bounded transitive view discovery from raw 1-hop `(view, source)` edges. -/
def viewsClosureFuel (vm : ViewMap) : Nat → List BindingId → List BindingId
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := viewsClosureStep vm acc
    if next = acc then acc else viewsClosureFuel vm fuel next

/-- Transitive set `{owner} ∪ {v | v transitively views owner in vm}` computed
    from raw 1-hop edges in `vm.length` iterations (`freeing.rs:103`). -/
def viewsClosure (vm : ViewMap) (owner : BindingId) : List BindingId :=
  viewsClosureFuel vm vm.length [owner]

/-- The owner together with all bindings viewing it (`all_bindings` in `freeing.rs`). -/
def allBindingsWithViews (vm : ViewMap) (owner : BindingId) : List BindingId :=
  owner :: viewsOf vm owner

/-- Block `blk` needs `owner` (considering views) if it needs `owner` itself
    or any view `v ∈ viewsOf vm owner`. Uses `Formal.Graph.Reach`. -/
def neededWithViews (reach : Reach) (g : Graph) (vm : ViewMap)
    (blk : BlockId) (owner : BindingId) : Bool :=
  (allBindingsWithViews vm owner).any fun b => blockNeeds reach g blk b

/-- With views, an owner is untouched only when no instruction touches
    either the owner or any of its views (`freeing.rs:349-353`). -/
def untouchedWithViews (g : Graph) (_r : Reach) (vm : ViewMap) (owner : BindingId) : Bool :=
  let allBindings := allBindingsWithViews vm owner
  g.blocks.all fun blk => blk.instrs.all fun instr =>
    !(allBindings.any (instrTouches instr))

/-- Overwrite scan for `owner` in a single block, keeping the owner alive across
    touches of any binding in `allBindings` (`freeing.rs:429-467`).
    Only writes to `owner` itself start a new owned segment, and `givesBinding`
    checks ownership transfer for `owner` specifically. -/
def overwriteBlockWithViews (g : Graph) (owner : BindingId) (allBindings : List BindingId)
    (givenPts : List (BlockId × Nat)) (blk : BlockId) (idx : Nat)
    (owned : Bool) (seen : Option Nat) : List SimpleInstr → List Freed
  | [] => []
  | instr :: rest =>
    if instrWrites instr owner then
      let later :=
        overwriteBlockWithViews g owner allBindings givenPts blk (idx + 1) true (some idx) rest
      match seen with
      | none => later
      | some last =>
        if owned && !(givesBinding g givenPts blk last owner) then
          ⟨owner, .after blk last⟩ :: later
        else later
    else if owned && allBindings.any (instrTouches instr) then
      overwriteBlockWithViews g owner allBindings givenPts blk (idx + 1)
        (!(givesBinding g givenPts blk idx owner)) (some idx) rest
    else
      overwriteBlockWithViews g owner allBindings givenPts blk (idx + 1) owned seen rest

/-- Values replaced by another store to `owner` in the same block, respecting live views. -/
def overwrittenWithViews (g : Graph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let allBindings := allBindingsWithViews vm owner
  (List.range g.blocks.size).flatMap fun blk =>
    overwriteBlockWithViews g owner allBindings givenPts blk 0
      (allBindings.any fun b => (r.into.getD blk []).contains b) none
      (g.blocks.getD blk default).instrs

/-- Block-end releases computed from `lastNeeded` over `owner` and all its views
    (`freeing.rs:363-376`). -/
def lastNeededFreeingWithViews (g : Graph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let allBindings := allBindingsWithViews vm owner
  (lastNeeded g r allBindings).filterMap fun (blk, idx) =>
    if givesBinding g givenPts blk idx owner then none else some ⟨owner, .after blk idx⟩

/-- Edge releases when `owner` or any view ends on an outgoing edge and neither `owner`
    nor any view is live-in at the target block (`freeing.rs:379-396`). -/
def edgeFreeingWithViews (g : Graph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let allBindings := allBindingsWithViews vm owner
  (List.range g.blocks.size).flatMap fun fromBlk =>
    let blk := g.blocks.getD fromBlk default
    if (lastTouchingIndex blk.instrs allBindings).any
        (fun idx => givesBinding g givenPts fromBlk idx owner) then
      []
    else
      (endsOnEdge g r fromBlk).filterMap fun (toBlk, gone) =>
        if (allBindings.any fun b => gone.contains b) &&
            !(allBindings.any fun b => (r.into.getD toBlk []).contains b) then
          some ⟨owner, .onEdge fromBlk toBlk⟩
        else none

/-- The complete release plan for `owner`, keeping `owner` alive wherever any view in
    `viewsOf vm owner` is needed or live (`freeing.rs:337-399`). -/
def freeingWithViews (g : Graph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  if untouchedWithViews g r vm owner then [⟨owner, .entry⟩]
  else
    let out :=
      overwrittenWithViews g r vm owner givenPts ++
      lastNeededFreeingWithViews g r vm owner givenPts ++
      edgeFreeingWithViews g r vm owner givenPts
    out.foldr insertFreed []

end Formal.FreeingViews
