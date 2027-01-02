namespace Formal.Graph

set_option backward.match.sparseCases false

abbrev BlockId := Nat
abbrev RegionId := Nat
abbrev BindingId := Nat

inductive SimpleInstr where
  | load (b : BindingId)
  | store (b : BindingId)
  | other
  deriving DecidableEq, Repr, BEq, Inhabited

/-- `needs` lists the bindings whose value the block reads through a register
    made in another block, before the block stores them. -/
structure Block where
  region : RegionId
  succs : List BlockId
  instrs : List SimpleInstr
  needs : List BindingId := []
  deriving Repr, Inhabited

structure Graph where
  blocks : Array Block
  regions : Array (Option RegionId)
  deriving Repr, Inhabited

structure Reach where
  into : Array (List BindingId)   -- strictly sorted deduplicated list
  out : Array (List BindingId)    -- strictly sorted deduplicated list
  rounds : Nat
  deriving Repr, Inhabited

structure Leave where
  binding : BindingId
  fromReg : RegionId
  toReg : RegionId
  deriving DecidableEq, Repr, BEq, Inhabited

structure WellFormed (g : Graph) : Prop where
  succs_in_bounds   : ∀ (i : Nat) (hi : i < g.blocks.size), ∀ s ∈ (g.blocks[i]).succs, s < g.blocks.size
  regions_in_bounds : ∀ (i : Nat) (hi : i < g.blocks.size), (g.blocks[i]).region < g.regions.size
  parent_lt         : ∀ (r : Nat) (hr : r < g.regions.size) (p : Nat), g.regions[r] = some p → p < r

/-- Strict ascending order without duplicates. -/
def StrictSorted (xs : List BindingId) : Prop :=
  xs.Pairwise (· < ·)

/-- Insert a binding ID into a strictly sorted list, preserving uniqueness. -/
def insertSorted (x : BindingId) : List BindingId → List BindingId
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Union of two strictly sorted lists. -/
def unionSorted (xs ys : List BindingId) : List BindingId :=
  xs.foldl (fun acc x => insertSorted x acc) ys

/-- Remove all elements present in `ys` from `xs`. -/
def diffSorted (xs ys : List BindingId) : List BindingId :=
  xs.filter (fun x => !ys.contains x)

/-- Fuel-bounded region outlives check matching `ir.rs:outlives`. -/
def outlivesFuel (g : Graph) (outer inner : RegionId) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if inner == outer then
      true
    else
      match g.regions[inner]? with
      | none => false
      | some none => false
      | some (some p) => outlivesFuel g outer p fuel

/-- Does region `outer` outlive region `inner`? (`ir.rs:498-508`) -/
def outlives (g : Graph) (outer inner : RegionId) : Bool :=
  outlivesFuel g outer inner (g.regions.size + 1)

/-- Insert every element of `xs` into a strictly sorted list. -/
def insertAll (xs acc : List BindingId) : List BindingId :=
  xs.foldl (fun acc x => insertSorted x acc) acc

/-- Collect `(reads, writes)` for a single block matching `reads_and_writes` in
    `liveness.rs`. A load of `x` is counted as a read only if `x` has not already been stored in this block. -/
def readsAndWrites (b : Block) : List BindingId × List BindingId :=
  b.instrs.foldl
    (fun (reads, writes) instr =>
      match instr with
      | .load x =>
        if writes.contains x then (reads, writes)
        else (insertSorted x reads, writes)
      | .store x =>
        (reads, insertSorted x writes)
      | .other => (reads, writes))
    (insertAll b.needs [], [])

/-- Sorted list of all binding IDs mentioned in any load, store, or `needs`. -/
def allBindings (g : Graph) : List BindingId :=
  g.blocks.foldl
    (fun acc blk =>
      blk.instrs.foldl
        (fun acc' instr =>
          match instr with
          | .load x => insertSorted x acc'
          | .store x => insertSorted x acc'
          | .other => acc')
        (insertAll blk.needs acc))
    []

/-- One reverse pass over block indices `n-1 .. 0`, matching `liveness.rs:76-92`. -/
def reachablePass (g : Graph) (facts : Array (List BindingId × List BindingId)) :
    Nat → Array (List BindingId) → Array (List BindingId) → Bool →
    Array (List BindingId) × Array (List BindingId) × Bool
  | 0, into, out, changed => (into, out, changed)
  | no + 1, into, out, changed =>
    let blk := g.blocks.getD no default
    let after := blk.succs.foldl (fun acc s => unionSorted acc (into.getD s [])) []
    let (reads, writes) := facts.getD no ([], [])
    let before := unionSorted reads (diffSorted after writes)
    let curOut := out.getD no []
    let curIn := into.getD no []
    if (after != curOut) || (before != curIn) then
      reachablePass g facts no (into.setIfInBounds no before) (out.setIfInBounds no after) true
    else
      reachablePass g facts no into out changed

/-- Fuel-bounded fixpoint loop for liveness matching `liveness.rs:73-96`. -/
def reachableLoop (g : Graph) (facts : Array (List BindingId × List BindingId)) :
    Nat → Array (List BindingId) → Array (List BindingId) → Nat → Reach
  | 0, into, out, rounds => { into, out, rounds }
  | fuel + 1, into, out, rounds =>
    let rounds' := rounds + 1
    let (into', out', changed) := reachablePass g facts g.blocks.size into out false
    if changed then
      reachableLoop g facts fuel into' out' rounds'
    else
      { into := into', out := out', rounds := rounds' }

/-- Backward dataflow liveness analysis matching `liveness.rs:61-97`. -/
def reachable (g : Graph) : Reach :=
  let facts := g.blocks.map readsAndWrites
  let n := g.blocks.size
  let empty : Array (List BindingId) := Array.replicate n []
  let fuel := 2 * n * (allBindings g).length + 2
  reachableLoop g facts fuel empty empty 0

/-- Does the instruction write to `b`? (`lifetimes.rs:58-60`) -/
def instrWrites (instr : SimpleInstr) (b : BindingId) : Bool :=
  match instr with
  | .load _ => false
  | .store x => x == b
  | .other => false

/-- Does the instruction read `b`? (`regions.rs:90-98`) -/
def instrReads (instr : SimpleInstr) (b : BindingId) : Bool :=
  match instr with
  | .load x => x == b
  | .store _ => false
  | .other => false

/-- Does the instruction load or store `b`? (`lifetimes.rs:63-71`) -/
def instrTouches (instr : SimpleInstr) (b : BindingId) : Bool :=
  match instr with
  | .load x => x == b
  | .store x => x == b
  | .other => false

/-- Index of the last instruction touching any binding in `bindings`. -/
def lastTouchingIndex (instrs : List SimpleInstr) (bindings : List BindingId) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : List SimpleInstr → Option Nat
    | [] => acc
    | i :: rest =>
      let acc' := if bindings.any (instrTouches i) then some idx else acc
      go (idx + 1) acc' rest
  go 0 none instrs

/-- Last instruction in each block where a binding set stops being needed (`lifetimes.rs:22-54`). -/
def lastNeeded (g : Graph) (r : Reach) (bindings : List BindingId) : List (BlockId × Nat) :=
  (List.range g.blocks.size).filterMap fun no =>
    let blk := g.blocks.getD no default
    let outSet := r.out.getD no []
    let inSet := r.into.getD no []
    if bindings.any (fun b => outSet.contains b) then
      none
    else
      let touches := bindings.any fun b =>
        inSet.contains b || blk.instrs.any (fun i => instrWrites i b)
      if !touches then
        none
      else
        (lastTouchingIndex blk.instrs bindings).map fun atIdx => (no, atIdx)

/-- Bindings that stop being live along outgoing edges of `fromBlk` (`lifetimes.rs:83-99`). -/
def endsOnEdge (g : Graph) (r : Reach) (fromBlk : BlockId) : List (BlockId × List BindingId) :=
  match g.blocks[fromBlk]? with
  | none => []
  | some blk =>
    blk.succs.filterMap fun toBlk =>
      let gone := diffSorted (r.out.getD fromBlk []) (r.into.getD toBlk [])
      if gone.isEmpty then none else some (toBlk, gone)

/-- Does block `no` need binding `b` (live-in, live-out, or read locally)? -/
def blockNeeds (r : Reach) (g : Graph) (no : BlockId) (b : BindingId) : Bool :=
  let blk := g.blocks.getD no default
  (r.into.getD no []).contains b
    || (r.out.getD no []).contains b
    || blk.instrs.any (fun i => instrReads i b)

/-- Does any instruction in `blk` overwrite `b`? -/
def blockWrites (blk : Block) (b : BindingId) : Bool :=
  blk.instrs.any (fun i => instrWrites i b)

/-- Forward reachability of live-in blocks from a store until `b` is overwritten (`regions.rs`). -/
def reachedFuel (g : Graph) (r : Reach) (b : BindingId) :
    Nat → List BlockId → List BlockId
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := acc.foldl (fun cur u =>
      let blk := g.blocks.getD u default
      if blockWrites blk b then cur
      else
        blk.succs.foldl (fun s v =>
          if (r.into.getD v []).contains b then insertSorted v s else s) cur) acc
    if next == acc then acc else reachedFuel g r b fuel next

/-- Blocks reached by the specific store `(storeBlk, storeAt)` of `b` (`regions.rs:needed_outside`). -/
def storeReached (g : Graph) (r : Reach) (storeBlk storeAt : Nat) (b : BindingId) : List BlockId :=
  let blk := g.blocks.getD storeBlk default
  if (blk.instrs.drop (storeAt + 1)).any (fun i => instrWrites i b) then []
  else if !(r.out.getD storeBlk []).contains b then []
  else
    let seed := blk.succs.foldl (fun s v =>
      if (r.into.getD v []).contains b then insertSorted v s else s) []
    reachedFuel g r b g.blocks.size seed

/-- Does the store `(storeBlk, storeAt)` of `b` reach block `no` while `b` stays live? -/
def storeReaches (g : Graph) (r : Reach) (storeBlk storeAt : Nat) (b : BindingId)
    (no : BlockId) : Bool :=
  (storeReached g r storeBlk storeAt b).contains no

/-- Outermost region reached by store `(storeBlk, storeAt)` that `fromReg` does not outlive. -/
def neededOutside (g : Graph) (r : Reach) (storeBlk storeAt : Nat)
    (b : BindingId) (fromReg : RegionId) : Option RegionId :=
  let reached := storeReached g r storeBlk storeAt b
  (List.range g.blocks.size).foldl
    (fun worst no =>
      let reg := (g.blocks.getD no default).region
      if !reached.contains no || outlives g fromReg reg then
        worst
      else
        match worst with
        | none => some reg
        | some w => if outlives g reg w then some reg else some w)
    none

/-- Total instruction lookup by index (constructive, no `GetElem?`). -/
def instrAt? : List SimpleInstr → Nat → Option SimpleInstr
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => instrAt? xs n

/-- All stores whose value is needed outside their block's region (`regions.rs:34-54`). -/
def leaves (g : Graph) (r : Reach) : List Leave :=
  (List.range g.blocks.size).flatMap fun no =>
    let blk := g.blocks.getD no default
    let fromReg := blk.region
    (List.range blk.instrs.length).filterMap fun atIdx =>
      match instrAt? blk.instrs atIdx with
      | none => none
      | some instr =>
        match instr with
        | .load _ => none
        | .store b =>
          (neededOutside g r no atIdx b fromReg).map fun toReg =>
            { binding := b, fromReg := fromReg, toReg := toReg }
        | .other => none

/-- Semantic liveness: from block `i`, some path reaches a read-before-write of `b`
    without an intervening block writing `b`. -/
inductive LiveAlong (g : Graph) (b : BindingId) : BlockId → Prop where
  | read {i : BlockId} (hi : i < g.blocks.size)
      (h : b ∈ (readsAndWrites g.blocks[i]).1) :
      LiveAlong g b i
  | step {i s : BlockId} (hi : i < g.blocks.size)
      (hs : s ∈ g.blocks[i].succs)
      (hnotw : b ∉ (readsAndWrites g.blocks[i]).2)
      (hlive : LiveAlong g b s) :
      LiveAlong g b i

/-- Backward dataflow fixpoint predicate on `Reach`. -/
def IsFixpoint (g : Graph) (r : Reach) : Prop :=
  r.into.size = g.blocks.size ∧
  r.out.size = g.blocks.size ∧
  ∀ (i : Nat) (hi : i < g.blocks.size),
    (∀ b, b ∈ r.out.getD i [] ↔ ∃ s ∈ (g.blocks[i]).succs, b ∈ r.into.getD s []) ∧
    (∀ b, b ∈ r.into.getD i [] ↔
      b ∈ (readsAndWrites g.blocks[i]).1 ∨
      (b ∈ r.out.getD i [] ∧ b ∉ (readsAndWrites g.blocks[i]).2))

end Formal.Graph
