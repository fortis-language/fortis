import Formal.Spec.Graph
import Formal.Spec.Freeing
import Formal.Spec.FreeingViews

/-!
Register-aware freeing specification (`Formal.FreeingReg`), mirroring:
- `crates/fortis-graph/src/freeing.rs` (`freeing`, `overwritten`,
  `needed_until`, `used_until`, `looks_inside`)

Pure, total, constructive definitions with no `Classical.choice`, `sorry`,
`native_decide`, `unsafe`, `partial`, or `extern`.
-/

namespace Formal.FreeingReg

set_option backward.match.sparseCases false

open Formal.Graph Formal.Freeing Formal.FreeingViews

/-- Virtual register identifier matching `Reg` in `fortis-graph/src/ir.rs`. -/
abbrev RegId := Nat

/-- Instruction annotated with its register destination, read operands, and
    view-propagating operand subset (`Field`, `Index`, `Inside`, `Addr`,
    `AddrMut`, `Deref`, and `looks_inside` `MethodCall` base / `or` args). -/
structure RegInstr where
  simple : SimpleInstr
  dest : Option RegId
  operands : List RegId
  viewSources : List RegId
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Basic block carrying register-annotated instructions. -/
structure RegBlock where
  region : RegionId
  succs : List BlockId
  instrs : List RegInstr
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Control-flow graph carrying register-annotated instructions. -/
structure RegGraph where
  blocks : Array RegBlock
  regions : Array (Option RegionId)
  deriving DecidableEq, Repr, BEq, Inhabited

/-! ## Constructive list/array helpers (0 `Classical.choice`) -/

/-- Constructive membership check for `Nat` lists. -/
def natMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natMem x ys

/-- Constructive predicate check for `Nat` lists. -/
def natAny (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => p x || natAny p xs

/-- Does any register in `xs` appear in `seen`? -/
def anyIn (xs seen : List Nat) : Bool :=
  match xs with
  | [] => false
  | r :: rs => natMem r seen || anyIn rs seen

/-- Constructive indexed lookup on a list. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Constructive `drop` on a list. -/
def dropList {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropList n xs

/-- Does `instr` touch (load or store) any binding in `bindings`? -/
def regTouches (instr : RegInstr) : List BindingId → Bool
  | [] => false
  | b :: bs => instrTouches instr.simple b || regTouches instr bs

/-- Constructive block lookup by index. -/
def getRegBlock (rg : RegGraph) (idx : Nat) : RegBlock :=
  match listGetOpt rg.blocks.toList idx with
  | some blk => blk
  | none => default

/-- Constructive `Reach.into` lookup by block index. -/
def getReachInto (r : Reach) (idx : Nat) : List BindingId :=
  match listGetOpt r.into.toList idx with
  | some xs => xs
  | none => []

/-! ## Erasure to `Formal.Graph.Graph` -/

/-- Map register-annotated instructions to `SimpleInstr`. -/
def eraseInstrs : List RegInstr → List SimpleInstr
  | [] => []
  | i :: rest => i.simple :: eraseInstrs rest

/-- Erase register metadata from a single block. -/
def eraseRegsBlock (blk : RegBlock) : Block :=
  { region := blk.region
    succs := blk.succs
    instrs := eraseInstrs blk.instrs }

/-- Erase register metadata from a `RegGraph`, preserving regions and CFG edges. -/
def eraseRegs (rg : RegGraph) : Graph :=
  { blocks := rg.blocks.map eraseRegsBlock
    regions := rg.regions }

/-! ## Register use & view propagation (`freeing.rs:517-602`) -/

/-- Single step of `used_until` (`freeing.rs:562-598`):
    if any operand is in `seen`, advance `untilIdx` to `idx`, and if the
    instruction defines `dest = some d'` from any register in `viewSources ∩ seen`,
    add `d'` to `seen`. -/
def usedUntilStep (seen : List RegId) (untilIdx idx : Nat) (instr : RegInstr) :
    List RegId × Nat :=
  if anyIn instr.operands seen then
    match instr.dest with
    | some d' =>
      if anyIn instr.viewSources seen then
        (d' :: seen, idx)
      else
        (seen, idx)
    | none => (seen, idx)
  else
    (seen, untilIdx)

/-- Forward scan over instructions `[idx, endIdx)` maintaining `seen` registers
    and the furthest index `untilIdx` that reads any of them. -/
def usedUntilLoop (endIdx : Nat) : Nat → List RegInstr → List RegId → Nat → Nat
  | _, [], _, untilIdx => untilIdx
  | idx, instr :: rest, seen, untilIdx =>
    if idx < endIdx then
      let (seen', untilIdx') := usedUntilStep seen untilIdx idx instr
      usedUntilLoop endIdx (idx + 1) rest seen' untilIdx'
    else
      untilIdx

/-- Last instruction strictly before `endIdx` that reads the register produced
    at `atIdx` or any view derived from it (`freeing.rs:549-602`). -/
def usedUntil (instrs : List RegInstr) (atIdx endIdx : Nat) : Nat :=
  match listGetOpt instrs atIdx with
  | some instr =>
    match instr.dest with
    | some d =>
      usedUntilLoop endIdx (atIdx + 1) (dropList (atIdx + 1) instrs) [d] atIdx
    | none => atIdx
  | none => atIdx

/-- Helper scanning `[0, limit)` for the last write to `owner` (defaulting to `0`). -/
def lastWriteBeforeGo (owner : BindingId) (limit idx acc : Nat) : List RegInstr → Nat
  | [] => acc
  | instr :: rest =>
    if idx < limit then
      let acc' := if instrWrites instr.simple owner then idx else acc
      lastWriteBeforeGo owner limit (idx + 1) acc' rest
    else
      acc

/-- Last index strictly before `limit` where `owner` is written, or `0` if none
    (`block.instrs[..last].iter().rposition(|i| writes(i, binding)).unwrap_or(0)`). -/
def lastWriteBefore (instrs : List RegInstr) (limit : Nat) (owner : BindingId) : Nat :=
  lastWriteBeforeGo owner limit 0 0 instrs

/-- Helper taking the maximum of `usedUntil instrs idx endIdx` over `idx ∈ [fromIdx, last]`
    touching `allBindings`, seeded with `best`. -/
def neededUntilGo (instrs : List RegInstr) (fromIdx last endIdx : Nat)
    (allBindings : List BindingId) : Nat → List RegInstr → Nat → Nat
  | _, [], best => best
  | idx, instr :: rest, best =>
    if idx ≤ last then
      let best' :=
        if fromIdx ≤ idx && regTouches instr allBindings then
          Nat.max best (usedUntil instrs idx endIdx)
        else
          best
      neededUntilGo instrs fromIdx last endIdx allBindings (idx + 1) rest best'
    else
      best

/-- Last instruction strictly before `endIdx` that still needs the value of `owner`
    (or any of its views) in the segment ending at `last` (`freeing.rs:527-542`).
    Seeded with `last` so it always returns at least `last`; when `last` touches
    `allBindings` (all call sites in `freeing.rs`), this is identical to taking the
    unseeded maximum with `.unwrap_or(last)`. -/
def neededUntil (instrs : List RegInstr) (last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId) : Nat :=
  let fromIdx := lastWriteBefore instrs last owner
  neededUntilGo instrs fromIdx last endIdx allBindings 0 instrs last

/-! ## Register-aware freeing plan (`freeing.rs:337-515`) -/

/-- Overwrite scan for `owner` in one register-annotated block (`freeing.rs:429-467`).
    When an ungiven segment ending at `last` is overwritten by a store to `owner`
    at `idx`, release is placed at `neededUntil instrs last idx owner allBindings`. -/
def overwriteBlockReg (g : Graph) (instrs : List RegInstr) (owner : BindingId)
    (allBindings : List BindingId) (givenPts : List (BlockId × Nat))
    (blk : BlockId) (idx : Nat) (owned : Bool) (seen : Option Nat) :
    List RegInstr → List Freed
  | [] => []
  | instr :: rest =>
    if instrWrites instr.simple owner then
      let later :=
        overwriteBlockReg g instrs owner allBindings givenPts blk (idx + 1) true (some idx) rest
      match seen with
      | none => later
      | some last =>
        if owned && !(givesBinding g givenPts blk last owner) then
          ⟨owner, .after blk (neededUntil instrs last idx owner allBindings)⟩ :: later
        else later
    else if owned && regTouches instr allBindings then
      overwriteBlockReg g instrs owner allBindings givenPts blk (idx + 1)
        (!(givesBinding g givenPts blk idx owner)) (some idx) rest
    else
      overwriteBlockReg g instrs owner allBindings givenPts blk (idx + 1) owned seen rest

/-- Values replaced by another store to `owner` in the same block, respecting both
    views and register-level uses (`freeing.rs:470-515`). -/
def overwrittenReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  let allBindings := allBindingsWithViews vm owner
  (List.range rg.blocks.size).flatMap fun blk =>
    let rblk := getRegBlock rg blk
    overwriteBlockReg g rblk.instrs owner allBindings givenPts blk 0
      (natAny (fun b => natMem b (getReachInto r blk)) allBindings) none
      rblk.instrs

/-- Block-end releases computed from `lastNeeded` extended by `neededUntil`
    (`freeing.rs:363-376`). -/
def lastNeededFreeingReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  let allBindings := allBindingsWithViews vm owner
  (lastNeeded g r allBindings).filterMap fun (blk, idx) =>
    if givesBinding g givenPts blk idx owner then none
    else
      let rblk := getRegBlock rg blk
      some ⟨owner, .after blk (neededUntil rblk.instrs idx rblk.instrs.length owner allBindings)⟩

/-- Complete register-aware and view-aware release plan for `owner`
    (`freeing.rs:337-402`). Edge releases reuse `edgeFreeingWithViews (eraseRegs rg)`. -/
def freeingReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  if untouchedWithViews g r vm owner then [⟨owner, .entry⟩]
  else
    let out :=
      overwrittenReg rg r vm owner givenPts ++
      lastNeededFreeingReg rg r vm owner givenPts ++
      edgeFreeingWithViews g r vm owner givenPts
    out.foldr insertFreed []

end Formal.FreeingReg
