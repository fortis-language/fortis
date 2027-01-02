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

/-- Basic block carrying register-annotated instructions. `endReads` is the
    register read by the branch or the return that ends the block. -/
structure RegBlock where
  region : RegionId
  succs : List BlockId
  instrs : List RegInstr
  endReads : List RegId := []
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

/-! ## Registers that carry the value of a binding (`reg_views`, `liveness.rs`) -/

/-- Pairs of a register and a binding whose value it carries. -/
abbrev RegViews := List (RegId × BindingId)

def carries (r : RegId) (b : BindingId) : RegViews → Bool
  | [] => false
  | (r', b') :: rest => (r == r' && b == b') || carries r b rest

def addView (r : RegId) (b : BindingId) (views : RegViews) : RegViews :=
  if carries r b views then views else (r, b) :: views

/-- Bindings carried by register `r`. -/
def carriedBy (r : RegId) : RegViews → List BindingId
  | [] => []
  | (r', b) :: rest => if r == r' then b :: carriedBy r rest else carriedBy r rest

/-- Bindings carried by any register of `rs`. -/
def carriedByAny (views : RegViews) : List RegId → List BindingId
  | [] => []
  | r :: rs => carriedBy r views ++ carriedByAny views rs

/-- Bindings whose value `instr` puts into its register: the loaded one and
    those of the registers it looks into. -/
def passes (views : RegViews) (instr : RegInstr) : List BindingId :=
  match instr.simple with
  | .load b => b :: carriedByAny views instr.viewSources
  | .store _ => carriedByAny views instr.viewSources
  | .other => carriedByAny views instr.viewSources

/-- One pass over all instructions. -/
def growViews : List RegInstr → RegViews → RegViews
  | [], views => views
  | instr :: rest, views =>
    match instr.dest with
    | none => growViews rest views
    | some d => growViews rest ((passes views instr).foldr (addView d) views)

/-- Passes until nothing is added. -/
def viewsLoop (instrs : List RegInstr) : Nat → RegViews → RegViews
  | 0, views => views
  | fuel + 1, views =>
    let next := growViews instrs views
    if next.length == views.length then views else viewsLoop instrs fuel next

def allInstrs : List RegBlock → List RegInstr
  | [] => []
  | blk :: rest => blk.instrs ++ allInstrs rest

/-- Registers with the bindings they carry. Every pass but the last adds a pair
    of one of the registers and one of the loaded bindings. -/
def regViews (rg : RegGraph) : RegViews :=
  let instrs := allInstrs rg.blocks.toList
  viewsLoop instrs (instrs.length * instrs.length + 1) []

/-- Does any register of `rs` carry the value of `b`? -/
def anyCarries (views : RegViews) (b : BindingId) : List RegId → Bool
  | [] => false
  | r :: rs => carries r b views || anyCarries views b rs

/-- Does `instr` load or store any binding in `bindings`, or read a register that
    carries its value (`touches_name`, `lifetimes.rs`)? The register may come from
    another block. -/
def regTouches (views : RegViews) (instr : RegInstr) : List BindingId → Bool
  | [] => false
  | b :: bs =>
    (instrTouches instr.simple b || anyCarries views b instr.operands) ||
      regTouches views instr bs

/-- Index of the last instruction for which `regTouches` holds. -/
def lastRegTouch (views : RegViews) (bindings : List BindingId) :
    Nat → Option Nat → List RegInstr → Option Nat
  | _, acc, [] => acc
  | idx, acc, instr :: rest =>
    lastRegTouch views bindings (idx + 1)
      (if regTouches views instr bindings then some idx else acc) rest

/-- Bindings read by `rs` that the block has not stored yet. Registers in `made`
    belong to this block: their loads are counted where they stand. -/
def foreignReads (views : RegViews) (made : List RegId) (writes : List BindingId) :
    List RegId → List BindingId
  | [] => []
  | r :: rs =>
    if natMem r made then foreignReads views made writes rs
    else (carriedBy r views).filter (fun b => !natMem b writes) ++
      foreignReads views made writes rs

/-- Bindings a block needs on entry through registers of other blocks
    (`reads_and_writes`, `liveness.rs`). -/
def blockForeignReads (views : RegViews) (endReads : List RegId) :
    List RegInstr → List RegId → List BindingId → List BindingId
  | [], made, writes => foreignReads views made writes endReads
  | instr :: rest, made, writes =>
    let made' := match instr.dest with
      | some d => d :: made
      | none => made
    let writes' := match instr.simple with
      | .store b => b :: writes
      | .load _ => writes
      | .other => writes
    foreignReads views made writes instr.operands ++
      blockForeignReads views endReads rest made' writes'

/-! ## Erasure to `Formal.Graph.Graph` -/

/-- Map register-annotated instructions to `SimpleInstr`. -/
def eraseInstrs : List RegInstr → List SimpleInstr
  | [] => []
  | i :: rest => i.simple :: eraseInstrs rest

/-- Erase register metadata from a single block. What it read through registers
    of other blocks stays in `needs`. -/
def eraseRegsBlock (views : RegViews) (blk : RegBlock) : Block :=
  { region := blk.region
    succs := blk.succs
    instrs := eraseInstrs blk.instrs
    needs := blockForeignReads views blk.endReads blk.instrs [] [] }

/-- Erase register metadata from a `RegGraph`, preserving regions and CFG edges. -/
def eraseRegs (rg : RegGraph) : Graph :=
  { blocks := rg.blocks.map (eraseRegsBlock (regViews rg))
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

/-- How long the value touched by `instr` at `idx` is needed: a load puts it into a
    register that later instructions read, any other touch ends where it stands. -/
def touchUntil (instrs : List RegInstr) (idx endIdx : Nat) (instr : RegInstr) : Nat :=
  match instr.simple with
  | .load _ => usedUntil instrs idx endIdx
  | .store _ => idx
  | .other => idx

/-- Helper taking the maximum of `touchUntil` over `idx ∈ [fromIdx, last]`
    touching `allBindings`, seeded with `best`. -/
def neededUntilGo (views : RegViews) (instrs : List RegInstr) (fromIdx last endIdx : Nat)
    (allBindings : List BindingId) : Nat → List RegInstr → Nat → Nat
  | _, [], best => best
  | idx, instr :: rest, best =>
    if idx ≤ last then
      let best' :=
        if fromIdx ≤ idx && regTouches views instr allBindings then
          Nat.max best (touchUntil instrs idx endIdx instr)
        else
          best
      neededUntilGo views instrs fromIdx last endIdx allBindings (idx + 1) rest best'
    else
      best

/-- Last instruction strictly before `endIdx` that still needs the value of `owner`
    (or any of its views) in the segment ending at `last` (`freeing.rs:527-542`).
    Seeded with `last` so it always returns at least `last`; when `last` touches
    `allBindings` (all call sites in `freeing.rs`), this is identical to taking the
    unseeded maximum with `.unwrap_or(last)`. -/
def neededUntil (views : RegViews) (instrs : List RegInstr) (last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId) : Nat :=
  let fromIdx := lastWriteBefore instrs last owner
  neededUntilGo views instrs fromIdx last endIdx allBindings 0 instrs last

/-! ## Register-aware freeing plan (`freeing.rs:337-515`) -/

/-- Overwrite scan for `owner` in one register-annotated block (`freeing.rs:429-467`).
    When an ungiven segment ending at `last` is overwritten by a store to `owner`
    at `idx`, release is placed at `neededUntil instrs last idx owner allBindings`. -/
def overwriteBlockReg (g : Graph) (views : RegViews) (instrs : List RegInstr) (owner : BindingId)
    (allBindings : List BindingId) (givenPts : List (BlockId × Nat))
    (blk : BlockId) (idx : Nat) (owned : Bool) (seen : Option Nat) :
    List RegInstr → List Freed
  | [] => []
  | instr :: rest =>
    if instrWrites instr.simple owner then
      let later :=
        overwriteBlockReg g views instrs owner allBindings givenPts blk (idx + 1) true (some idx) rest
      match seen with
      | none => later
      | some last =>
        if owned && !(givesBinding g givenPts blk last owner) then
          ⟨owner, .after blk (neededUntil views instrs last idx owner allBindings)⟩ :: later
        else later
    else if owned && regTouches views instr allBindings then
      overwriteBlockReg g views instrs owner allBindings givenPts blk (idx + 1)
        (!(givesBinding g givenPts blk idx owner)) (some idx) rest
    else
      overwriteBlockReg g views instrs owner allBindings givenPts blk (idx + 1) owned seen rest

/-- Values replaced by another store to `owner` in the same block, respecting both
    views and register-level uses (`freeing.rs:470-515`). -/
def overwrittenReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  let allBindings := allBindingsWithViews vm owner
  (List.range rg.blocks.size).flatMap fun blk =>
    let rblk := getRegBlock rg blk
    overwriteBlockReg g (regViews rg) rblk.instrs owner allBindings givenPts blk 0
      (natAny (fun b => natMem b (getReachInto r blk)) allBindings) none
      rblk.instrs

/-- Block-end releases computed from `lastNeeded` extended by `neededUntil`
    (`freeing.rs:363-376`). -/
def lastNeededFreeingReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  let allBindings := allBindingsWithViews vm owner
  let views := regViews rg
  (lastNeeded g r allBindings).filterMap fun (blk, idx) =>
    if givesBinding g givenPts blk idx owner then none
    else
      let rblk := getRegBlock rg blk
      some ⟨owner, .after blk (neededUntil views rblk.instrs idx rblk.instrs.length owner allBindings)⟩

/-- Edge releases when `owner` or any view ends on an outgoing edge. The block whose
    last touch gives `owner` away has nothing left to release. -/
def edgeFreeingReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  let allBindings := allBindingsWithViews vm owner
  let views := regViews rg
  (List.range g.blocks.size).flatMap fun fromBlk =>
    if (lastRegTouch views allBindings 0 none (getRegBlock rg fromBlk).instrs).any
        (fun idx => givesBinding g givenPts fromBlk idx owner) then
      []
    else
      (endsOnEdge g r fromBlk).filterMap fun (toBlk, gone) =>
        if (allBindings.any fun b => gone.contains b) &&
            !(allBindings.any fun b => (r.into.getD toBlk []).contains b) then
          some ⟨owner, .onEdge fromBlk toBlk⟩
        else none

/-- Complete register-aware and view-aware release plan for `owner`
    (`freeing.rs:337-402`). A register carries a value only after a load of it, so
    loads and stores alone decide whether `owner` is touched at all. -/
def freeingReg (rg : RegGraph) (r : Reach) (vm : ViewMap) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) : List Freed :=
  let g := eraseRegs rg
  if untouchedWithViews g r vm owner then [⟨owner, .entry⟩]
  else
    let out :=
      overwrittenReg rg r vm owner givenPts ++
      lastNeededFreeingReg rg r vm owner givenPts ++
      edgeFreeingReg rg r vm owner givenPts
    out.foldr insertFreed []

end Formal.FreeingReg
