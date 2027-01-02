/-!
Operational model of failure rollback, mirroring `Armed::Cut`, `Armed::Back`,
and compensation lowering in `crates/fortis-graph/src/lower/undo.rs`.
The VM executes the resulting graph instructions.

Each function call owns one undo frame. A reversible `push~`/`put~` mutates the store and prepends
its inverse to the current frame (if any). On an absence exit the frame is
popped and its inverses run in reverse arming order (head-first on
`UndoFrame`); on a value exit the frame is dropped without being merged into
the caller. A `~{ ... }` block arms a handler entry in the same frame rather
than introducing a nested scope; handlers run only on absence and in the same
reverse arming order as the reversible inverses. `scope body aborted` models
a nested call body: a fresh empty frame, rolled back when `aborted = true`
and dropped (committed) when `aborted = false`.

The compiler records one `Cut(savedLen)` per list per epoch (the stretch
between neighbouring `~{ ... }` blocks); recording one `popList id` per
`push~` is the unoptimized per-push inverse log. Epochs roll back in strict
LIFO order, so each `~{ ... }` observes the store restored to the boundary
before the epoch that follows it.

Self-contained: no Lean imports; total, pure, constructive definitions.
-/

namespace Formal.Rollback

abbrev ObjId := Nat
abbrev Key := Nat
abbrev Val := Int

structure Store where
  lists : ObjId → List Val
  maps : ObjId → Key → Option Val

def emptyStore : Store := ⟨fun _ => [], fun _ _ => none⟩

/-! ## Constructive list and map operations -/

def listGet (s : Store) (id : ObjId) : List Val := s.lists id

def listSet (s : Store) (id : ObjId) (xs : List Val) : Store :=
  { s with lists := fun j => if j = id then xs else s.lists j }

def mapLookup (s : Store) (id : ObjId) (k : Key) : Option Val := s.maps id k

/-- Alias used in the algebraic inverse theorem. -/
abbrev mapGet := mapLookup

def mapSet (s : Store) (id : ObjId) (k : Key) (v : Val) : Store :=
  { s with maps := fun j k' => if j = id ∧ k' = k then some v else s.maps j k' }

def mapRemove (s : Store) (id : ObjId) (k : Key) : Store :=
  { s with maps := fun j k' => if j = id ∧ k' = k then none else s.maps j k' }

def pushList (s : Store) (id : ObjId) (v : Val) : Store :=
  listSet s id (listGet s id ++ [v])

def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: y :: ys => x :: dropLast (y :: ys)

def popList (s : Store) (id : ObjId) : Store :=
  listSet s id (dropLast (listGet s id))

def putMap (s : Store) (id : ObjId) (k : Key) (v : Val) : Store :=
  mapSet s id k v

/-- A write through a key: `m[k] = v` inserts, `m[k] op= v` and
`m[k]::field = v` change an entry that is already there. The store is the one
after the right side has been computed; `none` is the trap `R1005`. -/
def mapWrite (s : Store) (id : ObjId) (k : Key) (v : Val) (inserts : Bool) : Option Store :=
  if inserts then some (mapSet s id k v)
  else
    match mapLookup s id k with
    | none => none
    | some _ => some (mapSet s id k v)

/-! ## Undo log and frames -/

inductive UndoEntry where
  | popList (id : ObjId)
  | restoreMap (id : ObjId) (k : Key) (prev : Option Val)
  deriving Repr, DecidableEq, Inhabited

/-- Head is the most recently armed entry (LIFO order). -/
abbrev UndoFrame := List UndoEntry

/-- Stack of call frames; head is the current call frame. -/
abbrev UndoStack := List UndoFrame

def applyUndoEntry (s : Store) : UndoEntry → Store
  | .popList id => popList s id
  | .restoreMap id k prev =>
      match prev with
      | some v => mapSet s id k v
      | none => mapRemove s id k

/-- Apply a frame's entries head-first (reverse arming order). -/
def applyUndoLog (s : Store) : UndoFrame → Store
  | [] => s
  | e :: rest => applyUndoLog (applyUndoEntry s e) rest

/-! ## Operational semantics -/

inductive RbOp where
  | push (id : ObjId) (v : Val)
  | put (id : ObjId) (k : Key) (v : Val)
  | scope (body : List RbOp) (aborted : Bool)
  deriving Repr, Inhabited

def recordEntry (stack : UndoStack) (e : UndoEntry) : UndoStack :=
  match stack with
  | [] => []
  | top :: rest => (e :: top) :: rest

mutual
  def execOp (s : Store) (stack : UndoStack) : RbOp → Store × UndoStack
    | .push id v =>
        (pushList s id v, recordEntry stack (.popList id))
    | .put id k v =>
        (putMap s id k v, recordEntry stack (.restoreMap id k (mapLookup s id k)))
    | .scope body aborted =>
        let (sBody, stackBody) := execOps s ([] :: stack) body
        match stackBody with
        | frame :: parent =>
            let sOut := if aborted then applyUndoLog sBody frame else sBody
            (sOut, parent)
        | [] => (sBody, stack)

  def execOps (s : Store) (stack : UndoStack) : List RbOp → Store × UndoStack
    | [] => (s, stack)
    | op :: rest =>
        let (s', stack') := execOp s stack op
        execOps s' stack' rest
end

mutual
  /-- Execute one operation in the current frame and return its store plus
  the entries it contributes to that frame (newest first). Nested scopes
  never contribute entries to the parent frame. -/
  def localStep (s : Store) : RbOp → Store × UndoFrame
    | .push id v => (pushList s id v, [.popList id])
    | .put id k v =>
        (putMap s id k v, [.restoreMap id k (mapLookup s id k)])
    | .scope body aborted =>
        let (sBody, frameBody) := execLocal s body
        let sAfter := if aborted then applyUndoLog sBody frameBody else sBody
        (sAfter, [])

  def execLocal (s : Store) : List RbOp → Store × UndoFrame
    | [] => (s, [])
    | op :: rest =>
        let (s1, delta1) := localStep s op
        let (s2, delta2) := execLocal s1 rest
        (s2, delta2 ++ delta1)
end

/-- True when a body contains only reversible operations at the current
frame level (no nested `scope`). -/
def direct : List RbOp → Bool
  | [] => true
  | .push _ _ :: rest => direct rest
  | .put _ _ _ :: rest => direct rest
  | .scope _ _ :: _ => false

/-- Run `body` as the body of a fresh call frame: `aborted = true` runs the
frame's undo log head-first on exit; `aborted = false` (commit) drops the
frame and keeps the mutations. -/
def runRollback (s : Store) (body : List RbOp) (aborted : Bool) : Store :=
  (execOps s [] [RbOp.scope body aborted]).1

/-! ## Epoch model for `~{ ... }` blocks -/

/-- A frame split into epochs at each `~{ ... }` block. A handler sits
between every two adjacent epochs and runs only on abort, after the later
epochs have been restored. -/
abbrev Epochs := List (List RbOp)

/-- State after each epoch in source order (the snapshots at epoch
boundaries, starting from `s`). -/
def epochStates (s : Store) : Epochs → List Store
  | [] => [s]
  | e :: rest =>
      let (s1, _) := execLocal s e
      s :: epochStates s1 rest

/-- Aborts a frame split into epochs: epochs are restored in reverse order
(strict LIFO), and each handler observes the boundary store between its
neighbouring epochs. Returns the restored store and the observed stores in
execution order. -/
def rollbackEpochs (s : Store) : Epochs → Store × List Store
  | [] => (s, [])
  | e :: rest =>
      let (s1, frame) := execLocal s e
      match rest with
      | [] => (applyUndoLog s1 frame, [])
      | _ :: _ =>
          let (sBack, seen) := rollbackEpochs s1 rest
          (applyUndoLog sBack frame, seen ++ [sBack])

/-! ## Local transactional frames with shared cut slots -/

/-- One concrete rollback action in the ordered per-frame log. -/
inductive RollbackAction where
  | cut (p : ObjId) (len : Nat)
  | restore (p : ObjId) (k : Key) (prev : Option Val)
  deriving Repr, DecidableEq, Inhabited

/-- One slot per list place in one epoch of a frame. -/
structure Slot where
  armed : Bool
  len : Nat
  deriving Repr, DecidableEq, Inhabited

def emptySlot : Slot := ⟨false, 0⟩

/-- A local transactional frame. `slots` holds one cut slot per place and
epoch for cross-epoch arming; `observers` maps an epoch boundary to the
observed list; `backs` stores map restore entries newest first for each epoch;
`actions` is the ordered log (newest first) of concrete rollback actions
recorded in arming order, so list cuts and map restores unwind in true reverse
action order. -/
structure Frame where
  epoch : Nat
  tracked : List ObjId
  slots : List (ObjId × Nat × Slot)
  observers : List (Nat × ObjId)
  backs : List (Nat × ObjId × Key × Option Val)
  actions : List (Nat × RollbackAction) := []
  deriving Repr, DecidableEq, Inhabited

def newFrame (tracked : List ObjId := []) : Frame :=
  ⟨0, tracked, [], [], [], []⟩

def frameSlot (f : Frame) (p : ObjId) (e : Nat) : Slot :=
  match f.slots.find? (fun t => t.1 == p && t.2.1 == e) with
  | some (_, _, s) => s
  | none => emptySlot

def setFrameSlot (f : Frame) (p : ObjId) (e : Nat) (s : Slot) : Frame :=
  { f with
    slots := (p, e, s) :: f.slots.filter (fun t => !(t.1 == p && t.2.1 == e)) }

def frameObserver (f : Frame) (e : Nat) : Option ObjId :=
  match f.observers.find? (fun t => t.1 == e) with
  | some (_, p) => some p
  | none => none

def hasArmedSlot (f : Frame) (p : ObjId) : Bool :=
  f.slots.any (fun t => t.1 == p && t.2.2.armed)

/-- Arms the current frame's slot for a place, saving the first length. -/
def armCurrent (f : Frame) (p : ObjId) (n : Nat) : Frame :=
  let e := f.epoch
  let s := frameSlot f p e
  if s.armed then f
  else setFrameSlot f p e ⟨true, n⟩

/-- Arms an enclosing frame's current-epoch slot only when that frame
already has an armed slot for the place; otherwise the inner success is
final and the enclosing frame is left untouched. -/
def armSlot (f : Frame) (p : ObjId) (n : Nat) : Frame :=
  let e := f.epoch
  let s := frameSlot f p e
  if s.armed then f
  else if hasArmedSlot f p then setFrameSlot f p e ⟨true, n⟩
  else f

def armAllFrames (p : ObjId) (n : Nat) : List Frame → List Frame
  | [] => []
  | f :: rest =>
      (if f.tracked.contains p then armCurrent f p n else f) ::
        rest.map (fun g => armSlot g p n)

def applyCut (s : Store) (p : ObjId) (n : Nat) : Store :=
  listSet s p ((listGet s p).take n)

/-- One `push` computes the length once, arms every tracking frame, then
mutates the list exactly once. -/
def pushArmed (s : Store) (frames : List Frame) (p : ObjId) (v : Val) :
    Store × List Frame :=
  let n := (listGet s p).length
  (pushList s p v, armAllFrames p n frames)

def restoreBack (s : Store) (b : Nat × ObjId × Key × Option Val) : Store :=
  match b with
  | (_, id, k, none) => mapRemove s id k
  | (_, id, k, some v) => mapSet s id k v

/-- Apply one rollback action directly to the store. -/
def applyRollbackAction (s : Store) : RollbackAction → Store
  | .cut p n => applyCut s p n
  | .restore p k prev => restoreBack s (0, p, k, prev)

def applyBacksEpoch (s : Store) (f : Frame) (e : Nat) : Store :=
  (f.backs.filter (fun b => b.1 == e)).foldl restoreBack s

def applyCutEntry (s : Store) (t : ObjId × Nat × Slot) : Store :=
  match t with
  | (p, _, slot) => if slot.armed then applyCut s p slot.len else s

def applyCutsEpoch (s : Store) (f : Frame) (e : Nat) : Store :=
  (f.slots.filter (fun t => t.2.1 == e)).foldl applyCutEntry s

/-- Applies the ordered action log of one epoch newest-first. -/
def applyActionsEpoch (s : Store) (f : Frame) (e : Nat) : Store :=
  (f.actions.filter (fun t => t.1 == e)).map Prod.snd
    |>.foldl (fun st a => applyRollbackAction st a) s

/-- One epoch step of frame rollback: observe the boundary, then apply the
ordered action log (or the legacy slot/back representation when no concrete
actions were recorded). -/
def rollbackStep (f : Frame) (acc : Store × List Nat) (e : Nat) :
    Store × List Nat :=
  let s := acc.1
  let obs :=
    if e < f.epoch then
      match frameObserver f e with
      | some p => [(listGet s p).length]
      | none => []
    else []
  let logged := f.actions.filter (fun t => t.1 == e)
  let s1 :=
    if logged.isEmpty then
      applyCutsEpoch (applyBacksEpoch s f e) f e
    else applyActionsEpoch s f e
  (s1, acc.2 ++ obs)

/-- Rolls back one frame: epochs go from the current one down to zero, each
boundary observer runs after newer epochs are undone and before its own
epoch is cut. Within an epoch the ordered rollback action log unwinds in
reverse arming order when it has entries; the slot/back representation is
used by frames that never recorded a concrete action log. Returns the
restored store and observed list lengths in execution order. -/
def rollbackFrame (s : Store) (f : Frame) : Store × List Nat :=
  (List.range (f.epoch + 1)).reverse.foldl (rollbackStep f) (s, [])

/-- Rolls back every active frame from the innermost to the outermost. -/
def unwindFrames (s : Store) : List Frame → Store × List Nat
  | [] => (s, [])
  | f :: rest =>
      let (s1, o1) := rollbackFrame s f
      let (s2, o2) := unwindFrames s1 rest
      (s2, o1 ++ o2)

/-- Registers an observer for the current epoch and opens the next epoch. -/
def addObserver (f : Frame) (p : ObjId) : Frame :=
  { f with
    epoch := f.epoch + 1
    observers := (f.epoch, p) :: f.observers.filter (fun t => t.1 != f.epoch) }

def frameEnter (frames : List Frame) (own : List ObjId) : List Frame :=
  let inherited :=
    match frames with
    | [] => []
    | f :: _ => f.tracked
  let tracked := own.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) inherited
  newFrame tracked :: frames

def frameCommit : List Frame → List Frame
  | [] => []
  | _ :: rest => rest

/-- Records one concrete cut action in the head frame, preserving the
ordering of distinct push sites. -/
def logCut (f : Frame) (p : ObjId) (n : Nat) : Frame :=
  { f with actions := (f.epoch, .cut p n) :: f.actions }

/-- Arms push rollback frames exactly like `armAllFrames`, also appending the
concrete ordered cut action for every frame that participates in rollback. -/
def armAllFramesLog (p : ObjId) (n : Nat) : List Frame → List Frame
  | [] => []
  | f :: rest =>
      let head :=
        if f.tracked.contains p then
          logCut (armCurrent f p n) p n
        else f
      head :: rest.map (fun g =>
        if hasArmedSlot g p then logCut (armSlot g p n) p n else g)

def pushArmedLog (s : Store) (frames : List Frame) (p : ObjId) (v : Val) :
    Store × List Frame :=
  let n := (listGet s p).length
  (pushList s p v, armAllFramesLog p n frames)

def frameAbort (s : Store) (frames : List Frame) : Store × List Frame × List Nat :=
  match frames with
  | [] => (s, [], [])
  | f :: rest =>
      let (s1, obs) := rollbackFrame s f
      (s1, rest, obs)

/-- Script commands for the local-frame differential protocol. -/
inductive RbCmd where
  | enter (own : List ObjId)
  | push (p : ObjId) (v : Val)
  | put (p : ObjId) (k : Key) (v : Val)
  | observe (p : ObjId)
  | commit
  | abort
  | fail
  | mark (word : String)
  deriving Repr, DecidableEq, Inhabited

structure RbState where
  store : Store
  frames : List Frame
  seen : List Nat
  mark : Option String

def rbStep (st : RbState) : RbCmd → RbState
  | .enter own =>
      { st with frames := frameEnter st.frames own }
  | .push p v =>
      let (s1, fs1) := pushArmedLog st.store st.frames p v
      { st with store := s1, frames := fs1 }
  | .put p k v =>
      let old := mapLookup st.store p k
      let s1 := mapSet st.store p k v
      let frames :=
        match st.frames with
        | [] => []
        | f :: rest =>
            { f with
                backs := (f.epoch, p, k, old) :: f.backs
                actions := (f.epoch, .restore p k old) :: f.actions } ::
              rest
      { st with store := s1, frames := frames }
  | .observe p =>
      let frames :=
        match st.frames with
        | [] => []
        | f :: rest => addObserver f p :: rest
      { st with frames := frames }
  | .commit => { st with frames := frameCommit st.frames }
  | .abort =>
      let (s1, fs1, obs) := frameAbort st.store st.frames
      { st with store := s1, frames := fs1, seen := st.seen ++ obs }
  | .fail =>
      let (s1, obs) := unwindFrames st.store st.frames
      { st with store := s1, frames := [], seen := st.seen ++ obs }
  | .mark word => { st with mark := some word }

def runRbCmds (st : RbState) : List RbCmd → RbState
  | [] => st
  | c :: cs => runRbCmds (rbStep st c) cs

end Formal.Rollback
