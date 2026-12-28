/-!
Operational model of absence rollback, mirroring:
- `crates/fortis-interp/src/lib.rs` (`call_body`, `roll_back`,
  `remember_undo`, `ARMED`)
- `crates/fortis-graph/src/lower.rs` (`Armed::Undo`, `Armed::Cut`,
  `Armed::Back`)

Each function call owns one undo frame (`ARMED` is a stack of frames, one
pushed per call). A reversible `push~`/`put~` mutates the store and prepends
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

end Formal.Rollback
