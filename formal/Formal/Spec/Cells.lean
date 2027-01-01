/-!
Specification of cell boundaries, ownership, messages, deals (`atomic`),
lifecycle traps, and atomic turn outcomes, mirroring:
- `crates/fortis-check/src/lib.rs` (`check_cell_types`,
  `cell_callback_type`, `post`, `ask`, `message`, `drain`, `emit`,
  `no_trace`, `no_trace_in`, `check_deals`)

Self-contained: no imports. Total, pure, constructive definitions only.
-/

namespace Formal.Cells

set_option backward.match.sparseCases false

/-! ## Boundary and ownership -/

/-- Where a `Cell<C>` owner is placed, mirroring owner-placement checks. -/
inductive OwnerPlacement where
  | localBind
  | sameBlockMove
  | copy
  | reassign
  | escapeOrContainer
  | refOrPtr
  | externalField
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Kind of value crossing a cell boundary as parameter, field, or result. -/
inductive PayloadKind where
  | plain
  | addr
  | noCaptureFn
  | refOrPtr
  | arenaView
  | capturingFn
  | unclassified
  | movedStateField
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Compiler diagnostic codes relevant to cells. -/
inductive CellError where
  | E4012
  | E5005
  | E5010
  | E5013
  | E5015
  | E5018
  | E5019
  | E6001
  | E6003
  | E6006
  | E6007
  | E6009
  | E6010
  | E6012
  | E6013
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Diagnostic for an owner placement, if disallowed. -/
def ownerPlacementError : OwnerPlacement → Option CellError
  | .localBind => none
  | .sameBlockMove => none
  | .copy => some .E4012
  | .reassign => some .E5005
  | .escapeOrContainer => some .E5018
  | .refOrPtr => some .E5019
  | .externalField => some .E5013

/-- Diagnostic for a payload crossing the cell boundary, if disallowed. -/
def payloadError : PayloadKind → Option CellError
  | .plain => none
  | .addr => none
  | .noCaptureFn => none
  | .refOrPtr => some .E5018
  | .arenaView => some .E5010
  | .capturingFn => some .E5010
  | .unclassified => some .E5010
  | .movedStateField => some .E5015

/-- Both the placement and the payload must be accepted. -/
def boundaryAccepted (op : OwnerPlacement) (pk : PayloadKind) : Bool :=
  match ownerPlacementError op, payloadError pk with
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some _, some _ => false

/-- All boundary diagnostics, placement first, then payload. -/
def boundaryErrors (op : OwnerPlacement) (pk : PayloadKind) : List CellError :=
  (match ownerPlacementError op with
   | some e => [e]
   | none => []) ++
  (match payloadError pk with
   | some e => [e]
   | none => [])

/-! ## Messages and effects -/

/-- Receiver of a cell message: an owner `Cell<C>` or an address `Addr<C>`. -/
inductive ReceiverKind where
  | owner
  | addr
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Cell message operation. -/
inductive MsgOp where
  | post
  | ask
  | emit
  | drain
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Handler shape at the message site: absent, no answer, or with answer. -/
inductive HandlerKind where
  | missing
  | void
  | hasAnswer
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Effects declared on a function or handler body. -/
structure DeclaredEffects where
  hasConc : Bool := false
  hasPanic : Bool := false
  hasWait : Bool := false
  hasAlloc : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Summary view of the effects declared on a handler/function body. -/
abbrev EffectSummary := DeclaredEffects

/-- Handler diagnostics: `E6012` when absent, `E6010` when the shape disagrees. -/
def handlerErrors (expected : HandlerKind) : HandlerKind → List CellError
  | .missing => [.E6012]
  | .void =>
      match expected with
      | .void => []
      | .missing => [.E6010]
      | .hasAnswer => [.E6010]
  | .hasAnswer =>
      match expected with
      | .hasAnswer => []
      | .missing => [.E6010]
      | .void => [.E6010]

/-- Message diagnostics not involving declared effects. -/
def messageErrors (recv : ReceiverKind) (op : MsgOp) (handler : HandlerKind)
    (inAtomic : Bool) : List CellError :=
  match op with
  | .drain =>
      match recv with
      | .owner => []
      | .addr => [.E6013]
  | .post => handlerErrors .void handler
  | .ask => handlerErrors .hasAnswer handler
  | .emit =>
      (if inAtomic then [] else [.E6009]) ++
      handlerErrors .void handler

/-- Effects required by a message operation. -/
def opRequiredEffects : MsgOp → DeclaredEffects
  | .post => { hasConc := true, hasPanic := true, hasAlloc := true }
  | .emit => { hasConc := true, hasPanic := true, hasAlloc := true }
  | .drain => { hasConc := true, hasPanic := true, hasWait := true }
  | .ask => { hasConc := true, hasPanic := true, hasWait := true, hasAlloc := true }

/-- Does `decl` include every effect required by `op`? -/
def opEffectsSatisfied (op : MsgOp) (decl : DeclaredEffects) : Bool :=
  match op with
  | .post => decl.hasConc && decl.hasPanic && decl.hasAlloc
  | .emit => decl.hasConc && decl.hasPanic && decl.hasAlloc
  | .drain => decl.hasConc && decl.hasPanic && decl.hasWait
  | .ask => decl.hasConc && decl.hasPanic && decl.hasWait && decl.hasAlloc

/-- `E6001` when a required message effect is missing. -/
def missingEffectError (op : MsgOp) (decl : DeclaredEffects) : Option CellError :=
  if opEffectsSatisfied op decl then none else some .E6001

/-- Message diagnostics plus the missing-effect diagnostic (`E6001`). -/
def messageFullErrors (recv : ReceiverKind) (op : MsgOp)
    (handler : HandlerKind) (inAtomic : Bool)
    (decl : DeclaredEffects) : List CellError :=
  messageErrors recv op handler inAtomic ++
    (match missingEffectError op decl with
     | some e => [e]
     | none => [])

/-! ## `atomic` handler isolation -/

/-- Observable facts about the body of a handler/deal. -/
structure AtomicBodyFacts where
  onCellHandler : Bool := false
  hasAsk : Bool := false
  hasImmediatePost : Bool := false
  hasImmediateDrain : Bool := false
  hasForbiddenImmediateEffect : Bool := false
  hasUnpureFnValueCall : Bool := false
  hasDeferredEmitWithRecipientIo : Bool := false
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Diagnostics for a deal body. Deferred `emit` with recipient `io` is legal
    and therefore deliberately not a trigger: matching the `emit` call span
    excludes entries from the deal's immediate trace scan. -/
def atomicErrors (f : AtomicBodyFacts) : List CellError :=
  (if !f.onCellHandler then [.E6006] else []) ++
  (if f.hasAsk then [.E6003] else []) ++
  (if f.hasImmediatePost || f.hasImmediateDrain ||
      f.hasForbiddenImmediateEffect || f.hasUnpureFnValueCall then
     [.E6007]
   else [])

/-! ## Lifecycle and atomic turn outcome -/

/-- Cell lifecycle state: available, running a handler, or closed. -/
inductive CellState where
  | ready
  | busy
  | stopped
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Runtime cell traps: none, busy (`R1008`), or stopped (`R1009`). -/
inductive CellTrap where
  | none
  | busyTrap
  | stoppedTrap
  deriving DecidableEq, Repr, BEq, Inhabited

/-- One message step on the cell lifecycle. A stopped cell always traps
    `R1009`; a busy cell queues `post`/`emit` and traps `R1008` on
    `ask`/`drain`; a ready cell stops on `drain`. -/
def stepLifecycle (st : CellState) (op : MsgOp) : CellState × CellTrap :=
  match st, op with
  | .stopped, _ => (.stopped, .stoppedTrap)
  | .busy, .post => (.busy, .none)
  | .busy, .emit => (.busy, .none)
  | .busy, .ask => (.busy, .busyTrap)
  | .busy, .drain => (.busy, .busyTrap)
  | .ready, .drain => (.stopped, .none)
  | .ready, .post => (.ready, .none)
  | .ready, .ask => (.ready, .none)
  | .ready, .emit => (.ready, .none)

/-- Outcome of an atomic turn. -/
inductive TurnOutcome (A F : Type) where
  | commit (answer : A)
  | rollbackEmpty
  | rollbackFault (failure : F)
  | trap (code : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Resolve an atomic turn. A returned failure undoes every change of the state,
    since the check accepts no change without an undo, and discards held letters.
    A trap stops the turn at once: nothing is undone and no letter is sent. -/
def resolveAtomicTurn {S M A F : Type} (before after : S) (held : List M)
    (outcome : TurnOutcome A F) : S × List M × TurnOutcome A F :=
  match outcome with
  | .commit _ => (after, held, outcome)
  | .rollbackEmpty | .rollbackFault _ => (before, [], outcome)
  | .trap _ => (after, [], outcome)

end Formal.Cells
