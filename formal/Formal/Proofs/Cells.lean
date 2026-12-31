import Formal.Spec.Cells

/-!
Constructive proofs for the cell specification `Formal.Cells`.
All proofs are total and constructive.
-/

namespace Formal.Proofs.Cells

open Formal.Cells

/-! ## Boundary and ownership theorems -/

theorem accepted_owner_placement_cases (op : OwnerPlacement)
    (h : ownerPlacementError op = none) :
    op = .localBind ∨ op = .sameBlockMove := by
  cases op <;> simp [ownerPlacementError] at h ⊢

theorem accepted_payload_excludes_forbidden (pk : PayloadKind)
    (h : payloadError pk = none) :
    pk = .plain ∨ pk = .addr ∨ pk = .noCaptureFn := by
  cases pk <;> simp [payloadError] at h ⊢

/-! ## Message and effect theorems -/

theorem drain_accepted_implies_owner (recv : ReceiverKind) (handler : HandlerKind)
    (inAtomic : Bool) (h : messageErrors recv .drain handler inAtomic = []) :
    recv = .owner := by
  cases recv with
  | owner => rfl
  | addr => simp [messageErrors] at h

theorem ask_accepted_implies_hasAnswer (recv : ReceiverKind) (handler : HandlerKind)
    (inAtomic : Bool) (h : messageErrors recv .ask handler inAtomic = []) :
    handler = .hasAnswer := by
  cases handler <;> simp [messageErrors, handlerErrors] at h ⊢

theorem post_accepted_implies_void (recv : ReceiverKind) (handler : HandlerKind)
    (inAtomic : Bool) (h : messageErrors recv .post handler inAtomic = []) :
    handler = .void := by
  cases handler <;> simp [messageErrors, handlerErrors] at h ⊢

theorem emit_accepted_implies_inAtomic_and_void (recv : ReceiverKind)
    (handler : HandlerKind) (inAtomic : Bool)
    (h : messageErrors recv .emit handler inAtomic = []) :
    inAtomic = true ∧ handler = .void := by
  cases inAtomic <;> cases handler <;>
    simp [messageErrors, handlerErrors] at h ⊢

theorem post_requires_conc_and_panic (d : DeclaredEffects)
    (h : opEffectsSatisfied .post d = true) :
    d.hasConc = true ∧ d.hasPanic = true := by
  unfold opEffectsSatisfied at h
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

theorem emit_requires_alloc (d : DeclaredEffects)
    (h : opEffectsSatisfied .emit d = true) : d.hasAlloc = true := by
  unfold opEffectsSatisfied at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem post_requires_alloc (d : DeclaredEffects)
    (h : opEffectsSatisfied .post d = true) : d.hasAlloc = true := by
  unfold opEffectsSatisfied at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem drain_requires_wait (d : DeclaredEffects)
    (h : opEffectsSatisfied .drain d = true) : d.hasWait = true := by
  unfold opEffectsSatisfied at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem ask_requires_alloc (d : DeclaredEffects)
    (h : opEffectsSatisfied .ask d = true) : d.hasAlloc = true := by
  unfold opEffectsSatisfied at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem ask_requires_wait (d : DeclaredEffects)
    (h : opEffectsSatisfied .ask d = true) : d.hasWait = true := by
  unfold opEffectsSatisfied at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-! ## Atomic handler isolation theorems -/

theorem atomic_accepted_excludes_immediate_post_and_ask (f : AtomicBodyFacts)
    (h : atomicErrors f = []) :
    f.onCellHandler = true ∧ f.hasAsk = false ∧
      f.hasImmediatePost = false ∧ f.hasImmediateDrain = false ∧
      f.hasForbiddenImmediateEffect = false ∧
      f.hasUnpureFnValueCall = false := by
  unfold atomicErrors at h
  rw [List.append_eq_nil_iff] at h
  obtain ⟨h12, h7⟩ := h
  rw [List.append_eq_nil_iff] at h12
  obtain ⟨h6, hask⟩ := h12
  have hOn : f.onCellHandler = true := by
    cases hc : f.onCellHandler with
    | true => rfl
    | false => simp [hc] at h6
  have hAsk : f.hasAsk = false := by
    cases ha : f.hasAsk with
    | false => rfl
    | true => simp [ha] at hask
  have hPost : f.hasImmediatePost = false := by
    cases hp : f.hasImmediatePost with
    | false => rfl
    | true => simp [hp] at h7
  have hDrain : f.hasImmediateDrain = false := by
    cases hd : f.hasImmediateDrain with
    | false => rfl
    | true => simp [hd] at h7
  have hForb : f.hasForbiddenImmediateEffect = false := by
    cases hf : f.hasForbiddenImmediateEffect with
    | false => rfl
    | true => simp [hf] at h7
  have hUnpure : f.hasUnpureFnValueCall = false := by
    cases hu : f.hasUnpureFnValueCall with
    | false => rfl
    | true => simp [hu] at h7
  exact ⟨hOn, hAsk, hPost, hDrain, hForb, hUnpure⟩

theorem emit_in_atomic_defers_recipient_io :
    atomicErrors
      { onCellHandler := true
        hasAsk := false
        hasImmediatePost := false
        hasImmediateDrain := false
        hasForbiddenImmediateEffect := false
        hasUnpureFnValueCall := false
        hasDeferredEmitWithRecipientIo := true } = [] := by
  decide

/-! ## Lifecycle and atomic turn theorems -/

theorem stopped_cell_always_traps_R1009 (op : MsgOp) :
    (stepLifecycle .stopped op).2 = .stoppedTrap := by
  cases op <;> rfl

theorem busy_cell_ask_traps_R1008 :
    (stepLifecycle .busy .ask).2 = .busyTrap := rfl

theorem busy_cell_drain_traps_R1008 :
    (stepLifecycle .busy .drain).2 = .busyTrap := rfl

theorem busy_cell_post_succeeds :
    stepLifecycle .busy .post = (.busy, .none) := rfl

theorem drain_ready_transitions_to_stopped :
    stepLifecycle .ready .drain = (.stopped, .none) := rfl

theorem post_after_drain_traps_R1009 :
    (stepLifecycle (stepLifecycle .ready .drain).1 .post).2 = .stoppedTrap := rfl

theorem atomic_commit_delivers_letters {S M A F : Type} (before after : S)
    (held : List M) (answer : A) :
    resolveAtomicTurn before after held (.commit answer : TurnOutcome A F) =
      (after, held, .commit answer) := rfl

theorem atomic_rollback_restores_state_and_drops_letters {S M A F : Type}
    (before after : S) (held : List M) :
    resolveAtomicTurn before after held (.rollbackEmpty : TurnOutcome A F) =
      (before, [], .rollbackEmpty) := rfl

theorem atomic_fault_returns_payload_and_restores_state {S M A F : Type}
    (before after : S) (held : List M) (failure : F) :
    resolveAtomicTurn before after held (.rollbackFault failure : TurnOutcome A F) =
      (before, [], .rollbackFault failure) := rfl

theorem atomic_trap_keeps_state_and_drops_letters {S M A F : Type}
    (before after : S) (held : List M) (code : Nat) :
    resolveAtomicTurn before after held (.trap code : TurnOutcome A F) =
      (after, [], .trap code) := rfl

/-! ## Concrete witnesses for the three confirmed match-arm bugs (positive and negative) -/

/-- Boundary decision witness: a same-block move of an `Addr` payload is
    accepted, while copying an owner is `E4012`; `refOrPtr` is distinguished
    between owner placement (`E5019`) and payload crossing (`E5018`). -/
theorem boundary_decision_witness :
    boundaryAccepted .sameBlockMove .addr = true ∧
    boundaryAccepted .copy .plain = false ∧
    ownerPlacementError .refOrPtr = some .E5019 ∧
    payloadError .refOrPtr = some .E5018 := by
  decide

/-- Message and effect decision witness: a void `post` is accepted on an
    address; an answer handler is rejected with `E6010` for `post`, `drain` on
    an address is `E6013`, `emit` outside a deal is `E6009`, and omitting only
    `alloc` (or only `wait`) on `ask` reports `E6001`. -/
theorem message_effect_decision_witness :
    messageErrors .addr .post .void false = [] ∧
    messageErrors .owner .post .hasAnswer false = [.E6010] ∧
    messageErrors .addr .drain .missing false = [.E6013] ∧
    messageErrors .owner .emit .void false = [.E6009] ∧
    messageFullErrors .owner .ask .hasAnswer false
      { hasConc := true, hasPanic := true, hasWait := true, hasAlloc := false } =
      [.E6001] ∧
    messageFullErrors .owner .ask .hasAnswer false
      { hasConc := true, hasPanic := true, hasWait := false, hasAlloc := true } =
      [.E6001] := by
  decide

/-- Atomic summary decision witness: deferred `emit` with recipient `io` is
    accepted inside a deal, while an immediate `post` reports `E6007`.
    (AST traversal into `match`/block expressions is verified by `fortis-check`
    regression tests and `CELL` differential cases.) -/
theorem atomic_deferred_emit_decision_witness :
    atomicErrors
      { onCellHandler := true
        hasAsk := false
        hasImmediatePost := false
        hasImmediateDrain := false
        hasForbiddenImmediateEffect := false
        hasUnpureFnValueCall := false
        hasDeferredEmitWithRecipientIo := true } = [] ∧
    atomicErrors
      { onCellHandler := true
        hasAsk := false
        hasImmediatePost := true
        hasImmediateDrain := false
        hasForbiddenImmediateEffect := false
        hasUnpureFnValueCall := false
        hasDeferredEmitWithRecipientIo := false } = [.E6007] := by
  decide

end Formal.Proofs.Cells
