import Formal.Spec.Trap

namespace Formal.Proofs.Trap

open Formal.Trap

theorem reason_code_roundtrip (r : Reason) :
    Reason.fromCode r.code = some r := by
  cases r <;> decide

theorem reason_code_injective (a b : Reason) (h : a.code = b.code) : a = b := by
  apply Option.some.inj
  rw [← reason_code_roundtrip a, ← reason_code_roundtrip b, h]

theorem reason_name_injective (a b : Reason) : a.name = b.name → a = b := by
  cases a <;> cases b <;> decide

theorem reason_id_injective (a b : Reason) : a.id = b.id → a = b := by
  cases a <;> cases b <;> decide

theorem retired_r1013_absent : Reason.fromCode 1013 = none := by decide

theorem cause_new_only_cause_channel (r : Reason) (site : Nat) (c : Cause)
    (h : Cause.new r site = some c) : r.channel.isCause = true := by
  cases hc : r.channel.isCause <;> simp [Cause.new, hc] at h ⊢

theorem trap_only_never_cause (r : Reason) (site : Nat)
    (h : r.channel = .Trap) : Cause.new r site = none := by
  simp [Cause.new, h, Channel.isCause]

theorem cause_new_reason_roundtrip (r : Reason) (site : Nat) (c : Cause)
    (h : Cause.new r site = some c) : c.reason = some r := by
  have hc := cause_new_only_cause_channel r site c h
  simp [Cause.new, hc] at h
  simpa [← h, Cause.reason] using reason_code_roundtrip r

private theorem receivedAt_writes (c : Cause) (site : Nat)
    (empty : c.received = 0) (valid : site < 65535) :
    c.receivedAt site = { c with received := site + 1 } := by
  have guard : (c.received != 0 || decide (65535 ≤ site)) = false := by
    rw [empty]
    exact decide_eq_false (Nat.not_le.mpr valid)
  rw [Cause.receivedAt, guard]
  rfl

theorem receivedAt_sets_first (c : Cause) (site : Nat)
    (empty : c.received = 0) (valid : site < 65535) :
    (c.receivedAt site).received? = some site := by
  rw [receivedAt_writes c site empty valid]
  rfl

theorem receivedAt_preserves_first (c : Cause) (site : Nat)
    (recorded : c.received ≠ 0) : c.receivedAt site = c := by
  cases hr : c.received with
  | zero => exact False.elim (recorded hr)
  | succ n =>
    rw [Cause.receivedAt, hr]
    rfl

theorem receivedAt_chain_keeps_first (c : Cause) (first : Nat) (later : List Nat)
    (empty : c.received = 0) (valid : first < 65535) :
    (later.foldl Cause.receivedAt (c.receivedAt first)).received? = some first := by
  have recorded : (c.receivedAt first).received ≠ 0 := by
    rw [receivedAt_writes c first empty valid]
    exact Nat.succ_ne_zero first
  induction later with
  | nil => exact receivedAt_sets_first c first empty valid
  | cons site later ih =>
    simpa only [List.foldl_cons, receivedAt_preserves_first _ site recorded] using ih

theorem receivedAt_oob_noop (c : Cause) (site : Nat)
    (outOfBounds : 65535 ≤ site) : c.receivedAt site = c := by
  simp [Cause.receivedAt, outOfBounds]

theorem receivedAt_preserves_code_and_site (c : Cause) (site : Nat) :
    (c.receivedAt site).code = c.code ∧ (c.receivedAt site).site = c.site := by
  unfold Cause.receivedAt
  split <;> exact ⟨rfl, rfl⟩

theorem cause_lifecycle_witness :
    Cause.new .R1015 42 = none ∧
    Cause.new .R1009 42 = none ∧
    ∃ c : Cause, Cause.new .R1004 42 = some c ∧
      c.received? = none ∧
      (c.receivedAt 7).received? = some 7 ∧
      ((c.receivedAt 7).receivedAt 99).received? = some 7 ∧
      ((c.receivedAt 7).receivedAt 99).reason = some .R1004 := by
  exact ⟨rfl, rfl, ⟨1004, 0, 42⟩, rfl, rfl, rfl, rfl, by decide⟩

end Formal.Proofs.Trap
