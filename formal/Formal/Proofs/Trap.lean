import Formal.Spec.Trap

set_option maxRecDepth 4096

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

theorem cause_new_site_fits (r : Reason) (site : Nat) (c : Cause)
    (h : Cause.new r site = some c) : c.site < 2^24 := by
  cases hc : r.channel.isCause <;> simp [Cause.new, hc] at h
  rw [← h]
  exact Nat.mod_lt site (by decide : 0 < 2^24)

theorem trap_only_never_cause (r : Reason) (site : Nat)
    (h : r.channel = .Trap) : Cause.new r site = none := by
  simp [Cause.new, h, Channel.isCause]

theorem cause_new_reason_roundtrip (r : Reason) (site : Nat) (c : Cause)
    (h : Cause.new r site = some c) : c.reason = some r := by
  have hc := cause_new_only_cause_channel r site c h
  simp [Cause.new, hc] at h
  simpa [← h, Cause.reason] using reason_code_roundtrip r

private theorem receivedAt_writes (c : Cause) (site : Nat)
    (empty : c.received = 0) (valid : site < 2^24 - 1) :
    c.receivedAt site = { c with received := site + 1 } := by
  have guard : (c.received != 0 || decide (2^24 - 1 ≤ site)) = false := by
    rw [empty]
    exact decide_eq_false (Nat.not_le.mpr valid)
  rw [Cause.receivedAt, guard]
  rfl

theorem receivedAt_sets_first (c : Cause) (site : Nat)
    (empty : c.received = 0) (valid : site < 2^24 - 1) :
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
    (empty : c.received = 0) (valid : first < 2^24 - 1) :
    (later.foldl Cause.receivedAt (c.receivedAt first)).received? = some first := by
  have recorded : (c.receivedAt first).received ≠ 0 := by
    rw [receivedAt_writes c first empty valid]
    exact Nat.succ_ne_zero first
  induction later with
  | nil => exact receivedAt_sets_first c first empty valid
  | cons site later ih =>
    simpa only [List.foldl_cons, receivedAt_preserves_first _ site recorded] using ih

theorem receivedAt_oob_noop (c : Cause) (site : Nat)
    (outOfBounds : 2^24 - 1 ≤ site) : c.receivedAt site = c := by
  simp [Cause.receivedAt, outOfBounds]

theorem receivedAt_preserves_code_and_site (c : Cause) (site : Nat) :
    (c.receivedAt site).code = c.code ∧ (c.receivedAt site).site = c.site := by
  unfold Cause.receivedAt
  split <;> exact ⟨rfl, rfl⟩

theorem cause_pack_unpack (c : Cause)
    (hcode : c.code < 2^16) (hsite : c.site < 2^24)
    (hrec : c.received < 2^24) :
    Cause.unpack (Cause.pack c) = c := by
  cases c with
  | mk code received site =>
    have hsite : site < 2^24 := hsite
    have hrec : received < 2^24 := hrec
    have hcode : code < 2^16 := hcode
    have hm : 0 < 2^24 := by decide
    have hpack : Cause.pack ⟨code, received, site⟩ =
        2^24 * (code * 2^24 + site) + received := by
      simp only [Cause.pack, Nat.mod_eq_of_lt hsite,
        Nat.mod_eq_of_lt hrec]
    have hupper :
        (2^24 * (code * 2^24 + site) + received) / 2^24 =
          code * 2^24 + site := by
      rw [Nat.add_comm, Nat.mul_comm (2^24) (code * 2^24 + site),
        Nat.add_mul_div_right received (code * 2^24 + site) hm,
        Nat.div_eq_of_lt hrec, Nat.zero_add]
    have hrec' :
        (2^24 * (code * 2^24 + site) + received) % 2^24 =
          received := by
      rw [Nat.add_comm, Nat.mul_comm (2^24) (code * 2^24 + site),
        Nat.add_mul_mod_self_right received (code * 2^24 + site) (2^24),
        Nat.mod_eq_of_lt hrec]
    have hcode' : (code * 2^24 + site) / 2^24 = code := by
      rw [Nat.add_comm, Nat.add_mul_div_right site code hm,
        Nat.div_eq_of_lt hsite, Nat.zero_add]
    have hsite' : (code * 2^24 + site) % 2^24 = site := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right site code (2^24),
        Nat.mod_eq_of_lt hsite]
    simp only [Cause.unpack, hpack, hupper, hrec', hcode', hsite']

theorem cause_tag_lossless (c : Cause)
    (hcode : c.code < 2^15) (hsite : c.site < 2^24)
    (hrec : c.received < 2^24) :
    Cause.pack c < 2^63 ∧ Cause.untag (Cause.tag c) = c := by
  have h16 : c.code < 2^16 :=
    Nat.lt_trans hcode (by decide : 2^15 < 2^16)
  have hbound : c.pack < 2^63 := by
    unfold Cause.pack
    have hs : c.site % 2^24 ≤ 2^24 - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide : 0 < 2^24))
    have hr : c.received % 2^24 ≤ 2^24 - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide : 0 < 2^24))
    have hc : c.code * 2^24 ≤ (2^15 - 1) * 2^24 :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hcode)
    have hsum : c.code * 2^24 + c.site % 2^24 ≤
        (2^15 - 1) * 2^24 + (2^24 - 1) :=
      Nat.add_le_add hc hs
    have hupper : c.code * 2^24 + c.site % 2^24 ≤ 2^39 - 1 :=
      Nat.le_trans hsum (by decide)
    have hmul : 2^24 * (c.code * 2^24 + c.site % 2^24) ≤
        2^24 * (2^39 - 1) :=
      Nat.mul_le_mul_left _ hupper
    have htotal : 2^24 * (c.code * 2^24 + c.site % 2^24) +
        c.received % 2^24 ≤ 2^24 * (2^39 - 1) + (2^24 - 1) :=
      Nat.add_le_add hmul hr
    exact Nat.lt_of_le_of_lt htotal (by decide)
  refine ⟨hbound, ?_⟩
  have hdiv (n : Nat) : (n * 2 + 1) / 2 = n := by
    rw [Nat.mul_comm n 2, Nat.add_comm,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    rw [Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_add]
  unfold Cause.tag Cause.untag
  rw [hdiv (Cause.pack c)]
  exact cause_pack_unpack c h16 hsite hrec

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
