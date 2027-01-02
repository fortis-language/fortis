import Formal.Spec.Decimal

namespace Formal.Proofs.Decimal

open Formal.Decimal

/-! ### Helper lemmas -/

private theorem minI128_eq : minI128 = -Int.ofNat (2 ^ 127) := rfl

private theorem maxI128_eq : maxI128 = Int.ofNat (2 ^ 127) - 1 := rfl

private theorem pow10_38_le_maxI128 : Int.ofNat (10 ^ 38) ≤ maxI128 := by
  decide

private theorem inI128_iff (x : Int) : inI128 x = true ↔ minI128 ≤ x ∧ x ≤ maxI128 := by
  simp [inI128]

private theorem checkedI128_eq_some {x y : Int} (h : checkedI128 x = some y) :
    y = x ∧ inI128 x = true := by
  unfold checkedI128 at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · contradiction

private theorem checkedI128_of_inI128 {x : Int} (h : inI128 x = true) :
    checkedI128 x = some x := by
  simp [checkedI128, h]

private theorem pow10_eq_some {n : Nat} {f : Int} (h : pow10 n = some f) :
    n ≤ 38 ∧ f = Int.ofNat (10 ^ n) := by
  unfold pow10 at h
  split at h
  · contradiction
  · rename_i hn
    cases h
    exact ⟨Nat.le_of_not_gt hn, rfl⟩

private theorem pow10_pos {n : Nat} {f : Int} (h : pow10 n = some f) :
    f ≠ 0 := by
  have ⟨_, hf⟩ := pow10_eq_some h
  subst hf
  have hpos : 0 < 10 ^ n := Nat.pow_pos (by decide)
  intro hz
  exact Nat.ne_of_gt hpos (Int.ofNat.inj hz)

private theorem rescale_eq_some {d r : Decimal} {target : Nat}
    (h : d.rescale target = some r) :
    d.scale ≤ target ∧ r.scale = target ∧ inI128 r.units = true ∧
      r.units = d.units * Int.ofNat (10 ^ (target - d.scale)) := by
  unfold Decimal.rescale at h
  split at h
  · contradiction
  · rename_i hge
    cases hp : pow10 (target - d.scale) with
    | none => simp [hp] at h
    | some factor =>
      simp [hp] at h
      cases hc : checkedI128 (d.units * factor) with
      | none => simp [hc] at h
      | some u =>
        simp [hc] at h
        subst r
        have ⟨_, hf⟩ := pow10_eq_some hp
        have ⟨hu, hin⟩ := checkedI128_eq_some hc
        subst factor u
        exact ⟨Nat.le_of_not_lt hge, rfl, hin, rfl⟩

private theorem align_eq_some {a b : Decimal} {au bu : Int} {scale : Nat}
    (h : a.align b = some (au, bu, scale)) :
    scale = max a.scale b.scale ∧
      inI128 au = true ∧ inI128 bu = true ∧
      au = a.units * Int.ofNat (10 ^ (scale - a.scale)) ∧
      bu = b.units * Int.ofNat (10 ^ (scale - b.scale)) := by
  unfold Decimal.align at h
  cases hra : a.rescale (max a.scale b.scale) with
  | none => simp [hra] at h
  | some ra =>
    cases hrb : b.rescale (max a.scale b.scale) with
    | none => simp [hra, hrb] at h
    | some rb =>
      simp [hra, hrb] at h
      rcases h with ⟨hau, hbu, hs⟩
      subst au bu scale
      have ⟨_, _, haina, haeq⟩ := rescale_eq_some hra
      have ⟨_, _, hbinb, hbeq⟩ := rescale_eq_some hrb
      exact ⟨rfl, haina, hbinb, haeq, hbeq⟩

private theorem int_natAbs_le_of_inI128 {x : Int} (h : inI128 x = true) :
    x.natAbs ≤ 2 ^ 127 := by
  have h' := (inI128_iff x).mp h
  have hmin := h'.1
  have hmax := h'.2
  rw [minI128_eq] at hmin
  rw [maxI128_eq] at hmax
  cases x with
  | ofNat n =>
    have hle : Int.ofNat n ≤ Int.ofNat (2 ^ 127) :=
      Int.le_trans hmax (Int.sub_le_self _ (by decide : (0 : Int) ≤ 1))
    exact Int.ofNat_le.mp hle
  | negSucc n =>
    have hrec : Int.negSucc n = -Int.ofNat (n + 1) :=
      (Int.neg_ofNat_succ n).symm
    rw [hrec] at hmin
    have hle : Int.ofNat (n + 1) ≤ Int.ofNat (2 ^ 127) :=
      Int.neg_le_neg_iff.mp hmin
    exact Int.ofNat_le.mp hle

private theorem int_natAbs_lt_of_inI128_ne_min {x : Int}
    (h : inI128 x = true) (hne : x ≠ minI128) :
    x.natAbs ≤ 2 ^ 127 - 1 := by
  have h' := (inI128_iff x).mp h
  have hmin := h'.1
  have hmax := h'.2
  rw [minI128_eq] at hmin
  rw [maxI128_eq] at hmax
  cases x with
  | ofNat n =>
    have hltI : Int.ofNat n < Int.ofNat (2 ^ 127) := Int.le_sub_one_iff.mp hmax
    have hlt : n < 2 ^ 127 := Int.ofNat_lt.mp hltI
    exact Nat.le_sub_one_of_lt hlt
  | negSucc n =>
    have hrec : Int.negSucc n = -Int.ofNat (n + 1) :=
      (Int.neg_ofNat_succ n).symm
    rw [hrec] at hmin
    have hleI : Int.ofNat (n + 1) ≤ Int.ofNat (2 ^ 127) :=
      Int.neg_le_neg_iff.mp hmin
    have hle : n + 1 ≤ 2 ^ 127 := Int.ofNat_le.mp hleI
    have hneq : n + 1 ≠ 2 ^ 127 := by
      intro heq
      apply hne
      rw [minI128_eq, hrec]
      exact congrArg (fun k => -Int.ofNat k) heq
    have hlt : n + 1 < 2 ^ 127 := Nat.lt_of_le_of_ne hle hneq
    exact Nat.le_sub_one_of_lt hlt

private theorem inI128_of_natAbs_le {x : Int} (h : x.natAbs ≤ 2 ^ 127 - 1) :
    inI128 x = true := by
  rw [inI128_iff]
  constructor
  · cases x with
    | ofNat n =>
      rw [minI128_eq]
      exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
        (Int.natCast_nonneg n)
    | negSucc n =>
      have h' : n + 1 ≤ 2 ^ 127 :=
        Nat.le_trans h (Nat.sub_le (2 ^ 127) 1)
      have hrec : Int.negSucc n = -Int.ofNat (n + 1) :=
        (Int.neg_ofNat_succ n).symm
      rw [minI128_eq, hrec]
      exact Int.neg_le_neg_iff.mpr (Int.ofNat_le.mpr h')
  · cases x with
    | ofNat n =>
      have hlt : n < 2 ^ 127 :=
        Nat.lt_of_le_of_lt h (Nat.sub_one_lt (by decide : 2 ^ 127 ≠ 0))
      rw [maxI128_eq]
      exact Int.le_sub_one_of_lt (Int.ofNat_lt.mpr hlt)
    | negSucc n =>
      have hmax_nonneg : (0 : Int) ≤ maxI128 := by
        rw [maxI128_eq]
        exact Int.le_sub_one_of_lt
          (Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0 < 2)))
      exact Int.le_trans (Int.negSucc_le_zero n) hmax_nonneg

private theorem tmod_natAbs_eq (a b : Int) :
    (Int.tmod a b).natAbs = a.natAbs % b.natAbs := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change (-Int.ofNat (m.succ % n)).natAbs = _
      rw [Int.natAbs_neg]
      rfl
    | negSucc n =>
      change (-Int.ofNat (m.succ % n.succ)).natAbs = _
      rw [Int.natAbs_neg]
      rfl

private theorem tmod_natAbs_lt (a b : Int) (hb : b ≠ 0) :
    (Int.tmod a b).natAbs < b.natAbs := by
  have hbabs : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  rw [tmod_natAbs_eq]
  exact Nat.mod_lt a.natAbs hbabs

private theorem tdiv_natAbs_eq (a b : Int) :
    (Int.tdiv a b).natAbs = a.natAbs / b.natAbs := by
  exact Int.natAbs_tdiv a b

private theorem two_pow_127_mod_5 : (2 ^ 127) % 5 = 3 := by
  decide

/-! ### Required theorems -/

theorem pow10_inI128 : ∀ n ≤ 38, inI128 (Int.ofNat (10 ^ n)) = true := by
  intro n hn
  rw [inI128_iff]
  constructor
  · calc minI128 ≤ (0 : Int) := by decide
      _ ≤ Int.ofNat (10 ^ n) := Int.ofNat_le.mpr (Nat.zero_le _)
  · have hle : 10 ^ n ≤ 10 ^ 38 := Nat.pow_le_pow_right (by decide) hn
    have hle' : Int.ofNat (10 ^ n) ≤ Int.ofNat (10 ^ 38) := Int.ofNat_le.mpr hle
    exact Int.le_trans hle' pow10_38_le_maxI128

theorem add_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.add b = some r → r.Valid := by
  intro a b r ha hb h
  unfold Decimal.add at h
  cases hal : a.align b with
  | none => simp [hal] at h
  | some triple =>
    rcases triple with ⟨au, bu, scale⟩
    simp [hal] at h
    cases hc : checkedI128 (au + bu) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      subst r
      have ⟨hs, _, _, _, _⟩ := align_eq_some hal
      have ⟨hu, hin⟩ := checkedI128_eq_some hc
      subst u
      refine ⟨hin, ?_⟩
      dsimp only
      have ha2 := ha.2
      have hb2 := hb.2
      omega

theorem sub_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.sub b = some r → r.Valid := by
  intro a b r ha hb h
  unfold Decimal.sub at h
  cases hal : a.align b with
  | none => simp [hal] at h
  | some triple =>
    rcases triple with ⟨au, bu, scale⟩
    simp [hal] at h
    cases hc : checkedI128 (au - bu) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      subst r
      have ⟨hs, _, _, _, _⟩ := align_eq_some hal
      have ⟨hu, hin⟩ := checkedI128_eq_some hc
      subst u
      refine ⟨hin, ?_⟩
      dsimp only
      have ha2 := ha.2
      have hb2 := hb.2
      omega

theorem mul_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.mul b = some r → r.Valid := by
  intro a b r _ _ h
  unfold Decimal.mul at h
  dsimp only at h
  by_cases hscale : a.scale + b.scale > maxScale
  · simp [hscale] at h
  · simp [hscale] at h
    cases hc : checkedI128 (a.units * b.units) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      rcases h with ⟨_, rfl⟩
      have ⟨hu, hin⟩ := checkedI128_eq_some hc
      subst u
      exact ⟨hin, by dsimp only; omega⟩

theorem rem_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.rem b = some r → r.Valid := by
  intro a b r ha hb h
  unfold Decimal.rem at h
  split at h
  · contradiction
  · cases hal : a.align b with
    | none => simp [hal] at h
    | some triple =>
      rcases triple with ⟨au, bu, scale⟩
      simp [hal] at h
      cases hrem : checkedRemI128 au bu with
      | none => simp [hrem] at h
      | some u =>
        simp [hrem] at h
        subst r
        have ⟨hs, _, hbin, _, _⟩ := align_eq_some hal
        unfold checkedRemI128 at hrem
        split at hrem
        · contradiction
        · rename_i hcond
          cases hrem
          have hbz : bu ≠ 0 := by
            intro hz
            simp [hz] at hcond
          have hlt : (Int.tmod au bu).natAbs < bu.natAbs := tmod_natAbs_lt au bu hbz
          have hble : bu.natAbs ≤ 2 ^ 127 := int_natAbs_le_of_inI128 hbin
          have hin : inI128 (Int.tmod au bu) = true :=
            inI128_of_natAbs_le (by omega)
          have ha2 := ha.2
          have hb2 := hb.2
          exact ⟨hin, by dsimp only; omega⟩

theorem add_exact : ∀ (a b r : Decimal), a.add b = some r →
    r.scale = max a.scale b.scale ∧
      r.units = a.units * Int.ofNat (10 ^ (r.scale - a.scale)) +
                b.units * Int.ofNat (10 ^ (r.scale - b.scale)) := by
  intro a b r h
  unfold Decimal.add at h
  cases hal : a.align b with
  | none => simp [hal] at h
  | some triple =>
    rcases triple with ⟨au, bu, scale⟩
    simp [hal] at h
    cases hc : checkedI128 (au + bu) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      subst r
      have ⟨hs, _, _, hau, hbu⟩ := align_eq_some hal
      have ⟨hu, _⟩ := checkedI128_eq_some hc
      subst u
      exact ⟨hs, by rw [hau, hbu]⟩

theorem sub_exact : ∀ (a b r : Decimal), a.sub b = some r →
    r.scale = max a.scale b.scale ∧
      r.units = a.units * Int.ofNat (10 ^ (r.scale - a.scale)) -
                b.units * Int.ofNat (10 ^ (r.scale - b.scale)) := by
  intro a b r h
  unfold Decimal.sub at h
  cases hal : a.align b with
  | none => simp [hal] at h
  | some triple =>
    rcases triple with ⟨au, bu, scale⟩
    simp [hal] at h
    cases hc : checkedI128 (au - bu) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      subst r
      have ⟨hs, _, _, hau, hbu⟩ := align_eq_some hal
      have ⟨hu, _⟩ := checkedI128_eq_some hc
      subst u
      exact ⟨hs, by rw [hau, hbu]⟩

theorem mul_exact : ∀ (a b r : Decimal), a.mul b = some r →
    r.scale = a.scale + b.scale ∧ r.units = a.units * b.units := by
  intro a b r h
  unfold Decimal.mul at h
  dsimp only at h
  by_cases hscale : a.scale + b.scale > maxScale
  · simp [hscale] at h
  · simp [hscale] at h
    cases hc : checkedI128 (a.units * b.units) with
    | none => simp [hc] at h
    | some u =>
      simp [hc] at h
      rcases h with ⟨_, rfl⟩
      have ⟨hu, _⟩ := checkedI128_eq_some hc
      subst u
      exact ⟨rfl, rfl⟩

theorem div_no_min_div_neg_one : ∀ (a : Int) (scale : Nat),
    8 ≤ scale → scale ≤ maxScale → a * Int.ofNat (10 ^ scale) ≠ minI128 := by
  intro a scale h8 _ heq
  have hnat : (a * Int.ofNat (10 ^ scale)).natAbs = (minI128).natAbs :=
    congrArg Int.natAbs heq
  have hmin : (minI128).natAbs = 2 ^ 127 := by
    rw [minI128_eq, Int.natAbs_neg]
    rfl
  rw [hmin, Int.natAbs_mul] at hnat
  change a.natAbs * 10 ^ scale = 2 ^ 127 at hnat
  have h1 : 1 ≤ scale := Nat.le_trans (by decide : 1 ≤ 8) h8
  have hpow : 10 ^ scale = 10 ^ (scale - 1) * 10 := by
    calc 10 ^ scale = 10 ^ ((scale - 1) + 1) := by rw [Nat.sub_add_cancel h1]
      _ = 10 ^ (scale - 1) * 10 := Nat.pow_succ _ _
  have hmod10 : 10 ^ scale % 5 = 0 := by
    rw [hpow, Nat.mul_mod]
    have h105 : 10 % 5 = 0 := by decide
    rw [h105, Nat.mul_zero]
  have hmod_zero : (a.natAbs * 10 ^ scale) % 5 = 0 := by
    rw [Nat.mul_mod, hmod10, Nat.mul_zero]
  rw [hnat, two_pow_127_mod_5] at hmod_zero
  exact Nat.succ_ne_zero 2 hmod_zero

theorem div_bump_no_overflow : ∀ (numerator b : Int),
    inI128 numerator = true →
    inI128 b = true →
    b ≠ 0 →
    b ≠ minI128 →
    numerator ≠ minI128 →
    let q := Int.tdiv numerator b
    let r := Int.tmod numerator b
    let neg := decide (numerator < 0) != decide (b < 0)
    let left : Int := Int.ofNat r.natAbs
    let whole : Int := Int.ofNat b.natAbs
    let bump : Int := if left ≥ whole - left then (if neg then -1 else 1) else 0
    inI128 (q + bump) = true := by
  intro numerator b hnum hb hbz hbmin hnmin
  intro q r neg left whole bump
  have hN : numerator.natAbs ≤ 2 ^ 127 - 1 := int_natAbs_lt_of_inI128_ne_min hnum hnmin
  have hB_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hbz
  by_cases hB1 : b.natAbs = 1
  · have hr0 : r.natAbs = 0 := by
      have hlt : r.natAbs < b.natAbs := tmod_natAbs_lt numerator b hbz
      rw [hB1] at hlt
      exact Nat.lt_one_iff.mp hlt
    have hbump0 : bump = 0 := by
      simp only [bump, left, whole, hr0, hB1]
      rfl
    have hq_abs : q.natAbs ≤ 2 ^ 127 - 1 := by
      have : q.natAbs = numerator.natAbs / b.natAbs := tdiv_natAbs_eq numerator b
      rw [this, hB1, Nat.div_one]
      exact hN
    rw [hbump0, Int.add_zero]
    exact inI128_of_natAbs_le hq_abs
  · have hB2 : 2 ≤ b.natAbs :=
      Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hB_pos (fun h => hB1 h.symm))
    have hq_abs : q.natAbs ≤ (2 ^ 127 - 1) / 2 := by
      have : q.natAbs = numerator.natAbs / b.natAbs := tdiv_natAbs_eq numerator b
      rw [this]
      calc numerator.natAbs / b.natAbs
          ≤ (2 ^ 127 - 1) / b.natAbs := Nat.div_le_div_right hN
        _ ≤ (2 ^ 127 - 1) / 2 := Nat.div_le_div_left hB2 (by decide)
    have hbump_abs : bump.natAbs ≤ 1 := by
      dsimp only [bump]
      split
      · split <;> decide
      · decide
    have hsum_abs : (q + bump).natAbs ≤ 2 ^ 127 - 1 := by
      have htri : (q + bump).natAbs ≤ q.natAbs + bump.natAbs := Int.natAbs_add_le q bump
      have hbound := Nat.add_le_add hq_abs hbump_abs
      exact Nat.le_trans htri
        (Nat.le_trans hbound (by decide : (2 ^ 127 - 1) / 2 + 1 ≤ 2 ^ 127 - 1))
    exact inI128_of_natAbs_le hsum_abs

theorem divFast_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.divFast b = some r → r.Valid := by
  intro a b r _ _ h
  unfold Decimal.divFast at h
  split at h
  · contradiction
  · rename_i hbz_bool
    have hbu_orig_ne : b.units ≠ 0 := by
      intro hz
      simp [hz] at hbz_bool
    cases hal : a.align b with
    | none => simp [hal] at h
    | some triple =>
      rcases triple with ⟨au, bu, salign⟩
      simp only [hal] at h
      generalize hscale_def : divScale a b = scale at h
      cases hp : pow10 scale with
      | none => simp [hp] at h
      | some factor =>
        simp only [hp] at h
        cases hnum : checkedI128 (au * factor) with
        | none => simp [hnum] at h
        | some numerator =>
          simp only [hnum] at h
          cases hleft : checkedI128 (Int.ofNat (Int.tmod numerator bu).natAbs) with
          | none =>
            rw [hleft] at h
            simp at h
          | some left =>
            cases hwhole : checkedI128 (Int.ofNat bu.natAbs) with
            | none =>
              rw [hleft, hwhole] at h
              simp at h
            | some whole =>
              rw [hleft, hwhole] at h
              simp only [Option.some.injEq] at h
              subst r
              have ⟨_, _, hbin, _, hbeq⟩ := align_eq_some hal
              have ⟨_, hfac⟩ := pow10_eq_some hp
              have ⟨hnum_eq, hnum_in⟩ := checkedI128_eq_some hnum
              have ⟨hleft_eq, _⟩ := checkedI128_eq_some hleft
              have ⟨hwhole_eq, hwhole_in⟩ := checkedI128_eq_some hwhole
              have hscale_lo : 8 ≤ scale := by
                rw [← hscale_def, divScale]
                exact Nat.le_min.mpr ⟨Nat.le_add_left 8 _, by decide⟩
              have hscale_hi : scale ≤ maxScale := by
                rw [← hscale_def, divScale]
                exact Nat.min_le_right _ _
              have hnum_ne_min : numerator ≠ minI128 := by
                rw [hnum_eq, hfac]
                exact div_no_min_div_neg_one au scale hscale_lo hscale_hi
              have hbu_ne_zero : bu ≠ 0 := by
                rw [hbeq]
                have hpow_ne : Int.ofNat (10 ^ (salign - b.scale)) ≠ 0 := by
                  have hpos : 0 < 10 ^ (salign - b.scale) := Nat.pow_pos (by decide)
                  intro hz
                  exact Nat.ne_of_gt hpos (Int.ofNat.inj hz)
                intro hm
                rcases Int.mul_eq_zero.mp hm with h1 | h2
                · exact hbu_orig_ne h1
                · exact hpow_ne h2
              have hbu_ne_min : bu ≠ minI128 := by
                intro hmin
                rw [hmin] at hwhole_in
                have hminabs : minI128.natAbs = 2 ^ 127 := by
                  rw [minI128_eq, Int.natAbs_neg]
                  rfl
                rw [hminabs] at hwhole_in
                have hfalse : inI128 (Int.ofNat (2 ^ 127)) = false := by decide
                rw [hfalse] at hwhole_in
                contradiction
              have hin : inI128 (Int.tdiv numerator bu +
                  if left ≥ whole - left then
                    if (decide (numerator < 0) != decide (bu < 0)) then -1 else 1
                  else 0) = true := by
                rw [hleft_eq, hwhole_eq]
                rw [← hnum_eq] at hnum_in
                exact div_bump_no_overflow numerator bu hnum_in hbin hbu_ne_zero hbu_ne_min hnum_ne_min
              exact ⟨hin, hscale_hi⟩

theorem keyEq_refl : ∀ (d : Decimal), d.Valid → d.keyEq d = true := by
  intro d hd
  have hres : d.rescale d.scale = some d := by
    unfold Decimal.rescale
    simp [pow10, checkedI128_of_inI128 hd.1]
  unfold Decimal.keyEq Decimal.align
  simp [hres]

/-! ### Division gives the exact rounded quotient -/

/-- Division has no answer only for a zero divisor or a rounded quotient out of range. -/
theorem div_none_iff (a b : Decimal) :
    a.div b = none ↔ b.units = 0 ∨ inI128 (divUnits a b) = false := by
  unfold Decimal.div checkedI128
  by_cases hz : b.units = 0
  · simp [hz]
  · cases hin : inI128 (divUnits a b) <;> simp [hz]

theorem div_some_iff (a b r : Decimal) :
    a.div b = some r ↔ b.units ≠ 0 ∧ inI128 (divUnits a b) = true ∧
      r = { units := divUnits a b, scale := divScale a b } := by
  unfold Decimal.div checkedI128
  by_cases hz : b.units = 0
  · simp [hz]
  · cases hin : inI128 (divUnits a b)
    · simp [hz]
    · simp [hz, eq_comm]

theorem div_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.div b = some r → r.Valid := by
  intro a b r _ _ h
  have ⟨_, hin, hr⟩ := (div_some_iff a b r).mp h
  subst hr
  exact ⟨hin, Nat.min_le_right _ _⟩

private theorem addRem_eq {a b m : Nat} (ha : a < m) (hb : b < m) :
    addRem a b m = ((a + b) / m, (a + b) % m) := by
  have ham : a ≤ m := Nat.le_of_lt ha
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  unfold addRem
  by_cases h : m - a ≤ b
  · have ha_sub : a + (m - a) = m := Nat.add_sub_cancel' ham
    have hb_decomp : (m - a) + (b - (m - a)) = b := Nat.add_sub_cancel' h
    have hs : a + b = m + (b - (m - a)) := by
      calc a + b = a + ((m - a) + (b - (m - a))) := by rw [hb_decomp]
        _ = (a + (m - a)) + (b - (m - a)) := by rw [Nat.add_assoc]
        _ = m + (b - (m - a)) := by rw [ha_sub]
    have hlt : b - (m - a) < m :=
      Nat.lt_of_le_of_lt (Nat.sub_le b (m - a)) hb
    rw [ite_eq_left h]
    conv => rhs; rw [hs]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.add_div_left _ hm_pos,
      Nat.div_eq_of_lt hlt]
  · have hb_lt : b < m - a := Nat.lt_of_not_le h
    have hlt : a + b < m := by
      have h1 : a + b < a + (m - a) := Nat.add_lt_add_left hb_lt a
      rwa [Nat.add_sub_cancel' ham] at h1
    rw [ite_eq_right h, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_comm b a]

private theorem div_mod_unique {n m q r : Nat} (hr : r < m) (h : n = m * q + r) :
    n / m = q ∧ n % m = r := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  subst h
  constructor
  · rw [Nat.add_comm (m * q) r, Nat.add_mul_div_left r q hm,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem nextDigit_eq {r m : Nat} (hr : r < m) :
    nextDigit r m = (r * 10 / m, r * 10 % m) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  unfold nextDigit
  rw [addRem_eq hr hr]
  have l2 := Nat.mod_lt (r + r) hm
  have e2 := Nat.div_add_mod (r + r) m
  generalize (r + r) / m = c2 at *
  generalize (r + r) % m = r2 at *
  dsimp only
  rw [addRem_eq l2 l2]
  have l4 := Nat.mod_lt (r2 + r2) hm
  have e4 := Nat.div_add_mod (r2 + r2) m
  generalize (r2 + r2) / m = c4 at *
  generalize (r2 + r2) % m = r4 at *
  dsimp only
  rw [addRem_eq l4 l4]
  have l8 := Nat.mod_lt (r4 + r4) hm
  have e8 := Nat.div_add_mod (r4 + r4) m
  generalize (r4 + r4) / m = c8 at *
  generalize (r4 + r4) % m = r8 at *
  dsimp only
  rw [addRem_eq l8 l2]
  have la := Nat.mod_lt (r8 + r2) hm
  have ea := Nat.div_add_mod (r8 + r2) m
  generalize (r8 + r2) / m = ca at *
  generalize (r8 + r2) % m = ra at *
  dsimp only
  have key : r * 10 = m * (c2 * 5 + c4 * 2 + c8 + ca) + ra := by
    have h1 : m * (c2 * 5 + c4 * 2 + c8 + ca) =
        m * c2 * 5 + m * c4 * 2 + m * c8 + m * ca := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    have h2 : r + r = m * c2 + r2 := e2.symm
    have h4 : r2 + r2 = m * c4 + r4 := e4.symm
    have h8 : r4 + r4 = m * c8 + r8 := e8.symm
    have ha' : r8 + r2 = m * ca + ra := ea.symm
    have h5 : ∀ x : Nat, 5 * x = 2 * (x + x) + x := by
      intro x
      have hconst : (5 : Nat) = 2 + 2 + 1 := by decide
      rw [hconst, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add 2 x x]
    calc r * 10 = 5 * (r + r) := by
          have h10 : (10 : Nat) = 5 + 5 := by decide
          rw [h10, Nat.mul_add, Nat.mul_comm r 5, ← Nat.mul_add]
      _ = 5 * (m * c2 + r2) := by rw [h2]
      _ = 5 * (m * c2) + 5 * r2 := by rw [Nat.mul_add]
      _ = m * c2 * 5 + 5 * r2 := by rw [Nat.mul_comm 5 (m * c2)]
      _ = m * c2 * 5 + (2 * (r2 + r2) + r2) := by rw [h5 r2]
      _ = m * c2 * 5 + (2 * (m * c4 + r4) + r2) := by rw [h4]
      _ = m * c2 * 5 + (2 * (m * c4) + 2 * r4 + r2) := by rw [Nat.mul_add]
      _ = m * c2 * 5 + (m * c4 * 2 + 2 * r4 + r2) := by rw [Nat.mul_comm 2 (m * c4)]
      _ = m * c2 * 5 + (m * c4 * 2 + (r4 + r4) + r2) := by rw [Nat.two_mul r4]
      _ = m * c2 * 5 + (m * c4 * 2 + (m * c8 + r8) + r2) := by rw [h8]
      _ = ((m * c2 * 5 + m * c4 * 2) + m * c8) + r8 + r2 := by
          rw [← Nat.add_assoc (m * c2 * 5) (m * c4 * 2 + (m * c8 + r8)) r2,
            ← Nat.add_assoc (m * c2 * 5) (m * c4 * 2) (m * c8 + r8),
            ← Nat.add_assoc (m * c2 * 5 + m * c4 * 2) (m * c8) r8]
      _ = ((m * c2 * 5 + m * c4 * 2) + m * c8) + (m * ca + ra) := by
          rw [Nat.add_assoc ((m * c2 * 5 + m * c4 * 2) + m * c8) r8 r2, ha']
      _ = (((m * c2 * 5 + m * c4 * 2) + m * c8) + m * ca) + ra := by
          rw [← Nat.add_assoc ((m * c2 * 5 + m * c4 * 2) + m * c8) (m * ca) ra]
      _ = m * (c2 * 5 + c4 * 2 + c8 + ca) + ra := by rw [h1]
  have ⟨hq, hr'⟩ := div_mod_unique la key
  rw [hq, hr']

private theorem step_div_mod {n m : Nat} (hm : 0 < m) :
    n * 10 / m = n / m * 10 + n % m * 10 / m ∧ n * 10 % m = n % m * 10 % m := by
  apply div_mod_unique (Nat.mod_lt _ hm)
  have h1 := Nat.div_add_mod n m
  have h2 := Nat.div_add_mod (n % m * 10) m
  calc n * 10 = (m * (n / m) + n % m) * 10 := by rw [h1]
    _ = m * (n / m) * 10 + n % m * 10 := by rw [Nat.add_mul]
    _ = m * (n / m) * 10 +
          (m * (n % m * 10 / m) + n % m * 10 % m) := by
        conv => lhs; rw [← h2]
    _ = (m * (n / m) * 10 + m * (n % m * 10 / m)) + n % m * 10 % m := by
        rw [← Nat.add_assoc (m * (n / m) * 10) (m * (n % m * 10 / m))
          (n % m * 10 % m)]
    _ = m * (n / m * 10 + n % m * 10 / m) + n % m * 10 % m := by
        rw [Nat.mul_assoc, ← Nat.mul_add]

/-- The long division gives the exact quotient and remainder, and stops only
when the quotient does not fit in 128 bits. -/
theorem longDiv_eq {m : Nat} (hm : 0 < m) : ∀ (steps n : Nat), n / m < 2 ^ 128 →
    longDiv m steps (n / m) (n % m) =
      if n * 10 ^ steps / m < 2 ^ 128 then some (n * 10 ^ steps / m, n * 10 ^ steps % m)
      else none := by
  intro steps
  induction steps with
  | zero =>
    intro n hn
    rw [Nat.pow_zero, Nat.mul_one, ite_eq_left hn]
    rfl
  | succ k ih =>
    intro n _
    have hpow : n * 10 ^ (k + 1) = n * 10 * 10 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, Nat.mul_assoc]
    unfold longDiv
    rw [nextDigit_eq (Nat.mod_lt n hm)]
    dsimp only
    rw [← (step_div_mod hm).1, ← (step_div_mod hm).2, hpow]
    by_cases hfit : n * 10 / m < 2 ^ 128
    · rw [ite_eq_left hfit]
      exact ih (n * 10) hfit
    · have hge0 : 2 ^ 128 ≤ n * 10 / m := Nat.le_of_not_gt hfit
      have hle : n * 10 / m ≤ n * 10 * 10 ^ k / m :=
        Nat.div_le_div_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      have hge : 2 ^ 128 ≤ n * 10 * 10 ^ k / m := Nat.le_trans hge0 hle
      rw [ite_eq_right hfit, ite_eq_right (Nat.not_lt.mpr hge)]

private theorem checked_signed_large (neg : Bool) {size : Nat} (h : 2 ^ 128 ≤ size) :
    checkedI128 (signed neg size) = none := by
  have hout : inI128 (signed neg size) = false := by
    cases hc : inI128 (signed neg size) with
    | false => rfl
    | true =>
      have hb := int_natAbs_le_of_inI128 hc
      have hs : (signed neg size).natAbs = size := by
        cases neg <;> simp [signed]
      rw [hs] at hb
      exact absurd (Nat.le_trans h hb) (by decide : ¬ 2 ^ 128 ≤ 2 ^ 127)
  simp [checkedI128, hout]

private theorem div_le_self_clean (n k : Nat) : n / k ≤ n := by
  cases k with
  | zero =>
    rw [Nat.div_zero]
    exact Nat.zero_le n
  | succ j =>
    have hq : n / (j + 1) ≤ (j + 1) * (n / (j + 1)) := by
      have h1 : n / (j + 1) ≤ (n / (j + 1)) * (j + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
      rw [Nat.mul_comm (n / (j + 1)) (j + 1)] at h1
      exact h1
    have hdm := Nat.div_add_mod n (j + 1)
    have h2 : (j + 1) * (n / (j + 1)) ≤ n := by
      have hle := Nat.le_add_right ((j + 1) * (n / (j + 1))) (n % (j + 1))
      rw [hdm] at hle
      exact hle
    exact Nat.le_trans hq h2

private theorem sub_le_self_iff_two_le_mul {m r : Nat} (hr : r < m) :
    m - r ≤ r ↔ m ≤ 2 * r := by
  constructor
  · intro h
    have hrm : r ≤ m := Nat.le_of_lt hr
    have h1 : r + (m - r) ≤ r + r := Nat.add_le_add_left h r
    rw [Nat.add_sub_cancel' hrm] at h1
    rwa [Nat.two_mul]
  · intro h
    have h2 : m ≤ r + r := by
      rwa [Nat.two_mul] at h
    have h3 : m - r ≤ (r + r) - r := Nat.sub_le_sub_right h2 r
    rwa [Nat.add_sub_cancel] at h3

/-- The long division of the compiler is the rule of the language. -/
theorem divSlow_eq_div (a b : Decimal) (ha : a.Valid) (hb : b.units ≠ 0) :
    a.divSlow b = a.div b := by
  have hm : 0 < b.units.natAbs := Int.natAbs_pos.mpr hb
  have hsmall : a.units.natAbs / b.units.natAbs < 2 ^ 128 := by
    have h1 := div_le_self_clean a.units.natAbs b.units.natAbs
    have h2 := int_natAbs_le_of_inI128 ha.1
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide : 2 ^ 127 < 2 ^ 128)
  unfold Decimal.divSlow Decimal.div divUnits roundedDiv
  simp only [hb, decide_false, Bool.false_eq_true, ite_false]
  rw [longDiv_eq hm _ _ hsmall]
  generalize a.units.natAbs * 10 ^ (divScale a b + b.scale - a.scale) = n
  generalize hneg : (decide (a.units < 0) != decide (b.units < 0)) = neg
  have hlt := Nat.mod_lt n hm
  have hround : (if b.units.natAbs - n % b.units.natAbs ≤ n % b.units.natAbs then 1 else 0) =
      (if b.units.natAbs ≤ 2 * (n % b.units.natAbs) then 1 else 0) := by
    have hiff := sub_le_self_iff_two_le_mul hlt
    by_cases h : b.units.natAbs ≤ 2 * (n % b.units.natAbs)
    · have h' : b.units.natAbs - n % b.units.natAbs ≤ n % b.units.natAbs := hiff.mpr h
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬ b.units.natAbs - n % b.units.natAbs ≤ n % b.units.natAbs :=
        fun hh => h (hiff.mp hh)
      rw [ite_eq_right h', ite_eq_right h]
  by_cases hfit : n / b.units.natAbs < 2 ^ 128
  · rw [ite_eq_left hfit]
    dsimp only
    rw [hround]
    generalize n / b.units.natAbs +
      (if b.units.natAbs ≤ 2 * (n % b.units.natAbs) then 1 else 0) = size
    by_cases hs : size < 2 ^ 128
    · rw [ite_eq_left hs]
    · rw [ite_eq_right hs, checked_signed_large neg (Nat.le_of_not_gt hs)]
  · have hge : 2 ^ 128 ≤ n / b.units.natAbs := Nat.le_of_not_gt hfit
    have hge' : 2 ^ 128 ≤ n / b.units.natAbs +
        (if b.units.natAbs ≤ 2 * (n % b.units.natAbs) then 1 else 0) :=
      Nat.le_trans hge (Nat.le_add_right _ _)
    rw [ite_eq_right hfit, checked_signed_large neg hge']

private theorem mul_mod_mul_right_clean (n m c : Nat) (hc : 0 < c) :
    n * c % (m * c) = n % m * c := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.zero_mul, Nat.mod_zero]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hlt : n % m * c < m * c :=
      Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n hmpos) hc
    have hdecomp : n * c = (m * c) * (n / m) + n % m * c := by
      have h1 := Nat.div_add_mod n m
      calc n * c = (m * (n / m) + n % m) * c := by rw [h1]
        _ = m * (n / m) * c + n % m * c := by rw [Nat.add_mul]
        _ = (m * c) * (n / m) + n % m * c := by
            rw [Nat.mul_assoc, Nat.mul_comm (n / m) c, ← Nat.mul_assoc]
    exact (div_mod_unique hlt hdecomp).2

private theorem roundedDiv_scale (n m c : Nat) (hc : 0 < c) :
    roundedDiv (n * c) (m * c) = roundedDiv n m := by
  unfold roundedDiv
  rw [Nat.mul_div_mul_right n m hc, mul_mod_mul_right_clean n m c hc]
  have hi : m * c ≤ 2 * (n % m * c) ↔ m ≤ 2 * (n % m) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right_iff hc
  by_cases h : m ≤ 2 * (n % m)
  · rw [ite_eq_left h, ite_eq_left (hi.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun x => h (hi.mp x))]

private theorem mul_pos_neg_iff (x : Int) (c : Nat) (hc : 0 < c) :
    decide (x * Int.ofNat c < 0) = decide (x < 0) := by
  have hc' : (0 : Int) < Int.ofNat c := Int.ofNat_lt.mpr hc
  by_cases h : x < 0
  · have hmul : x * Int.ofNat c < 0 := Int.mul_neg_of_neg_of_pos h hc'
    rw [decide_eq_true hmul, decide_eq_true h]
  · have h0 : 0 ≤ x := Int.not_lt.mp h
    have hmul : 0 ≤ x * Int.ofNat c := Int.mul_nonneg h0 (Int.le_of_lt hc')
    have h1 : ¬ x * Int.ofNat c < 0 := Int.not_lt.mpr hmul
    rw [decide_eq_false h1, decide_eq_false h]

private theorem tdiv_signed (n m : Int) :
    Int.tdiv n m = signed (decide (n < 0) != decide (m < 0)) (n.natAbs / m.natAbs) := by
  cases n with
  | ofNat x =>
    cases m with
    | ofNat y =>
      have hx : ¬ Int.ofNat x < 0 := Int.not_lt.mpr (Int.natCast_nonneg x)
      have hy : ¬ Int.ofNat y < 0 := Int.not_lt.mpr (Int.natCast_nonneg y)
      rw [decide_eq_false hx, decide_eq_false hy]
      rfl
    | negSucc y =>
      have hx : ¬ Int.ofNat x < 0 := Int.not_lt.mpr (Int.natCast_nonneg x)
      have hy : Int.negSucc y < 0 := Int.negSucc_lt_zero y
      rw [decide_eq_false hx, decide_eq_true hy]
      rfl
  | negSucc x =>
    cases m with
    | ofNat y =>
      have hx : Int.negSucc x < 0 := Int.negSucc_lt_zero x
      have hy : ¬ Int.ofNat y < 0 := Int.not_lt.mpr (Int.natCast_nonneg y)
      rw [decide_eq_true hx, decide_eq_false hy]
      rfl
    | negSucc y =>
      have hx : Int.negSucc x < 0 := Int.negSucc_lt_zero x
      have hy : Int.negSucc y < 0 := Int.negSucc_lt_zero y
      rw [decide_eq_true hx, decide_eq_true hy]
      rfl

/-- When the short path of the compiler gives an answer, it is the rule's. -/
theorem divFast_eq_div (a b r : Decimal) (ha : a.Valid) (hb : b.Valid)
    (h : a.divFast b = some r) : a.div b = some r := by
  have hvalid := divFast_valid a b r ha hb h
  unfold Decimal.divFast at h
  split at h
  · contradiction
  · rename_i hz
    have hbz : b.units ≠ 0 := by
      intro hzero
      simp [hzero] at hz
    cases hal : a.align b with
    | none => simp [hal] at h
    | some triple =>
      rcases triple with ⟨au, bu, top⟩
      simp only [hal] at h
      cases hp : pow10 (divScale a b) with
      | none => simp [hp] at h
      | some factor =>
        simp only [hp] at h
        cases hnum : checkedI128 (au * factor) with
        | none => simp [hnum] at h
        | some numerator =>
          simp only [hnum] at h
          cases hleft : checkedI128 (Int.ofNat (Int.tmod numerator bu).natAbs) with
          | none => rw [hleft] at h; simp at h
          | some left =>
            cases hwhole : checkedI128 (Int.ofNat bu.natAbs) with
            | none => rw [hleft, hwhole] at h; simp at h
            | some whole =>
              rw [hleft, hwhole] at h
              simp only [Option.some.injEq] at h
              have ⟨htop, _, _, hau, hbu⟩ := align_eq_some hal
              have ⟨_, hfac⟩ := pow10_eq_some hp
              have ⟨hnum_eq, _⟩ := checkedI128_eq_some hnum
              have ⟨hleft_eq, _⟩ := checkedI128_eq_some hleft
              have ⟨hwhole_eq, _⟩ := checkedI128_eq_some hwhole
              have hsa := ha.2
              have hsb := hb.2
              have hroom : a.scale ≤ divScale a b := by
                unfold divScale
                exact Nat.le_min.mpr ⟨by
                  have := Nat.le_max_left a.scale b.scale
                  exact Nat.le_trans this (Nat.le_add_right _ 8), hsa⟩
              have hmax_a := Nat.le_max_left a.scale b.scale
              have hmax_b := Nat.le_max_right a.scale b.scale
              rw [← htop] at hmax_a hmax_b
              have hc : 0 < 10 ^ (top - b.scale) := Nat.pow_pos (by decide)
              have hnum' : numerator =
                  a.units * Int.ofNat (10 ^ (top - a.scale + divScale a b)) := by
                rw [hnum_eq, hau, hfac, Int.mul_assoc]
                congr 1
                rw [Nat.pow_add]
                rfl
              have hnabs : numerator.natAbs =
                  a.units.natAbs * 10 ^ (divScale a b + b.scale - a.scale) *
                    10 ^ (top - b.scale) := by
                rw [hnum', Int.natAbs_mul, Nat.mul_assoc, ← Nat.pow_add]
                have he : top - a.scale + divScale a b =
                    divScale a b + b.scale - a.scale + (top - b.scale) := by
                  rcases Nat.le_total a.scale b.scale with hAB | hBA
                  · have hT : top = b.scale := by
                      rw [htop, Nat.max_eq_right hAB]
                    calc top - a.scale + divScale a b
                        = b.scale - a.scale + divScale a b := by rw [hT]
                      _ = divScale a b + (b.scale - a.scale) :=
                          Nat.add_comm (b.scale - a.scale) (divScale a b)
                      _ = divScale a b + b.scale - a.scale :=
                          (Nat.add_sub_assoc hAB (divScale a b)).symm
                      _ = divScale a b + b.scale - a.scale +
                            (top - b.scale) := by
                          rw [hT, Nat.sub_self, Nat.add_zero]
                  · have hT : top = a.scale := by
                      rw [htop, Nat.max_eq_left hBA]
                    calc top - a.scale + divScale a b
                        = a.scale - a.scale + divScale a b := by rw [hT]
                      _ = divScale a b := by rw [Nat.sub_self, Nat.zero_add]
                      _ = divScale a b + b.scale - a.scale + (top - b.scale) := by
                          rw [hT, Nat.sub_add_comm hroom, Nat.add_assoc,
                            Nat.add_sub_cancel' hBA, Nat.sub_add_cancel hroom]
                rw [he]
                rfl
              have hbabs : bu.natAbs = b.units.natAbs * 10 ^ (top - b.scale) := by
                rw [hbu, Int.natAbs_mul]
                rfl
              have hnneg : decide (numerator < 0) = decide (a.units < 0) := by
                rw [hnum']
                exact mul_pos_neg_iff _ _ (Nat.pow_pos (by decide))
              have hbneg : decide (bu < 0) = decide (b.units < 0) := by
                rw [hbu]
                exact mul_pos_neg_iff _ _ hc
              have hbu_pos : 0 < bu.natAbs := by
                rw [hbabs]
                exact Nat.mul_pos (Int.natAbs_pos.mpr hbz) hc
              have hunits : divUnits a b = r.units := by
                rw [← h]
                dsimp only
                unfold divUnits
                rw [← roundedDiv_scale _ _ _ hc, ← hnabs, ← hbabs, ← hnneg, ← hbneg,
                  tdiv_signed, hleft_eq, hwhole_eq, tmod_natAbs_eq]
                unfold roundedDiv
                have hlt := Nat.mod_lt numerator.natAbs hbu_pos
                generalize (decide (numerator < 0) != decide (bu < 0)) = neg
                generalize numerator.natAbs / bu.natAbs = q
                generalize numerator.natAbs % bu.natAbs = rest at *
                by_cases hup : bu.natAbs ≤ 2 * rest
                · have hup' : Int.ofNat rest ≥ Int.ofNat bu.natAbs - Int.ofNat rest := by
                    have hupN : bu.natAbs ≤ rest + rest := by
                      rwa [Nat.two_mul] at hup
                    have hleI : Int.ofNat bu.natAbs ≤
                        Int.ofNat rest + Int.ofNat rest := Int.ofNat_le.mpr hupN
                    exact Int.sub_left_le_of_le_add hleI
                  rw [ite_eq_left hup, ite_eq_left hup']
                  cases neg with
                  | false =>
                    simp only [signed, Bool.false_eq_true, ite_false]
                    rfl
                  | true =>
                    simp only [signed, ite_true]
                    have h1 : Int.ofNat (q + 1) = Int.ofNat q + (1 : Int) := rfl
                    rw [h1, Int.neg_add]
                · have hup' : ¬ Int.ofNat rest ≥ Int.ofNat bu.natAbs - Int.ofNat rest := by
                    have hltN : 2 * rest < bu.natAbs := Nat.lt_of_not_le hup
                    have hltN' : rest + rest < bu.natAbs := by
                      rwa [Nat.two_mul] at hltN
                    have hltI : Int.ofNat rest + Int.ofNat rest < Int.ofNat bu.natAbs :=
                      Int.ofNat_lt.mpr hltN'
                    have hgt : Int.ofNat rest < Int.ofNat bu.natAbs - Int.ofNat rest :=
                      Int.lt_sub_left_of_add_lt hltI
                    exact Int.not_le_of_gt hgt
                  rw [ite_eq_right hup, ite_eq_right hup', Nat.add_zero, Int.add_zero]
              apply (div_some_iff a b r).mpr
              refine ⟨hbz, ?_, ?_⟩
              · rw [hunits]
                exact hvalid.1
              · rw [hunits, ← h]

/-- What the compiler runs is the rule of the language for all valid operands. -/
theorem divRun_eq_div (a b : Decimal) (ha : a.Valid) (hb : b.Valid) :
    a.divRun b = a.div b := by
  unfold Decimal.divRun
  by_cases hz : b.units = 0
  · simp [hz, Decimal.div]
  · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
    cases hf : a.divFast b with
    | none => exact divSlow_eq_div a b ha hz
    | some r => exact (divFast_eq_div a b r ha hb hf).symm

/-! ### Negative counterexamples and concrete witnesses -/

theorem div_by_zero_none :
    ({ units := 100, scale := 2 } : Decimal).div { units := 0, scale := 2 } = none := by
  decide

theorem rem_by_zero_none :
    ({ units := 100, scale := 2 } : Decimal).rem { units := 0, scale := 2 } = none := by
  decide

theorem mul_scale_overflow_none :
    ({ units := 1, scale := 20 } : Decimal).mul { units := 1, scale := 20 } = none := by
  decide

theorem div_min_divisor_rounds_to_zero :
    ({ units := 1, scale := 0 } : Decimal).div { units := minI128, scale := 0 } =
      some { units := 0, scale := 8 } := by
  decide

/-- The quotient fits although the aligned dividend does not. -/
theorem div_wide_witness :
    ({ units := 33333333333333333333, scale := 28 } : Decimal).divFast { units := 3, scale := 0 } = none ∧
    ({ units := 33333333333333333333, scale := 28 } : Decimal).divRun { units := 3, scale := 0 } =
      some { units := 11111111111111111111, scale := 28 } := by
  decide

theorem add_tenth_fifth_exact :
    ({ units := 10, scale := 2 } : Decimal).add { units := 20, scale := 2 } =
      some { units := 30, scale := 2 } := by
  decide

theorem div_half_away_from_zero_witness :
    ({ units := 1, scale := 0 } : Decimal).div { units := 200000000, scale := 0 } =
      some { units := 1, scale := 8 } ∧
    ({ units := -1, scale := 0 } : Decimal).div { units := 200000000, scale := 0 } =
      some { units := -1, scale := 8 } := by
  decide

private theorem twoPow_pos (e : Nat) : 0 < 2 ^ e := Nat.pow_pos (by decide)

private theorem bitLen_bounds {n : Nat} (h : n ≠ 0) :
    2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
  have hb : bitLen n = Nat.log2 n + 1 := by simp [bitLen, h]
  constructor
  · rw [hb]
    have hsub : Nat.log2 n + 1 - 1 = Nat.log2 n := by omega
    rw [hsub]
    exact Nat.log2_self_le h
  · rw [hb]
    exact Nat.lt_log2_self

private theorem bitLen_eq_of_bounds {x lo : Nat}
    (hlo : 2 ^ lo ≤ x) (hhi : x < 2 ^ (lo + 1)) : bitLen x = lo + 1 := by
  have hx : x ≠ 0 := by
    intro hz
    subst hz
    have hp : 0 < 2 ^ lo := twoPow_pos lo
    omega
  have hlog : Nat.log2 x = lo := (Nat.log2_eq_iff hx).2 ⟨hlo, by simpa using hhi⟩
  simp [bitLen, hx, hlog]

private theorem div_mod_add_mul (a u c : Nat) (_hu : 0 < u) (hc : c < u) :
    (a * u + c) / u = a ∧ (a * u + c) % u = c := by
  constructor
  · have hcomm : a * u + c = c + u * a := by
      rw [Nat.mul_comm u a, Nat.add_comm]
    rw [hcomm, Nat.add_mul_div_left c a _hu, Nat.div_eq_of_lt hc]
    simp
  · have hcomm : a * u + c = c + u * a := by
      rw [Nat.mul_comm u a, Nat.add_comm]
    rw [hcomm, Nat.add_mul_mod_self_left c u a, Nat.mod_eq_of_lt hc]

private theorem mul_add_lt_mul (u b h r : Nat) (_hu : 0 < u) (hr : r < u)
    (hbh : b < h) : b * u + r < h * u := by
  have h1 : b + 1 ≤ h := by omega
  have h2 : (b + 1) * u ≤ h * u := Nat.mul_le_mul_right u h1
  have h3 : b * u + r < b * u + u := Nat.add_lt_add_left hr (b * u)
  have h4 : b * u + u = (b + 1) * u := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem mul_add_gt_mul (u b h r : Nat) (hu : 0 < u) (hbh : h < b) :
    h * u < b * u + r := by
  have h2 : h * u < b * u := Nat.mul_lt_mul_of_pos_right hbh hu
  omega

private theorem mul_add_gt_iff (u b h r : Nat) (hu : 0 < u) (hr : r < u) :
    h * u < b * u + r ↔ h < b ∨ (h = b ∧ r ≠ 0) := by
  by_cases hb : h < b
  · constructor
    · intro _; exact Or.inl hb
    · intro _; exact mul_add_gt_mul u b h r hu hb
  · have hle : b ≤ h := by omega
    by_cases heq : b = h
    · subst heq
      constructor
      · intro hlt
        exact Or.inr ⟨rfl, by omega⟩
      · intro hc
        rcases hc with hlt | ⟨_, hrne⟩
        · omega
        · have hpos : 0 < r := by omega
          omega
    · have hlt : b < h := by omega
      have hsmall := mul_add_lt_mul u b h r hu hr hlt
      constructor
      · intro hgt; omega
      · intro hc
        rcases hc with hlt' | ⟨heq', _⟩
        · omega
        · omega

private theorem even_add_one_ne {b h : Nat} (hb : b % 2 = 0) (hh : h % 2 = 0) :
    b + 1 ≠ h := by
  rcases Nat.dvd_iff_mod_eq_zero.mpr hb with ⟨b', rfl⟩
  rcases Nat.dvd_iff_mod_eq_zero.mpr hh with ⟨h', rfl⟩
  omega

private theorem even_succ_lt {b D : Nat} (hb : b < D)
    (hbe : b % 2 = 0) (hDe : D % 2 = 0) : b + 1 < D := by
  rcases Nat.dvd_iff_mod_eq_zero.mpr hbe with ⟨b', rfl⟩
  rcases Nat.dvd_iff_mod_eq_zero.mpr hDe with ⟨D', rfl⟩
  have hb' : b' < D' := (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp hb
  omega

private theorem mul_add_eq_iff (u b h r : Nat) (hu : 0 < u) (hr : r < u) :
    b * u + r = h * u ↔ b = h ∧ r = 0 := by
  constructor
  · intro he
    by_cases hlt : b < h
    · have := mul_add_lt_mul u b h r hu hr hlt
      omega
    · by_cases hgt : h < b
      · have := mul_add_gt_mul u b h r hu hgt
        omega
      · have hbh : b = h := by omega
        subst hbh
        omega
  · intro hc
    rcases hc with ⟨rfl, rfl⟩
    simp

private theorem twoPow_even_aux {e : Nat} (he : 1 ≤ e) : (2 ^ e) % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_mod_right 2 (2 ^ j)

private theorem mod_two_mul_add (a D b : Nat) (hD : D % 2 = 0) :
    (a * D + b) % 2 = b % 2 := by
  have hdvd : 2 ∣ D := Nat.dvd_iff_mod_eq_zero.mpr hD
  rcases hdvd with ⟨c, rfl⟩
  have h1 : a * (2 * c) = 2 * (a * c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
  have heq : a * (2 * c) + b = b + 2 * (a * c) := by
    rw [h1, Nat.add_comm]
  rw [heq, Nat.add_mul_mod_self_left]

private theorem roundDrop_sticky_step (top r k d : Nat)
    (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hr : r < 2 ^ k) :
    roundDrop (top * 2 ^ k + r) (d + k) =
      roundDrop (if decide (r ≠ 0) && decide (top % 2 = 0) then top + 1 else top) d
        * 2 ^ k := by
  let u : Nat := 2 ^ k
  have hu_def : u = 2 ^ k := rfl
  let D : Nat := 2 ^ d
  have hD_def : D = 2 ^ d := rfl
  let h : Nat := 2 ^ (d - 1)
  have hh_def : h = 2 ^ (d - 1) := rfl
  have hu_pos : 0 < u := twoPow_pos k
  have hD_pos : 0 < D := twoPow_pos d
  have hD_even : D % 2 = 0 := hD_def ▸ twoPow_even_aux (by omega)
  have hh_even : h % 2 = 0 := hh_def ▸ twoPow_even_aux (by omega)
  have hDk_u : D * u = 2 ^ (d + k) := by
    rw [hD_def, hu_def, ← Nat.pow_add]
  have hhalf_u : h * u = 2 ^ (d + k - 1) := by
    rw [hh_def, hu_def, ← Nat.pow_add]
    congr 1
    omega
  have hd_ne : d ≠ 0 := by omega
  have hdk_ne : d + k ≠ 0 := by omega
  let a : Nat := top / D
  let b : Nat := top % D
  have htop : top = a * D + b := by
    have := Nat.div_add_mod top D
    rw [Nat.mul_comm] at this
    exact this.symm
  have hb_lt : b < D := Nat.mod_lt top hD_pos
  have hc_lt : b * u + r < D * u := by
    have hb1 : b + 1 ≤ D := by omega
    have hle : (b + 1) * u ≤ D * u := Nat.mul_le_mul_right u hb1
    have hlt : b * u + r < b * u + u := Nat.add_lt_add_left hr (b * u)
    have heq : b * u + u = (b + 1) * u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hm_eq : top * u + r = a * (D * u) + (b * u + r) := by
    rw [htop, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hU_pos : 0 < D * u := Nat.mul_pos hD_pos hu_pos
  have hm_div : (top * u + r) / (D * u) = a := by
    rw [hm_eq]
    exact (div_mod_add_mul a (D * u) (b * u + r) hU_pos hc_lt).1
  have hm_mod : (top * u + r) % (D * u) = b * u + r := by
    rw [hm_eq]
    exact (div_mod_add_mul a (D * u) (b * u + r) hU_pos hc_lt).2
  have hodd_formula_top : roundDrop top d =
      (a + if (decide (b > h) || (decide (b = h) && decide (a % 2 = 1))) = true
        then 1 else 0) * D := by
    simp only [roundDrop, hd_ne, ← hD_def, ← hh_def]
    rw [show top / D = a from rfl, show top % D = b from rfl]
    simp
  have hm_formula : roundDrop (top * 2 ^ k + r) (d + k) =
      (a + if (decide (b * u + r > h * u) ||
            (decide (b * u + r = h * u) && decide (a % 2 = 1))) = true
          then 1 else 0) * (D * u) := by
    simp only [roundDrop, hdk_ne, ← hDk_u, ← hhalf_u, ← hu_def]
    rw [hm_div, hm_mod]
    simp
  by_cases hr0 : r = 0
  · have hodd : (if (decide (r ≠ 0) && decide (top % 2 = 0)) = true then top + 1 else top) = top := by
      simp [hr0]
    rw [hodd, hm_formula, hodd_formula_top]
    subst r
    simp only [Nat.add_zero]
    have hgt : (b * u > h * u) ↔ b > h := by
      simp only [gt_iff_lt]
      have := mul_add_gt_iff u b h 0 hu_pos hr
      simpa using this
    have heq : (b * u = h * u) ↔ b = h := by
      have := mul_add_eq_iff u b h 0 hu_pos hr
      simpa using this
    simp only [hgt, heq]
    rw [Nat.mul_assoc]
  · by_cases hpar : top % 2 = 0
    · have hodd : (if (decide (r ≠ 0) && decide (top % 2 = 0)) = true then top + 1 else top) = top + 1 := by
        simp [hr0, hpar]
      rw [hodd, hm_formula]
      have hpar_b : b % 2 = 0 := by
        have := mod_two_mul_add a D b hD_even
        rw [← htop, hpar] at this
        exact this.symm
      have hb1_lt : b + 1 < D := even_succ_lt hb_lt hpar_b hD_even
      have htop1 : top + 1 = a * D + (b + 1) := by omega
      have hodd_div : (top + 1) / D = a := by
        rw [htop1]
        exact (div_mod_add_mul a D (b + 1) hD_pos hb1_lt).1
      have hodd_mod : (top + 1) % D = b + 1 := by
        rw [htop1]
        exact (div_mod_add_mul a D (b + 1) hD_pos hb1_lt).2
      have hodd_formula : roundDrop (top + 1) d =
          (a + if (decide (b + 1 > h) || (decide (b + 1 = h) && decide (a % 2 = 1))) = true
            then 1 else 0) * D := by
        simp only [roundDrop, hd_ne, ← hD_def, ← hh_def]
        rw [hodd_div, hodd_mod]
        simp
      rw [hodd_formula]
      have hgt : (b * u + r > h * u) ↔ b + 1 > h := by
        simp only [gt_iff_lt]
        rw [mul_add_gt_iff u b h r hu_pos hr]
        constructor
        · intro hc; omega
        · intro hc; omega
      have heq_m : (b * u + r = h * u) ↔ False := by
        rw [mul_add_eq_iff u b h r hu_pos hr]
        have hne : r ≠ 0 := hr0
        simp [hne]
      have heq_o : (b + 1 = h) ↔ False := by
        have hne_o : b + 1 ≠ h := even_add_one_ne hpar_b hh_even
        simp [hne_o]
      simp only [hgt, heq_m, heq_o, decide_false, Bool.false_and, Bool.or_false]
      rw [Nat.mul_assoc]
    · have hodd : (if (decide (r ≠ 0) && decide (top % 2 = 0)) = true then top + 1 else top) = top := by
        simp [hr0, hpar]
      rw [hodd, hm_formula, hodd_formula_top]
      have hpar_b : b % 2 = 1 := by
        have hb2 : b % 2 = top % 2 := by
          have := mod_two_mul_add a D b hD_even
          rw [← htop] at this
          exact this.symm
        omega
      have hgt : (b * u + r > h * u) ↔ b > h := by
        simp only [gt_iff_lt]
        rw [mul_add_gt_iff u b h r hu_pos hr]
        constructor
        · intro hc; omega
        · intro hc; omega
      have heq : (b * u + r = h * u) ↔ b = h := by
        rw [mul_add_eq_iff u b h r hu_pos hr]
        have hne : r ≠ 0 := hr0
        have hb_ne : b ≠ h := by
          have hbpar : b % 2 = 1 := hpar_b
          have hhpar : h % 2 = 0 := hh_even
          omega
        simp [hne, hb_ne]
      simp only [hgt, heq]
      rw [Nat.mul_assoc]

/-- The sticky-bit shift computes the same one-step rounding as exact
rounding of the full 128-bit magnitude. -/
theorem sticky_round_correct (p m : Nat) (hp2 : 2 ≤ p) (hp62 : p ≤ 62) :
    stickyRound p m = roundToPrecision p m := by
  by_cases hL : bitLen m ≤ 64
  · have hsh : stickyShift m = 0 := by simp [stickyShift, hL]
    have hodd : stickyOdd m = m := by
      unfold stickyOdd
      rw [hsh]
      simp [Nat.pow_zero, Nat.mod_one, Nat.div_one]
    unfold stickyRound roundToPrecision
    rw [hsh, hodd]
    simp
  · have hLgt : 64 < bitLen m := by omega
    have hm_ne : m ≠ 0 := by
      intro hm
      have h0 : bitLen m = 0 := by rw [hm]; simp [bitLen]
      omega
    let k : Nat := bitLen m - 64
    have hkdef : k = bitLen m - 64 := rfl
    have hk : 1 ≤ k := by omega
    have hL_eq : bitLen m = 64 + k := by omega
    let unit : Nat := 2 ^ k
    have hunit : unit = 2 ^ k := rfl
    let top : Nat := m / unit
    have htop_def : top = m / unit := rfl
    let r : Nat := m % unit
    have hr_def : r = m % unit := rfl
    have hunit_pos : 0 < unit := twoPow_pos k
    have hsh : stickyShift m = k := by
      unfold stickyShift
      simp [hL, hkdef]
    have hm_decomp : m = top * 2 ^ k + r := by
      have h := Nat.div_add_mod m unit
      rw [← h, ← hunit, ← htop_def, ← hr_def, Nat.mul_comm]
    have hm_bounds := bitLen_bounds hm_ne
    have hm_lo_pow : 2 ^ 63 * 2 ^ k ≤ m := by
      have hsub : bitLen m - 1 = 63 + k := by omega
      have hlow := hm_bounds.1
      rw [hsub, Nat.pow_add] at hlow
      exact hlow
    have hm_hi_pow : m < 2 ^ 64 * 2 ^ k := by
      have hhi := hm_bounds.2
      rw [hL_eq, Nat.pow_add] at hhi
      exact hhi
    have htop_lo : 2 ^ 63 ≤ top := by
      have hle : 2 ^ 63 ≤ m / unit := (Nat.le_div_iff_mul_le hunit_pos).mpr (by
        rw [hunit]
        exact hm_lo_pow)
      simpa [htop_def] using hle
    have htop_hi : top < 2 ^ 64 := by
      have hlt : m / unit < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hunit_pos).mpr (by
        rw [hunit]
        exact hm_hi_pow)
      simpa [htop_def] using hlt
    have htop_bit : bitLen top = 64 := by
      have := bitLen_eq_of_bounds (x := top) (lo := 63) htop_lo htop_hi
      simpa using this
    have hodd_def : stickyOdd m =
        if (decide (r ≠ 0) && decide (top % 2 = 0)) = true then top + 1 else top := by
      simp only [stickyOdd, hsh, ← hunit, ← htop_def, ← hr_def]
    have hodd_lo : 2 ^ 63 ≤ stickyOdd m := by
      rw [hodd_def]
      split
      · omega
      · exact htop_lo
    have hodd_hi : stickyOdd m < 2 ^ 64 := by
      rw [hodd_def]
      split
      · rename_i hcond
        have hpar : top % 2 = 0 := by
          have hb : decide (top % 2 = 0) = true := by
            have htmp := hcond
            simp only [Bool.and_eq_true] at htmp
            exact htmp.2
          exact of_decide_eq_true hb
        exact even_succ_lt htop_hi hpar (twoPow_even_aux (by decide : 1 ≤ 64))
      · exact htop_hi
    have hodd_bit : bitLen (stickyOdd m) = 64 := by
      have := bitLen_eq_of_bounds (x := stickyOdd m) (lo := 63) hodd_lo hodd_hi
      simpa using this
    let d : Nat := 64 - p
    have hd_def : d = 64 - p := rfl
    have hd2 : 2 ≤ d := by omega
    have hLp : ¬ bitLen m ≤ p := by omega
    have hOddp : ¬ bitLen (stickyOdd m) ≤ p := by omega
    have hm_round : roundToPrecision p m = roundDrop m (d + k) := by
      have hshift : bitLen m - p = d + k := by omega
      simp only [roundToPrecision, hLp, hshift]
      simp
    have hodd_round : roundToPrecision p (stickyOdd m) = roundDrop (stickyOdd m) d := by
      have hshift : bitLen (stickyOdd m) - p = d := by omega
      simp only [roundToPrecision, hOddp, hshift]
      simp
    have hr_lt : r < 2 ^ k := by
      have := Nat.mod_lt m hunit_pos
      rwa [hr_def, ← hunit]
    have hstep := roundDrop_sticky_step top r k d hd2 hk hr_lt
    unfold stickyRound
    rw [hodd_round, hsh, hodd_def, ← hstep, ← hm_decomp, ← hm_round]

private theorem pow10_int (n : Nat) : Int.ofNat (10 ^ n) = (10 : Int) ^ n := by
  rw [Int.ofNat_eq_natCast, Int.natCast_pow]
  rfl

private theorem pow10_int_add (a b : Nat) :
    Int.ofNat (10 ^ (a + b)) =
      Int.ofNat (10 ^ a) * Int.ofNat (10 ^ b) := by
  rw [pow10_int, pow10_int, pow10_int, Int.pow_add]

private theorem pow10_int_pos (n : Nat) : 0 < Int.ofNat (10 ^ n) := by
  rw [pow10_int]
  exact Int.pow_pos (by decide : (0 : Int) < 10)

private theorem pow10_int_ne_zero (n : Nat) : Int.ofNat (10 ^ n) ≠ 0 :=
  Int.ne_of_gt (pow10_int_pos n)

private theorem tmod_mul_pow10 (x : Int) (k : Nat) (hk : 1 ≤ k) :
    (x * Int.ofNat (10 ^ k)).tmod 10 = 0 := by
  have hk' : k = (k - 1) + 1 := by omega
  have hpow : Int.ofNat (10 ^ k) = (10 : Int) * Int.ofNat (10 ^ (k - 1)) := by
    calc Int.ofNat (10 ^ k) = (10 : Int) ^ k := pow10_int k
      _ = (10 : Int) ^ ((k - 1) + 1) := congrArg (fun n => (10 : Int) ^ n) hk'
      _ = (10 : Int) ^ (k - 1) * 10 := Int.pow_succ 10 (k - 1)
      _ = Int.ofNat (10 ^ (k - 1)) * 10 := by rw [pow10_int]
      _ = (10 : Int) * Int.ofNat (10 ^ (k - 1)) := by rw [Int.mul_comm]
  rw [hpow]
  apply Int.tmod_eq_zero_of_dvd
  refine ⟨x * Int.ofNat (10 ^ (k - 1)), ?_⟩
  ac_rfl

private theorem canon_unfold (d : Decimal) :
    d.canon =
      if d.scale = 0 then d
      else if Int.tmod d.units 10 = 0 then
        ({ units := d.units.tdiv 10, scale := d.scale - 1 } : Decimal).canon
      else d := by
  unfold Decimal.canon
  cases hs : d.scale with
  | zero =>
    simp [Decimal.canonAux]
  | succ n =>
    simp only [Decimal.canonAux]
    have h0 : d.scale ≠ 0 := by omega
    have hsub : d.scale - 1 = n := by omega
    by_cases hm : Int.tmod d.units 10 = 0
    · simp [h0, hm, hsub]
    · simp [h0, hm]

private theorem canon_induct (motive : Decimal → Prop)
    (case1 : ∀ x : Decimal, x.scale = 0 → motive x)
    (case2 : ∀ x : Decimal, x.scale ≠ 0 → x.units.tmod 10 = 0 →
      motive { units := x.units.tdiv 10, scale := x.scale - 1 } → motive x)
    (case3 : ∀ x : Decimal, x.scale ≠ 0 → x.units.tmod 10 ≠ 0 → motive x)
    (d : Decimal) : motive d := by
  have strong : ∀ n, ∀ x : Decimal, x.scale = n → motive x := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih x hx
    by_cases h0 : x.scale = 0
    · exact case1 x h0
    · by_cases hm : x.units.tmod 10 = 0
      · refine case2 x h0 hm ?_
        have hs : ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).scale < n := by
          change x.scale - 1 < n
          rw [← hx]
          omega
        exact ih _ hs _ rfl
      · exact case3 x h0 hm
  exact strong d.scale d rfl

private theorem canon_canonical (d : Decimal) :
    d.canon.scale = 0 ∨ d.canon.units.tmod 10 ≠ 0 := by
  induction d using canon_induct with
  | case1 x h =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h]
    rw [hcx]
    exact Or.inl h
  | case2 x h1 h2 ih =>
    have hcx : x.canon =
        ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).canon := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact ih
  | case3 x h1 h2 =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact Or.inr h2

private def sameValue (a b : Decimal) : Prop :=
  a.units * Int.ofNat (10 ^ b.scale) = b.units * Int.ofNat (10 ^ a.scale)

private theorem canon_same (d : Decimal) : sameValue d.canon d := by
  induction d using canon_induct with
  | case1 x h =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h]
    unfold sameValue
    rw [hcx]
  | case2 x h1 h2 ih =>
    have hcx : x.canon =
        ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).canon := by
      rw [canon_unfold]
      simp [h1, h2]
    unfold sameValue at ih ⊢
    rw [hcx]
    have hs : x.scale = (x.scale - 1) + 1 := by omega
    have hx : x.units = x.units.tdiv 10 * 10 := by
      have := Int.tdiv_mul_add_tmod x.units 10
      rw [h2, Int.add_zero] at this
      exact this.symm
    have hpow : Int.ofNat (10 ^ x.scale) =
        Int.ofNat (10 ^ (x.scale - 1)) * 10 := by
      calc Int.ofNat (10 ^ x.scale)
          = (10 : Int) ^ x.scale := pow10_int _
        _ = (10 : Int) ^ ((x.scale - 1) + 1) := congrArg (fun n => (10 : Int) ^ n) hs
        _ = (10 : Int) ^ (x.scale - 1) * 10 := Int.pow_succ 10 (x.scale - 1)
        _ = Int.ofNat (10 ^ (x.scale - 1)) * 10 := by rw [pow10_int]
    rw [hpow, ← Int.mul_assoc, ih]
    let q := Int.ofNat
      (10 ^ ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).canon.scale)
    change (x.units.tdiv 10 * q) * 10 = x.units * q
    calc (x.units.tdiv 10 * q) * 10
        = (x.units.tdiv 10 * 10) * q := by ac_rfl
      _ = x.units * q := by rw [← hx]
  | case3 x h1 h2 =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h1, h2]
    unfold sameValue
    rw [hcx]

private theorem canon_idempotent (d : Decimal) : d.canon.canon = d.canon := by
  induction d using canon_induct with
  | case1 x h =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h]
    rw [hcx]
    exact hcx
  | case2 x h1 h2 ih =>
    have hcx : x.canon =
        ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).canon := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact ih
  | case3 x h1 h2 =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact hcx

private theorem canon_valid {d : Decimal} (hd : d.Valid) : d.canon.Valid := by
  induction d using canon_induct with
  | case1 x h =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h]
    rw [hcx]
    exact hd
  | case2 x h1 h2 ih =>
    have hstep_valid : ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).Valid := by
      refine ⟨?_, Nat.le_trans (Nat.sub_le x.scale 1) hd.2⟩
      have hle := int_natAbs_le_of_inI128 hd.1
      have hdiv : (x.units.tdiv 10).natAbs = x.units.natAbs / 10 := Int.natAbs_tdiv x.units 10
      apply inI128_of_natAbs_le
      rw [hdiv]
      omega
    have hcx : x.canon =
        ({ units := x.units.tdiv 10, scale := x.scale - 1 } : Decimal).canon := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact ih hstep_valid
  | case3 x h1 h2 =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    exact hd

private theorem canon_reconstruct (d : Decimal) (hd : d.Valid) :
    d.canon.scale ≤ d.scale ∧
      d.units = d.canon.units *
        Int.ofNat (10 ^ (d.scale - d.canon.scale)) := by
  induction d using canon_induct with
  | case1 x h =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h]
    rw [hcx]
    constructor
    · exact Nat.le_refl _
    · rw [h]
      simp
  | case2 x h1 h2 ih =>
    let step : Decimal := { units := x.units.tdiv 10, scale := x.scale - 1 }
    have hstep_valid : step.Valid := by
      refine ⟨?_, Nat.le_trans (Nat.sub_le x.scale 1) hd.2⟩
      have hle := int_natAbs_le_of_inI128 hd.1
      have hdiv : step.units.natAbs = x.units.natAbs / 10 := Int.natAbs_tdiv x.units 10
      apply inI128_of_natAbs_le
      change (x.units.tdiv 10).natAbs ≤ 2 ^ 127 - 1
      rw [hdiv]
      omega
    have hcx : x.canon = step.canon := by
      rw [canon_unfold]
      simp [h1, h2, step]
    have his := ih hstep_valid
    rw [hcx]
    have hscale_le : step.canon.scale ≤ x.scale := by
      have : step.canon.scale ≤ step.scale := his.1
      have hs : step.scale = x.scale - 1 := rfl
      rw [hs] at this
      omega
    refine ⟨hscale_le, ?_⟩
    have hx : x.units = step.units * 10 := by
      change x.units = x.units.tdiv 10 * 10
      have := Int.tdiv_mul_add_tmod x.units 10
      rw [h2, Int.add_zero] at this
      exact this.symm
    have hstep_units : step.units = step.canon.units *
        Int.ofNat (10 ^ (step.scale - step.canon.scale)) := his.2
    have hexp : x.scale - step.canon.scale =
        (step.scale - step.canon.scale) + 1 := by
      change x.scale - step.canon.scale =
        (x.scale - 1 - step.canon.scale) + 1
      have := his.1
      change step.canon.scale ≤ x.scale - 1 at this
      omega
    rw [hx, hstep_units, hexp, pow10_int_add, Int.mul_assoc]
    rfl
  | case3 x h1 h2 =>
    have hcx : x.canon = x := by
      rw [canon_unfold]
      simp [h1, h2]
    rw [hcx]
    constructor
    · exact Nat.le_refl _
    · simp

private theorem sameValue_symm {a b : Decimal} (h : sameValue a b) :
    sameValue b a := h.symm

private theorem sameValue_trans {a b c : Decimal}
    (h1 : sameValue a b) (h2 : sameValue b c) : sameValue a c := by
  unfold sameValue at h1 h2 ⊢
  let pb := Int.ofNat (10 ^ b.scale)
  let pa := Int.ofNat (10 ^ a.scale)
  let pc := Int.ofNat (10 ^ c.scale)
  have hpb : pb ≠ 0 := pow10_int_ne_zero b.scale
  have key : (a.units * pc) * pb = (c.units * pa) * pb := by
    calc (a.units * pc) * pb
        = (a.units * pb) * pc := by ac_rfl
      _ = (b.units * pa) * pc := by rw [h1]
      _ = (b.units * pc) * pa := by ac_rfl
      _ = (c.units * pb) * pa := by rw [h2]
      _ = (c.units * pa) * pb := by ac_rfl
  exact (Int.mul_eq_mul_right_iff hpb).mp key

private theorem canon_eq_of_canonical {a b : Decimal}
    (hca : a.scale = 0 ∨ a.units.tmod 10 ≠ 0)
    (hcb : b.scale = 0 ∨ b.units.tmod 10 ≠ 0)
    (h : sameValue a b) : a = b := by
  unfold sameValue at h
  have hs : a.scale = b.scale := by
    by_cases hsc : a.scale = b.scale
    · exact hsc
    · exfalso
      have hlt : a.scale < b.scale ∨ b.scale < a.scale := by omega
      rcases hlt with hlt | hlt
      · let k := b.scale - a.scale
        have hk1 : 1 ≤ k := by omega
        have hb_eq : b.scale = a.scale + k := by omega
        have hpow : Int.ofNat (10 ^ b.scale) =
            Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ k) := by
          rw [hb_eq]
          exact pow10_int_add a.scale k
        rw [hpow] at h
        have h1 : (a.units * Int.ofNat (10 ^ k)) * Int.ofNat (10 ^ a.scale) =
            b.units * Int.ofNat (10 ^ a.scale) := by
          rw [← h]
          ac_rfl
        have hbu : b.units = a.units * Int.ofNat (10 ^ k) :=
          (Int.mul_eq_mul_right_iff (pow10_int_ne_zero a.scale)).mp h1.symm
        have hbmod : b.units.tmod 10 = 0 := by
          rw [hbu]
          exact tmod_mul_pow10 a.units k hk1
        have hbne : b.scale ≠ 0 := by omega
        rcases hcb with h0 | hmod
        · omega
        · exact hmod hbmod
      · let k := a.scale - b.scale
        have hk1 : 1 ≤ k := by omega
        have ha_eq : a.scale = b.scale + k := by omega
        have hpow : Int.ofNat (10 ^ a.scale) =
            Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ k) := by
          rw [ha_eq]
          exact pow10_int_add b.scale k
        rw [hpow] at h
        have h1 : (b.units * Int.ofNat (10 ^ k)) * Int.ofNat (10 ^ b.scale) =
            a.units * Int.ofNat (10 ^ b.scale) := by
          calc (b.units * Int.ofNat (10 ^ k)) * Int.ofNat (10 ^ b.scale)
              = b.units * (Int.ofNat (10 ^ b.scale) * Int.ofNat (10 ^ k)) := by ac_rfl
            _ = a.units * Int.ofNat (10 ^ b.scale) := h.symm
        have hau : a.units = b.units * Int.ofNat (10 ^ k) :=
          (Int.mul_eq_mul_right_iff (pow10_int_ne_zero b.scale)).mp h1.symm
        have hamod : a.units.tmod 10 = 0 := by
          rw [hau]
          exact tmod_mul_pow10 b.units k hk1
        have hane : a.scale ≠ 0 := by omega
        rcases hca with h0 | hmod
        · omega
        · exact hmod hamod
  have hu : a.units = b.units := by
    rw [hs] at h
    exact (Int.mul_eq_mul_right_iff (pow10_int_ne_zero b.scale)).mp h
  cases a with
  | mk au as =>
    cases b with
    | mk bu bs =>
      simp only at hu hs
      rw [hu, hs]

private theorem canon_unique {a b : Decimal}
    (h : sameValue a b) : a.canon = b.canon := by
  have hca := canon_same a
  have hcb := canon_same b
  have hsame : sameValue a.canon b.canon :=
    sameValue_trans (sameValue_trans hca h) (sameValue_symm hcb)
  have hcanonical_a : a.canon.scale = 0 ∨ a.canon.units.tmod 10 ≠ 0 :=
    canon_canonical a
  have hcanonical_b : b.canon.scale = 0 ∨ b.canon.units.tmod 10 ≠ 0 :=
    canon_canonical b
  exact canon_eq_of_canonical hcanonical_a hcanonical_b hsame

private theorem align_eq_some_of_canon {a b : Decimal}
    (ha : a.Valid) (hb : b.Valid) (hc : a.canon = b.canon) :
    ∃ x s, a.align b = some (x, x, s) := by
  have ra := canon_reconstruct a ha
  have rb := canon_reconstruct b hb
  rw [hc.symm] at rb
  have rescale_with : ∀ (d : Decimal) (hd : d.Valid) (target : Nat),
      d.scale ≤ target → target ≤ maxScale →
      (v : Int) →
      d.units * Int.ofNat (10 ^ (target - d.scale)) = v →
      inI128 v = true →
      d.rescale target = some { units := v, scale := target } := by
    intro d hd target hle htbig v hprod hvin
    change target ≤ 28 at htbig
    unfold Decimal.rescale
    have hnotlt : ¬ target < d.scale := by omega
    have hsmall : ¬ target - d.scale > 38 := by omega
    have hp : pow10 (target - d.scale) =
        some (Int.ofNat (10 ^ (target - d.scale))) := by
      unfold pow10
      simp [hsmall]
    have hchk : checkedI128 (d.units * Int.ofNat (10 ^ (target - d.scale))) =
        some v := by
      rw [hprod]
      unfold checkedI128
      simp [hvin]
    simp only [hnotlt, ↓reduceIte]
    rw [hp]
    have hprod' : d.units * (10 : Int) ^ (target - d.scale) = v := by
      rw [← pow10_int]
      exact hprod
    have hchk' : checkedI128 (d.units * Int.ofNat (10 ^ (target - d.scale))) =
        some v := hchk
    change (match checkedI128 (d.units * (10 : Int) ^ (target - d.scale)) with
      | none => none
      | some units => some ({ units := units, scale := target } : Decimal)) =
      some ({ units := v, scale := target } : Decimal)
    rw [← pow10_int, hchk']
  have rescale_self : ∀ (d : Decimal), d.Valid →
      d.rescale d.scale = some d := by
    intro d hd
    have hnot : ¬ d.scale < d.scale := by omega
    unfold Decimal.rescale
    simp only [hnot, ↓reduceIte, Nat.sub_self]
    simp [pow10, checkedI128, hd.1]
  have ra_c : a.canon.scale ≤ a.scale ∧
      a.units = a.canon.units *
        Int.ofNat (10 ^ (a.scale - a.canon.scale)) := ra
  have rb_c : a.canon.scale ≤ b.scale ∧
      b.units = a.canon.units *
        Int.ofNat (10 ^ (b.scale - a.canon.scale)) := rb
  by_cases hle : a.scale ≤ b.scale
  · have hmax : max a.scale b.scale = b.scale := Nat.max_eq_right hle
    have hprod : a.units * Int.ofNat (10 ^ (b.scale - a.scale)) = b.units := by
      rw [ra_c.2, rb_c.2]
      have hexp : (a.scale - a.canon.scale) + (b.scale - a.scale) =
          b.scale - a.canon.scale := by omega
      rw [Int.mul_assoc, ← pow10_int_add, hexp]
    have hra : a.rescale (max a.scale b.scale) =
        some ({ units := b.units, scale := max a.scale b.scale } : Decimal) := by
      rw [hmax]
      exact rescale_with a ha b.scale hle hb.2 b.units hprod hb.1
    have hrb : b.rescale (max a.scale b.scale) = some b := by
      rw [hmax]
      exact rescale_self b hb
    refine ⟨b.units, b.scale, ?_⟩
    unfold Decimal.align
    dsimp only
    rw [hra, hrb]
    dsimp only
    exact congrArg (fun n => some (b.units, b.units, n))
      (show a.scale.max b.scale = b.scale from Nat.max_eq_right hle)
  · have hle' : b.scale ≤ a.scale := by omega
    have hmax : max a.scale b.scale = a.scale := Nat.max_eq_left hle'
    have hprod : b.units * Int.ofNat (10 ^ (a.scale - b.scale)) = a.units := by
      rw [ra_c.2, rb_c.2]
      have hexp : (b.scale - a.canon.scale) + (a.scale - b.scale) =
          a.scale - a.canon.scale := by omega
      rw [Int.mul_assoc, ← pow10_int_add, hexp]
    have hra : a.rescale (max a.scale b.scale) = some a := by
      rw [hmax]
      exact rescale_self a ha
    have hrb : b.rescale (max a.scale b.scale) =
        some ({ units := a.units, scale := max a.scale b.scale } : Decimal) := by
      rw [hmax]
      exact rescale_with b hb a.scale hle' ha.2 a.units hprod ha.1
    refine ⟨a.units, a.scale, ?_⟩
    unfold Decimal.align
    dsimp only
    rw [hra, hrb]
    dsimp only
    exact congrArg (fun n => some (a.units, a.units, n))
      (show a.scale.max b.scale = a.scale from Nat.max_eq_left hle')

private theorem sameValue_of_align {a b : Decimal} {au bu : Int} {s : Nat}
    (h : a.align b = some (au, bu, s)) (heq : au = bu) : sameValue a b := by
  have ⟨hs, _, _, haeq, hbeq⟩ := align_eq_some h
  unfold sameValue
  by_cases hle : a.scale ≤ b.scale
  · have hsb : s = b.scale := by rw [hs]; exact Nat.max_eq_right hle
    have ha' : au = a.units * Int.ofNat (10 ^ (b.scale - a.scale)) := by
      simpa [hsb] using haeq
    have hb' : bu = b.units := by
      have := hbeq
      rw [hsb] at this
      simpa using this
    have hbu : b.units = a.units * Int.ofNat (10 ^ (b.scale - a.scale)) := by
      rw [← hb', ← heq, ha']
    have hexp : b.scale = a.scale + (b.scale - a.scale) := by omega
    have hpow : Int.ofNat (10 ^ b.scale) =
        Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ (b.scale - a.scale)) := by
      calc Int.ofNat (10 ^ b.scale)
          = Int.ofNat (10 ^ (a.scale + (b.scale - a.scale))) :=
            congrArg (fun n => Int.ofNat (10 ^ n)) hexp
        _ = Int.ofNat (10 ^ a.scale) * Int.ofNat (10 ^ (b.scale - a.scale)) :=
            pow10_int_add a.scale (b.scale - a.scale)
    calc a.units * Int.ofNat (10 ^ b.scale)
        = a.units * (Int.ofNat (10 ^ a.scale) *
              Int.ofNat (10 ^ (b.scale - a.scale))) := by rw [hpow]
      _ = (a.units * Int.ofNat (10 ^ (b.scale - a.scale))) *
              Int.ofNat (10 ^ a.scale) := by ac_rfl
      _ = b.units * Int.ofNat (10 ^ a.scale) := by rw [← hbu]
  · have hle' : b.scale ≤ a.scale := by omega
    have hsa : s = a.scale := by rw [hs]; exact Nat.max_eq_left hle'
    have hb' : bu = b.units * Int.ofNat (10 ^ (a.scale - b.scale)) := by
      simpa [hsa] using hbeq
    have ha' : au = a.units := by
      have := haeq
      rw [hsa] at this
      simpa using this
    have hau : a.units = b.units * Int.ofNat (10 ^ (a.scale - b.scale)) := by
      rw [← ha', heq, hb']
    have hexp : (a.scale - b.scale) + b.scale = a.scale := by omega
    calc a.units * Int.ofNat (10 ^ b.scale)
        = (b.units * Int.ofNat (10 ^ (a.scale - b.scale))) *
              Int.ofNat (10 ^ b.scale) := by rw [hau]
      _ = b.units * (Int.ofNat (10 ^ (a.scale - b.scale)) *
              Int.ofNat (10 ^ b.scale)) := by ac_rfl
      _ = b.units * Int.ofNat (10 ^ a.scale) := by
          rw [← pow10_int_add, hexp]

private theorem keyEq_true_of_canon_eq {a b : Decimal}
    (ha : a.Valid) (hb : b.Valid) (hc : a.canon = b.canon) :
    a.keyEq b = true := by
  have ⟨x, s, hal⟩ := align_eq_some_of_canon ha hb hc
  unfold Decimal.keyEq
  rw [hal]
  simp

private theorem canon_eq_of_keyEq_true {a b : Decimal}
    (h : a.keyEq b = true) : a.canon = b.canon := by
  cases hal : a.align b with
  | none => simp [Decimal.keyEq, hal] at h
  | some triple =>
    rcases triple with ⟨au, bu, s⟩
    simp [Decimal.keyEq, hal] at h
    exact canon_unique (sameValue_of_align hal h)

theorem keyEq_iff_canon_eq (a b : Decimal) (ha : a.Valid) (hb : b.Valid) :
    a.keyEq b = true ↔ a.canon = b.canon :=
  ⟨canon_eq_of_keyEq_true, keyEq_true_of_canon_eq ha hb⟩




private theorem compare_mul_pos (x y : Int) {c : Int} (hc : 0 < c) :
    compare (x * c) (y * c) = compare x y := by
  simp only [Int.compare_eq_ite_lt, Int.mul_lt_mul_right hc]

private theorem pow_split {m n : Nat} (h : m ≤ n) :
    ((10 ^ n : Nat) : Int) = ((10 ^ (n - m) : Nat) : Int) * ((10 ^ m : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel h]

private theorem pow_pos' (n : Nat) : (0 : Int) < ((10 ^ n : Nat) : Int) :=
  Int.natCast_pos.mpr (Nat.pow_pos (by decide))

private theorem rescale_same (d : Decimal) (h : d.Valid) : d.rescale d.scale = some d := by
  have hu := h.1
  simp [Decimal.rescale, pow10, checkedI128, hu]

private theorem rescale_up (d : Decimal) (t : Nat) (hle : d.scale ≤ t) (ht : t ≤ maxScale) :
    d.rescale t = (checkedI128 (d.units * ((10 ^ (t - d.scale) : Nat) : Int))).map
      (fun u => { units := u, scale := t }) := by
  have h1 : ¬ t < d.scale := by omega
  have h2 : ¬ t - d.scale > 38 := by unfold maxScale at ht; omega
  simp only [Decimal.rescale, h1, pow10, h2, ite_false]
  cases h : checkedI128 (d.units * ((10 ^ (t - d.scale) : Nat) : Int)) <;> simp_all

/-- A scaled value outside `i128` compares with any `i128` value by its own sign. -/
private theorem overflow_side (u v c : Int) (hc : 0 < c) (hv : inI128 v = true)
    (ho : inI128 (u * c) = false) : compare (u * c) v = compare u 0 := by
  simp only [inI128, decide_eq_true_eq, decide_eq_false_iff_not] at hv ho
  have hmin : minI128 < 0 := by decide
  have hmax : 0 < maxI128 := by decide
  rcases Int.lt_trichotomy u 0 with h | h | h
  · have hp : u * c < 0 := Int.mul_neg_of_neg_of_pos h hc
    have h1 : u * c < v := by omega
    rw [Int.compare_eq_lt.mpr h1, Int.compare_eq_lt.mpr h]
  · subst h; simp at ho; omega
  · have hp : 0 < u * c := Int.mul_pos h hc
    have h1 : v < u * c := by omega
    rw [Int.compare_eq_gt.mpr h1, Int.compare_eq_gt.mpr h]

private theorem overflow_side' (u v c : Int) (hc : 0 < c) (hv : inI128 v = true)
    (ho : inI128 (u * c) = false) : compare v (u * c) = compare 0 u := by
  have h := congrArg Ordering.swap (overflow_side u v c hc hv ho)
  simpa [Int.compare_swap] using h

theorem keyCmp_exact (a b : Decimal) (ha : a.Valid) (hb : b.Valid) :
    a.keyCmp b = a.exactCmp b := by
  unfold Decimal.exactCmp Decimal.keyCmp Decimal.align
  by_cases hle : a.scale ≤ b.scale
  · have hm : Nat.max a.scale b.scale = b.scale := Nat.max_eq_right hle
    have goal : compare (a.units * ((10 ^ b.scale : Nat) : Int)) (b.units * ((10 ^ a.scale : Nat) : Int))
        = compare (a.units * ((10 ^ (b.scale - a.scale) : Nat) : Int)) b.units := by
      rw [pow_split hle, ← Int.mul_assoc, compare_mul_pos _ _ (pow_pos' _)]
    simp only [hm, rescale_same b hb, rescale_up a _ hle hb.2]
    rw [goal]
    cases hr : inI128 (a.units * ((10 ^ (b.scale - a.scale) : Nat) : Int)) with
    | true => simp only [checkedI128, hr, Option.map, ite_true]
    | false =>
      have hlt : a.scale < b.scale := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · rw [h] at hr; simp [ha.1] at hr
      simp only [checkedI128, hr, Option.map, hlt, ite_true, Bool.false_eq_true, ite_false]
      exact (overflow_side _ _ _ (pow_pos' _) hb.1 hr).symm
  · have hle' : b.scale ≤ a.scale := by omega
    have hm : Nat.max a.scale b.scale = a.scale := Nat.max_eq_left hle'
    have goal : compare (a.units * ((10 ^ b.scale : Nat) : Int)) (b.units * ((10 ^ a.scale : Nat) : Int))
        = compare a.units (b.units * ((10 ^ (a.scale - b.scale) : Nat) : Int)) := by
      rw [pow_split hle', ← Int.mul_assoc, compare_mul_pos _ _ (pow_pos' _)]
    simp only [hm, rescale_same a ha, rescale_up b _ hle' ha.2]
    rw [goal]
    cases hr : inI128 (b.units * ((10 ^ (a.scale - b.scale) : Nat) : Int)) with
    | true => simp only [checkedI128, hr, Option.map, ite_true]
    | false =>
      have hlt : ¬ a.scale < b.scale := by omega
      simp only [checkedI128, hr, Option.map, hlt, Bool.false_eq_true, ite_false]
      exact (overflow_side' _ _ _ (pow_pos' _) ha.1 hr).symm

theorem keyCmp_swap (a b : Decimal) (ha : a.Valid) (hb : b.Valid) :
    (a.keyCmp b).swap = b.keyCmp a := by
  rw [keyCmp_exact a b ha hb, keyCmp_exact b a hb ha]
  exact Int.compare_swap _ _

theorem keyCmp_trans (a b c : Decimal) (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hab : a.keyCmp b = .lt) (hbc : b.keyCmp c = .lt) : a.keyCmp c = .lt := by
  rw [keyCmp_exact _ _ ‹_› ‹_›] at *
  simp only [Decimal.exactCmp, Int.compare_eq_lt] at *
  have pa := pow_pos' a.scale
  have pb := pow_pos' b.scale
  have pc := pow_pos' c.scale
  generalize ((10 ^ a.scale : Nat) : Int) = x at *
  generalize ((10 ^ b.scale : Nat) : Int) = y at *
  generalize ((10 ^ c.scale : Nat) : Int) = z at *
  have h1 := Int.mul_lt_mul_of_pos_right hab pc
  have h2 := Int.mul_lt_mul_of_pos_right hbc pa
  have h3 : a.units * z * y < c.units * x * y := by
    calc a.units * z * y = a.units * y * z := by ac_rfl
      _ < b.units * x * z := h1
      _ = b.units * z * x := by ac_rfl
      _ < c.units * y * x := h2
      _ = c.units * x * y := by ac_rfl
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt pb)

theorem keyCmp_eq_iff_keyEq (a b : Decimal) (ha : a.Valid) (hb : b.Valid) :
    a.keyCmp b = .eq ↔ a.keyEq b = true := by
  constructor
  · intro h
    rw [keyCmp_exact a b ha hb] at h
    exact keyEq_true_of_canon_eq ha hb (canon_unique (Int.compare_eq_eq.mp h))
  · intro h
    unfold Decimal.keyEq at h
    unfold Decimal.keyCmp
    cases hal : a.align b with
    | some t => obtain ⟨x, y, s⟩ := t; simpa [hal, Int.compare_eq_eq] using h
    | none => simp [hal] at h

end Formal.Proofs.Decimal
