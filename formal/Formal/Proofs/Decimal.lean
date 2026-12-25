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
  · cases h
    exact ⟨by omega, rfl⟩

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
        exact ⟨by omega, rfl, hin, rfl⟩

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
  rw [inI128_iff] at h
  simp only [minI128_eq, maxI128_eq, Int.ofNat_eq_natCast] at h
  cases x with
  | ofNat n =>
    simp only [Int.natAbs]
    simp only [Int.ofNat_eq_natCast] at h
    omega
  | negSucc n =>
    simp only [Int.natAbs] at *
    omega

private theorem int_natAbs_lt_of_inI128_ne_min {x : Int}
    (h : inI128 x = true) (hne : x ≠ minI128) :
    x.natAbs ≤ 2 ^ 127 - 1 := by
  rw [inI128_iff] at h
  simp only [minI128_eq, maxI128_eq, Int.ofNat_eq_natCast] at h hne
  cases x with
  | ofNat n =>
    simp only [Int.natAbs]
    simp only [Int.ofNat_eq_natCast] at h hne
    omega
  | negSucc n =>
    simp only [Int.natAbs] at *
    omega

private theorem inI128_of_natAbs_le {x : Int} (h : x.natAbs ≤ 2 ^ 127 - 1) :
    inI128 x = true := by
  rw [inI128_iff]
  simp only [minI128_eq, maxI128_eq, Int.ofNat_eq_natCast]
  cases x with
  | ofNat n =>
    simp only [Int.natAbs] at h
    rw [Int.ofNat_eq_natCast]
    omega
  | negSucc n =>
    simp only [Int.natAbs] at h ⊢
    omega

private theorem tmod_natAbs_lt (a b : Int) (hb : b ≠ 0) :
    (Int.tmod a b).natAbs < b.natAbs := by
  have hbabs : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  rw [Int.natAbs_tmod]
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
    simp [minI128_eq]
  rw [hmin, Int.natAbs_mul] at hnat
  change a.natAbs * 10 ^ scale = 2 ^ 127 at hnat
  have hpow_pos : 1 ≤ scale := by omega
  have hdvd : 5 ∣ 10 ^ scale := by
    have : 10 ^ scale = 10 ^ (scale - 1) * 10 := by
      conv => lhs; rw [show scale = (scale - 1) + 1 by omega]
      rw [Nat.pow_succ]
    rw [this]
    exact ⟨10 ^ (scale - 1) * 2, by omega⟩
  have hmod_zero : (a.natAbs * 10 ^ scale) % 5 = 0 := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk]
    have : a.natAbs * (5 * k) = 5 * (a.natAbs * k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a.natAbs 5, Nat.mul_assoc]
    rw [this, Nat.mul_mod_right]
  rw [hnat, two_pow_127_mod_5] at hmod_zero
  contradiction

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
      omega
    have hbump0 : bump = 0 := by
      simp only [bump, left, whole, hr0, hB1]
      rfl
    have hq_abs : q.natAbs ≤ 2 ^ 127 - 1 := by
      have : q.natAbs = numerator.natAbs / b.natAbs := tdiv_natAbs_eq numerator b
      rw [this, hB1, Nat.div_one]
      exact hN
    rw [hbump0, Int.add_zero]
    exact inI128_of_natAbs_le hq_abs
  · have hB2 : 2 ≤ b.natAbs := by omega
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
      omega
    exact inI128_of_natAbs_le hsum_abs

theorem div_valid : ∀ (a b r : Decimal), a.Valid → b.Valid → a.div b = some r → r.Valid := by
  intro a b r _ _ h
  unfold Decimal.div at h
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
      generalize hscale_def : Nat.min (Nat.max a.scale b.scale + 8) maxScale = scale at h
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
                rw [← hscale_def]
                exact Nat.le_min.mpr ⟨Nat.le_add_left 8 _, by decide⟩
              have hscale_hi : scale ≤ maxScale := by
                rw [← hscale_def]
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
                rw [inI128_iff] at hwhole_in
                simp only [minI128_eq, maxI128_eq] at hwhole_in
                have hnat : (Int.ofNat (-Int.ofNat (2 ^ 127)).natAbs) = Int.ofNat (2 ^ 127) := rfl
                rw [hnat] at hwhole_in
                have hle := hwhole_in.2
                simp only [Int.ofNat_eq_natCast] at hle
                omega
              have hin : inI128 (Int.tdiv numerator bu +
                  if left ≥ whole - left then
                    if (decide (numerator < 0) != decide (bu < 0)) then -1 else 1
                  else 0) = true := by
                rw [hleft_eq, hwhole_eq]
                rw [← hnum_eq] at hnum_in
                exact div_bump_no_overflow numerator bu hnum_in hbin hbu_ne_zero hbu_ne_min hnum_ne_min
              exact ⟨hin, hscale_hi⟩

theorem checkedEq_refl : ∀ (d : Decimal), d.Valid → d.checkedEq d = some true := by
  intro d hd
  have hres : d.rescale d.scale = some d := by
    unfold Decimal.rescale
    simp [pow10, checkedI128_of_inI128 hd.1]
  unfold Decimal.checkedEq Decimal.align
  simp [hres]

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

theorem div_min_divisor_none :
    ({ units := 1, scale := 0 } : Decimal).div { units := minI128, scale := 0 } = none := by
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

end Formal.Proofs.Decimal
