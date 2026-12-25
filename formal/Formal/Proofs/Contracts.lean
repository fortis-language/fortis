import Formal.Spec.Contracts

namespace Formal.Proofs.Contracts

set_option maxRecDepth 4096
set_option backward.match.sparseCases false

open Formal.Contracts EffectMask

local infixl:65 " ∪ₘ " => EffectMask.union

private theorem digit_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem readBit_zero_nat (i : Nat) : readBit i 0 = false := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem readBit_oob {width n i : Nat}
    (hn : n < 2^width) (hi : width ≤ i) : readBit i n = false := by
  induction width generalizing n i with
  | zero =>
    have hz : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    subst n
    exact readBit_zero_nat i
  | succ width ih =>
    cases i with
    | zero => exact (Nat.not_succ_le_zero _ hi).elim
    | succ i =>
      have hdiv : n / 2 < 2^width := (Nat.div_lt_iff_lt_mul (by decide)).2 hn
      exact ih (n := n / 2) (i := i) hdiv (Nat.le_of_succ_le_succ hi)

private theorem readBit_cons_zero (b : Bool) (rest : Nat) :
    readBit 0 (b.toNat + 2 * rest) = b := by
  rw [readBit, Nat.add_mul_mod_self_left]
  cases b <;> rfl

private theorem readBit_cons_succ (b : Bool) (rest i : Nat) :
    readBit (i + 1) (b.toNat + 2 * rest) = readBit i rest := by
  rw [readBit, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have h : b.toNat / 2 = 0 := Nat.div_eq_of_lt (digit_lt_two b)
  rw [h, Nat.zero_add]

private theorem zipBits_lt (f : Bool → Bool → Bool) (width a b : Nat) :
    zipBits f width a b < 2^width := by
  induction width generalizing a b with
  | zero => exact Nat.zero_lt_succ 0
  | succ width ih =>
    rw [zipBits, Nat.pow_succ]
    calc
      _ ≤ 1 + 2 * zipBits f width (a / 2) (b / 2) :=
        Nat.add_le_add_right (Nat.le_of_lt_succ (digit_lt_two _)) _
      _ < 2 * (zipBits f width (a / 2) (b / 2) + 1) := by
        rw [Nat.mul_succ, Nat.add_comm 1]
        exact Nat.add_lt_add_left (by decide) _
      _ ≤ 2^width * 2 := by
        rw [Nat.mul_comm (2^width) 2]
        exact Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (ih _ _))

private theorem readBit_zip (f : Bool → Bool → Bool) (hf : f false false = false)
    {width a b : Nat} (ha : a < 2^width) (hb : b < 2^width) (i : Nat) :
    readBit i (zipBits f width a b) = f (readBit i a) (readBit i b) := by
  induction width generalizing a b i with
  | zero => simpa only [zipBits, readBit_zero_nat, readBit_oob ha (Nat.zero_le i),
      readBit_oob hb (Nat.zero_le i)] using hf.symm
  | succ width ih =>
    cases i with
    | zero => rw [zipBits, readBit_cons_zero]
    | succ i =>
      rw [zipBits, readBit_cons_succ]
      exact ih ((Nat.div_lt_iff_lt_mul (by decide)).2 ha)
        ((Nat.div_lt_iff_lt_mul (by decide)).2 hb) i

private theorem getBit_zip (f : Bool → Bool → Bool) (hf : f false false = false)
    (a b : EffectMask) (i : Nat) :
    getBit (BitVec.ofNat 21 (zipBits f 21 a.toNat b.toNat)) i =
      f (a.getBit i) (b.getBit i) := by
  simp only [getBit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (zipBits_lt _ _ _ _)]
  exact readBit_zip f hf a.isLt b.isLt i

@[simp] private theorem getBit_union (a b : EffectMask) (i : Nat) :
    (a.union b).getBit i = (a.getBit i || b.getBit i) :=
  getBit_zip _ (by rfl) _ _ _

@[simp] private theorem getBit_intersect (a b : EffectMask) (i : Nat) :
    (a.intersect b).getBit i = (a.getBit i && b.getBit i) :=
  getBit_zip _ (by rfl) _ _ _

@[simp] private theorem getBit_without (a b : EffectMask) (i : Nat) :
    (a.without b).getBit i = (a.getBit i && !b.getBit i) :=
  getBit_zip _ (by rfl) _ _ _

@[simp] private theorem getBit_zero (i : Nat) : EffectMask.getBit 0#21 i = false :=
  readBit_zero_nat i

private theorem readBit_ext {width a b : Nat} (ha : a < 2^width) (hb : b < 2^width)
    (h : ∀ i, i < width → readBit i a = readBit i b) : a = b := by
  induction width generalizing a b with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)).symm
  | succ width ih =>
    have hd : a / 2 = b / 2 :=
      ih ((Nat.div_lt_iff_lt_mul (by decide)).2 ha)
        ((Nat.div_lt_iff_lt_mul (by decide)).2 hb)
        (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    have hm : a % 2 = b % 2 := by
      have hbit := h 0 (Nat.zero_lt_succ _)
      change decide (a % 2 = 1) = decide (b % 2 = 1) at hbit
      have ha' := Nat.le_of_lt_succ (Nat.mod_lt a (y := 2) (by decide))
      have hb' := Nat.le_of_lt_succ (Nat.mod_lt b (y := 2) (by decide))
      rcases Nat.lt_or_eq_of_le ha' with ha0 | ha1 <;>
        rcases Nat.lt_or_eq_of_le hb' with hb0 | hb1
      · rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha0),
          Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb0)]
      · simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha0), hb1] at hbit
      · simp [ha1, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb0)] at hbit
      · exact ha1.trans hb1.symm
    calc
      a = a % 2 + 2 * (a / 2) := (Nat.mod_add_div a 2).symm
      _ = b % 2 + 2 * (b / 2) := by rw [hm, hd]
      _ = b := Nat.mod_add_div b 2

private theorem eq_of_bits {a b : EffectMask}
    (h : ∀ i, i < 21 → a.getBit i = b.getBit i) : a = b :=
  BitVec.eq_of_toNat_eq (readBit_ext a.isLt b.isLt h)

private theorem subset_bits (a b : EffectMask) :
    EffectMask.Subset a b ↔
      ∀ i, i < 21 → a.getBit i = true → b.getBit i = true := by
  constructor
  · intro h i _ ha
    have hb := congrArg (fun m : EffectMask => m.getBit i) h
    simpa [getBit_intersect, ha] using hb
  · intro h
    apply eq_of_bits
    intro i hi
    cases ha : a.getBit i
    · simp [getBit_intersect, ha]
    · simp [getBit_intersect, ha, h i hi ha]

private theorem subset_refl (m : EffectMask) : EffectMask.Subset m m :=
  (subset_bits _ _).2 (fun _ _ h => h)

private theorem subset_trans {a b c : EffectMask}
    (hab : EffectMask.Subset a b) (hbc : EffectMask.Subset b c) :
    EffectMask.Subset a c :=
  (subset_bits _ _).2 (fun i hi h => (subset_bits _ _).1 hbc i hi ((subset_bits _ _).1 hab i hi h))

private theorem subset_union_left (a b : EffectMask) : EffectMask.Subset a (a ∪ₘ b) :=
  (subset_bits _ _).2 (by intro i _ h; simp [getBit_union, h])

private theorem subset_union_right (a b : EffectMask) : EffectMask.Subset b (a ∪ₘ b) :=
  (subset_bits _ _).2 (by intro i _ h; simp [getBit_union, h])

private theorem union_subset {a b c : EffectMask}
    (ha : EffectMask.Subset a c) (hb : EffectMask.Subset b c) :
    EffectMask.Subset (a ∪ₘ b) c := by
  apply (subset_bits _ _).2
  intro i hi h
  rw [getBit_union, Bool.or_eq_true] at h
  exact h.elim ((subset_bits _ _).1 ha i hi) ((subset_bits _ _).1 hb i hi)

private theorem union_mono {a b c d : EffectMask} (hab : EffectMask.Subset a b)
    (hcd : EffectMask.Subset c d) : EffectMask.Subset (a ∪ₘ c) (b ∪ₘ d) :=
  union_subset (subset_trans hab (subset_union_left _ _))
    (subset_trans hcd (subset_union_right _ _))

private theorem without_mono {a b c d : EffectMask} (hab : EffectMask.Subset a b)
    (hdc : EffectMask.Subset d c) : EffectMask.Subset (a.without c) (b.without d) := by
  apply (subset_bits _ _).2
  intro i hi h
  simp only [getBit_without, Bool.and_eq_true] at h ⊢
  refine ⟨(subset_bits _ _).1 hab i hi h.1, ?_⟩
  cases hd : d.getBit i
  · rfl
  · have hc := (subset_bits _ _).1 hdc i hi hd
    simp [hc] at h

private theorem all_superset (a : EffectMask) : EffectMask.Subset a EffectMask.all := by
  apply (subset_bits _ _).2
  intro i hi _
  have hall : ∀ i : Fin 21, EffectMask.all.getBit i = true := by decide
  exact hall ⟨i, hi⟩

private theorem contains_iff (a b : EffectMask) :
    a.contains b = true ↔ EffectMask.Subset b a := by
  have h : a.intersect b = b.intersect a := by
    apply eq_of_bits
    intro i _
    simp [Bool.and_comm]
  simp [EffectMask.contains, EffectMask.Subset, h]

@[simp] private theorem addWhen_bit (m : EffectMask) (parent i : Nat) (children : EffectMask) :
    (addWhen m parent children).getBit i =
      (m.getBit i || (m.getBit parent && children.getBit i)) := by
  cases h : m.getBit parent <;> simp [addWhen, h, getBit_union]

private theorem step_extensive (m : EffectMask) : EffectMask.Subset m (widenStep m) := by
  apply (subset_bits _ _).2
  intro i _ h
  simp [widenStep, h]

private theorem addWhen_mono {m n : EffectMask} (hmn : EffectMask.Subset m n)
    (parent : Nat) (children : EffectMask) : EffectMask.Subset
      (addWhen m parent children) (addWhen n parent children) := by
  apply (subset_bits _ _).2
  intro i hi h
  simp only [addWhen_bit, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | ⟨hp, hc⟩
  · exact Or.inl ((subset_bits _ _).1 hmn i hi h)
  · have hpBound : parent < 21 := by
      by_cases hb : parent < 21
      · exact hb
      · have ho := readBit_oob m.isLt (Nat.le_of_not_lt hb)
        change m.getBit parent = false at ho
        rw [ho] at hp
        contradiction
    exact Or.inr ⟨(subset_bits _ _).1 hmn parent hpBound hp, hc⟩

private theorem step_mono {m n : EffectMask} (h : EffectMask.Subset m n) :
    EffectMask.Subset (widenStep m) (widenStep n) :=
  addWhen_mono (addWhen_mono (addWhen_mono (addWhen_mono h _ _) _ _) _ _) _ _

private theorem step_bits (m : EffectMask) (i : Nat) :
    (widenStep m).getBit i =
      (m.getBit i || (m.getBit 8 && (EffectMask.bit 7).getBit i) ||
        ((m.getBit 7 || m.getBit 8) && (EffectMask.bit 9).getBit i) ||
        ((m.getBit 9 || (m.getBit 7 || m.getBit 8)) &&
          (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit i) ||
        ((m.getBit 19 || (m.getBit 9 || (m.getBit 7 || m.getBit 8))) &&
          (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit i)) := by
  simp only [widenStep, addWhen_bit,
    show (EffectMask.bit 7).getBit 7 = true from by decide,
    show (EffectMask.bit 7).getBit 9 = false from by decide,
    show (EffectMask.bit 9).getBit 9 = true from by decide,
    show (EffectMask.bit 7).getBit 19 = false from by decide,
    show (EffectMask.bit 9).getBit 19 = false from by decide,
    show (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit 19 = true from by decide,
    Bool.and_false, Bool.and_true, Bool.or_false]

private theorem step_idempotent (m : EffectMask) : widenStep (widenStep m) = widenStep m := by
  apply eq_of_bits
  intro i _
  simp only [step_bits,
    show (EffectMask.bit 7).getBit 7 = true from by decide,
    show (EffectMask.bit 9).getBit 7 = false from by decide,
    show (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit 7 = false from by decide,
    show (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit 7 = false from by decide,
    show (EffectMask.bit 7).getBit 8 = false from by decide,
    show (EffectMask.bit 9).getBit 8 = false from by decide,
    show (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit 8 = false from by decide,
    show (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit 8 = false from by decide,
    show (EffectMask.bit 7).getBit 9 = false from by decide,
    show (EffectMask.bit 9).getBit 9 = true from by decide,
    show (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit 9 = false from by decide,
    show (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit 9 = false from by decide,
    show (EffectMask.bit 7).getBit 19 = false from by decide,
    show (EffectMask.bit 9).getBit 19 = false from by decide,
    show (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit 19 = true from by decide,
    show (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit 19 = false from by decide,
    Bool.and_false, Bool.and_true, Bool.or_false]
  generalize m.getBit i = cur
  generalize m.getBit 8 = asm
  generalize m.getBit 7 = hw
  generalize m.getBit 9 = ffi
  generalize m.getBit 19 = io
  generalize (EffectMask.bit 7).getBit i = setHw
  generalize (EffectMask.bit 9).getBit i = setFfi
  generalize (EffectMask.bit 19 ∪ₘ (EffectMask.bit 0 ∪ₘ EffectMask.bit 1)).getBit i = setIo
  generalize (EffectMask.bit 2 ∪ₘ EffectMask.bit 3).getBit i = setFiles
  revert cur asm hw ffi io setHw setFfi setIo setFiles
  decide

theorem widen_extensive (m : EffectMask) : EffectMask.Subset m (widen m) :=
  subset_trans (step_extensive _) (subset_trans (step_extensive _)
    (subset_trans (step_extensive _) (subset_trans (step_extensive _) (step_extensive _))))

theorem widen_monotone {m n : EffectMask} (h : EffectMask.Subset m n) :
    EffectMask.Subset (widen m) (widen n) :=
  step_mono (step_mono (step_mono (step_mono (step_mono h))))

theorem widen_idempotent (m : EffectMask) : widen (widen m) = widen m := by
  simp only [widen, step_idempotent]

/-! ## Sorted contract parameters and validity -/

private theorem nat_beq_refl (a : Nat) : (a == a) = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

private theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h
    subst h
    exact nat_beq_refl a

private theorem nat_bne_iff (a b : Nat) : (a != b) = true ↔ a ≠ b := by
  unfold bne
  by_cases h : a = b
  · subst h
    rw [nat_beq_refl a]
    simp
  · have hb : (a == b) = false := by
      cases hbeq : (a == b) with
      | false => rfl
      | true => exact absurd ((nat_beq_iff a b).1 hbeq) h
    rw [hb]
    simp [h]

private theorem param_lt_iff (a b : EffectParamId) :
    a.lt b = true ↔
      a.file < b.file ∨ (a.file = b.file ∧ a.start < b.start) ∨
        (a.file = b.file ∧ a.start = b.start ∧ a.index < b.index) := by
  rcases a with ⟨af, as, ai⟩
  rcases b with ⟨bf, bs, bi⟩
  simp only [EffectParamId.lt]
  by_cases hf : af = bf
  · have hbne : (af != bf) = false := by
      cases h : (af != bf) with
      | false => rfl
      | true => exact absurd ((nat_bne_iff af bf).1 h) (fun hne => hne hf)
    simp only [hbne, Bool.false_eq_true, ite_false]
    by_cases hs : as = bs
    · have hbne2 : (as != bs) = false := by
        cases h : (as != bs) with
        | false => rfl
        | true => exact absurd ((nat_bne_iff as bs).1 h) (fun hne => hne hs)
      simp only [hbne2, Bool.false_eq_true, ite_false]
      simp [hf, hs, decide_eq_true_eq]
    · have hbne2 : (as != bs) = true := (nat_bne_iff as bs).2 hs
      simp only [hbne2, ite_true]
      simp [hf, hs, decide_eq_true_eq]
  · have hbne : (af != bf) = true := (nat_bne_iff af bf).2 hf
    simp only [hbne, ite_true]
    simp [hf, decide_eq_true_eq]

private theorem param_lt_trans {a b c : EffectParamId}
    (hab : a.lt b = true) (hbc : b.lt c = true) : a.lt c = true := by
  rw [param_lt_iff] at hab hbc ⊢
  rcases hab with hf | ⟨hf, hs⟩ | ⟨hf, hs, hi⟩
  · rcases hbc with hg | ⟨hg, _⟩ | ⟨hg, _, _⟩
    · exact Or.inl (Nat.lt_trans hf hg)
    · exact Or.inl (hg ▸ hf)
    · exact Or.inl (hg ▸ hf)
  · rcases hbc with hg | ⟨hg, hgs⟩ | ⟨hg, hgs, _⟩
    · exact Or.inl (by rw [hf]; exact hg)
    · exact Or.inr (Or.inl ⟨hf.trans hg, Nat.lt_trans hs hgs⟩)
    · exact Or.inr (Or.inl ⟨hf.trans hg, by rw [← hgs]; exact hs⟩)
  · rcases hbc with hg | ⟨hg, hgs⟩ | ⟨hg, hgs, hgi⟩
    · exact Or.inl (by rw [hf]; exact hg)
    · exact Or.inr (Or.inl ⟨hf.trans hg, by rw [hs]; exact hgs⟩)
    · exact Or.inr (Or.inr ⟨hf.trans hg, hs.trans hgs, Nat.lt_trans hi hgi⟩)

private theorem param_lt_trichotomy (a b : EffectParamId) :
    a = b ∨ a.lt b = true ∨ b.lt a = true := by
  rcases a with ⟨af, as, ai⟩
  rcases b with ⟨bf, bs, bi⟩
  rw [param_lt_iff, param_lt_iff]
  rcases Nat.lt_trichotomy af bf with hf | hf | hf
  · exact Or.inr (Or.inl (Or.inl hf))
  · subst hf
    rcases Nat.lt_trichotomy as bs with hs | hs | hs
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, hs⟩)))
    · subst hs
      rcases Nat.lt_trichotomy ai bi with hi | hi | hi
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, rfl, hi⟩)))
      · exact Or.inl (by simp [hi])
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩)))
  · exact Or.inr (Or.inr (Or.inl hf))

private theorem param_lt_of_ne_of_not_lt {a b : EffectParamId} (hne : a ≠ b)
    (h : a.lt b = false) : b.lt a = true := by
  rcases param_lt_trichotomy a b with heq | hlt | hgt
  · exact absurd heq hne
  · rw [h] at hlt; cases hlt
  · exact hgt

private theorem param_beq_iff (a b : EffectParamId) : (a == b) = true ↔ a = b := by
  cases a with
  | mk af as ai =>
    cases b with
    | mk bf bs bi =>
      change ((af == bf) && ((as == bs) && (ai == bi))) = true ↔
        (EffectParamId.mk af as ai = EffectParamId.mk bf bs bi)
      constructor
      · intro h
        rw [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        rw [nat_beq_iff] at h1
        rw [Bool.and_eq_true] at h2
        obtain ⟨h2, h3⟩ := h2
        rw [nat_beq_iff] at h2 h3
        subst h1; subst h2; subst h3
        rfl
      · intro heq
        have h1 : af = bf := by simpa using congrArg EffectParamId.file heq
        have h2 : as = bs := by simpa using congrArg EffectParamId.start heq
        have h3 : ai = bi := by simpa using congrArg EffectParamId.index heq
        subst h1; subst h2; subst h3
        change ((af == af) && ((as == as) && (ai == ai))) = true
        rw [nat_beq_refl af, nat_beq_refl as, nat_beq_refl ai]
        rfl

private theorem mem_insertSorted (x z : EffectParamId) (xs : List EffectParamId) :
    z ∈ x.insertSorted xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [EffectParamId.insertSorted]
  | cons y ys ih =>
      simp only [EffectParamId.insertSorted]
      split
      · rename_i heq
        have hxy : x = y := (param_beq_iff x y).1 heq
        subst hxy
        simp [List.mem_cons]
      · rename_i hne
        split
        · simp [List.mem_cons]
        · simp [List.mem_cons, ih, or_left_comm]

private theorem pairwise_insertSorted (x : EffectParamId) {xs : List EffectParamId}
    (h : xs.Pairwise (fun a b => a.lt b = true)) :
    (x.insertSorted xs).Pairwise (fun a b => a.lt b = true) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
      have ⟨hy, hys⟩ := List.pairwise_cons.mp h
      simp only [EffectParamId.insertSorted]
      split
      · rename_i heq
        have hxy : x = y := (param_beq_iff x y).1 heq
        subst hxy
        exact h
      · rename_i hne
        have hne' : x ≠ y := fun heq => hne ((param_beq_iff x y).2 heq)
        split
        · rename_i hlt
          refine List.pairwise_cons.mpr ⟨?_, h⟩
          intro z hz
          cases hz with
          | head => exact hlt
          | tail _ hz' => exact param_lt_trans hlt (hy z hz')
        · rename_i hnotlt
          have hnotlt' : x.lt y = false := by
            cases hlx : x.lt y
            · rfl
            · contradiction
          have hyx : y.lt x = true :=
            param_lt_of_ne_of_not_lt hne' hnotlt'
          refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
          intro z hz
          rw [mem_insertSorted] at hz
          cases hz with
          | inl hzx => subst hzx; exact hyx
          | inr hyz => exact hy z hyz

private theorem mem_unionSorted (z : EffectParamId) (xs ys : List EffectParamId) :
    z ∈ EffectParamId.unionSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  unfold EffectParamId.unionSorted
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rw [ih (EffectParamId.insertSorted y xs), mem_insertSorted, List.mem_cons]
      constructor
      · rintro ((rfl | hx) | hy)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hy)
      · rintro (hx | rfl | hy)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hy

private theorem pairwise_unionSorted {xs ys : List EffectParamId}
    (hx : xs.Pairwise (fun a b => a.lt b = true)) :
    (EffectParamId.unionSorted xs ys).Pairwise (fun a b => a.lt b = true) := by
  unfold EffectParamId.unionSorted
  induction ys generalizing xs with
  | nil => exact hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      exact ih (pairwise_insertSorted y hx)

private theorem isSubset_unionSorted_left (xs ys : List EffectParamId) :
    EffectParamId.isSubset xs (EffectParamId.unionSorted xs ys) = true := by
  unfold EffectParamId.isSubset
  rw [List.all_eq_true]
  intro x hx
  rw [List.any_eq_true]
  exact ⟨x, (mem_unionSorted x xs ys).2 (Or.inl hx), decide_eq_true rfl⟩

private theorem isSubset_unionSorted_right (xs ys : List EffectParamId) :
    EffectParamId.isSubset ys (EffectParamId.unionSorted xs ys) = true := by
  unfold EffectParamId.isSubset
  rw [List.all_eq_true]
  intro x hx
  rw [List.any_eq_true]
  exact ⟨x, (mem_unionSorted x xs ys).2 (Or.inr hx), decide_eq_true rfl⟩

private theorem without_disjoint (a b : EffectMask) :
    (a.without b).intersect b = 0#21 := by
  apply eq_of_bits
  intro i _
  simp [getBit_intersect, getBit_without]

private theorem boundary_disjoint_mask (s : ContractSpec) :
    s.boundary.mask.intersect s.mask = 0#21 := by
  cases hs : s.trace with
  | none =>
      simpa [ContractSpec.boundary, hs] using without_disjoint EffectMask.all s.mask
  | some trace =>
      simpa [ContractSpec.boundary, hs] using
        without_disjoint (trace.rawBoundary ∪ₘ
          (if trace.vars.isEmpty && !trace.settled then writeBit else EffectMask.empty))
          s.mask

private theorem writeBit_getBit_iff (i : Nat) (hi : i < 21) :
    writeBit.getBit i = true ↔ i = 20 := by
  have hall : ∀ j : Fin 21, writeBit.getBit j.val = true ↔ j.val = 20 := by
    decide
  exact hall ⟨i, hi⟩

private theorem contains_writeBit_iff (m : EffectMask) :
    m.contains writeBit = true ↔ m.getBit 20 = true := by
  rw [contains_iff, subset_bits]
  constructor
  · intro h
    exact h 20 (by decide) (by decide)
  · intro h i hi hw
    rw [writeBit_getBit_iff i hi] at hw
    subst hw
    exact h

private theorem effectBit_write : effectBit "write" = some writeBit := by
  decide

private theorem permits_write_iff (s : ContractSpec) :
    s.permits "write" = true ↔ s.boundary.mask.getBit 20 = true := by
  unfold ContractSpec.permits
  rw [effectBit_write]
  simp only [Option.any, contains_writeBit_iff]

private theorem boundary_write_implies_mask_false (s : ContractSpec)
    (h : s.boundary.mask.getBit 20 = true) : s.mask.getBit 20 = false := by
  have hdisj := congrArg (fun m : EffectMask => m.getBit 20) (boundary_disjoint_mask s)
  simp only [getBit_intersect, getBit_zero] at hdisj
  simpa [h] using hdisj

private theorem add_trace (s : ContractSpec) (name : String) :
    (s.add name).trace = s.trace := by
  unfold ContractSpec.add
  split
  · rfl
  · cases ContractWord.ofString? name <;> rfl

private theorem fromEffects_fold_invariant (scope : EffectScope) (names : List String) :
    ∀ (spec : ContractSpec) (trace : EffectSet) (seen : Bool),
      spec.trace = none →
      trace.vars.Pairwise (fun a b => a.lt b = true) →
      (let res := names.foldl (ContractSpec.fromEffectsStep scope) (spec, trace, seen)
       res.1.trace = none ∧ res.2.1.vars.Pairwise (fun a b => a.lt b = true)) := by
  induction names with
  | nil =>
      intro spec trace seen hspec hvars
      exact ⟨hspec, hvars⟩
  | cons name rest ih =>
      intro spec trace seen hspec hvars
      simp only [List.foldl_cons]
      refine ih _ _ _ ?_ ?_
      · show (ContractSpec.fromEffectsStep scope (spec, trace, seen) name).1.trace = none
        dsimp only [ContractSpec.fromEffectsStep]
        split
        · dsimp only; exact hspec
        · split
          · simpa [add_trace] using hspec
          · split
            · dsimp only; exact hspec
            · exact hspec
      · show (ContractSpec.fromEffectsStep scope (spec, trace, seen) name).2.1.vars.Pairwise
          (fun a b => a.lt b = true)
        dsimp only [ContractSpec.fromEffectsStep]
        split
        · dsimp only; exact hvars
        · split
          · dsimp only; exact hvars
          · split
            · dsimp only; exact pairwise_insertSorted _ hvars
            · exact hvars

private theorem subst_fold_pairwise (subst : EffectSubst) (ids : List EffectParamId) :
    ∀ (mask : EffectMask) (vars : List EffectParamId) (replaced : Bool),
      vars.Pairwise (fun a b => a.lt b = true) →
      (let res := ids.foldl (ContractSpec.substitutedStep subst) (mask, vars, replaced)
       res.2.1.Pairwise (fun a b => a.lt b = true)) := by
  induction ids with
  | nil => intro mask vars replaced hv; exact hv
  | cons id rest ih =>
      intro mask vars replaced hv
      simp only [List.foldl_cons]
      refine ih _ _ _ ?_
      cases hsub : subst id with
      | none =>
          simpa [hsub] using pairwise_insertSorted id hv
      | some piece =>
          simpa [hsub] using pairwise_unionSorted (xs := vars) (ys := piece.vars) hv

theorem valid_fromEffects (effects : Option (List String)) (scope : EffectScope) :
    (ContractSpec.fromEffects effects scope).Valid := by
  intro trace ht
  cases effects with
  | none => simp [ContractSpec.fromEffects] at ht
  | some names =>
      unfold ContractSpec.fromEffects at ht
      dsimp only at ht
      generalize hfold : names.foldl (ContractSpec.fromEffectsStep scope)
        (({} : ContractSpec), ({} : EffectSet), false) = res at ht
      rcases res with ⟨spec, tr, seen⟩
      dsimp only at ht
      have hinv := fromEffects_fold_invariant scope names
        ({} : ContractSpec) ({} : EffectSet) false rfl (by simp)
      dsimp only at hinv
      rw [hfold] at hinv
      dsimp only at hinv
      rcases hinv with ⟨hnone, hpw⟩
      by_cases hcond : (names.isEmpty || seen) = true
      · simp only [hcond, ↓reduceIte] at ht
        injection ht with htrace
        subst htrace
        refine ⟨hpw, ?_⟩
        have hm : (ContractSpec.fromEffects (some names) scope).mask = spec.mask := by
          unfold ContractSpec.fromEffects
          dsimp only
          rw [hfold]
          dsimp only
          simp only [hcond, ↓reduceIte]
          rfl
        rw [hm]
        exact without_disjoint tr.mask spec.mask
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ht
        rw [hnone] at ht
        cases ht

theorem valid_substituted (s : ContractSpec) (subst : EffectSubst) (h : s.Valid) :
    (s.substituted subst).Valid := by
  intro trace ht
  cases htr : s.trace with
  | none =>
      simp only [ContractSpec.substituted, htr] at ht
      cases ht
  | some tr =>
      have ⟨hpw, hdisj⟩ := h tr htr
      unfold ContractSpec.substituted at ht
      rw [htr] at ht
      dsimp only at ht
      generalize hfold : tr.vars.foldl (ContractSpec.substitutedStep subst)
        (tr.rawBoundary, [], false) = res at ht
      rcases res with ⟨mask, vars, replaced⟩
      dsimp only at ht
      have hpw' := subst_fold_pairwise subst tr.vars tr.rawBoundary [] false (by simp)
      dsimp only at hpw'
      rw [hfold] at hpw'
      dsimp only at hpw'
      cases replaced with
      | false =>
          simp only [Bool.false_eq_true, ite_false] at ht
          rw [htr] at ht
          injection ht with htrace
          rw [← htrace]
          have hm : (s.substituted subst).mask = s.mask := by
            unfold ContractSpec.substituted
            rw [htr]
            dsimp only
            split <;> rfl
          rw [hm]
          exact ⟨hpw, hdisj⟩
      | true =>
          simp only [↓reduceIte] at ht
          injection ht with htrace
          rw [← htrace]
          refine ⟨hpw', ?_⟩
          have hm : (s.substituted subst).mask = s.mask := by
            unfold ContractSpec.substituted
            rw [htr]
            dsimp only
            split <;> rfl
          rw [hm]
          exact without_disjoint mask s.mask

private theorem word_mem_all : ∀ w, w ∈ ContractWord.all
  | .no_alloc => (List.Mem.head _)
  | .pure => (List.Mem.tail _ (List.Mem.head _))
  | .stateless => (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | .idempotent => (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | .thread_safe => (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | .parallel => (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | .reentrant => (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

@[simp] private theorem explicit_true (s : ContractSpec) (w : ContractWord) :
    s.explicit w = true ↔ w ∈ s.explicitWords := by
  simp only [ContractSpec.explicit, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨other, ho, he⟩ => he ▸ ho, fun h => ⟨w, h, rfl⟩⟩

private theorem explicit_has {s : ContractSpec} {w : ContractWord} (h : s.explicit w = true) :
    s.hasWord w = true := by
  cases w <;> simp [ContractSpec.hasWord, h]

private theorem has_no_alloc {s : ContractSpec} (h : s.hasWord .pure = true) :
    s.hasWord .no_alloc = true := by
  simp [ContractSpec.hasWord] at h ⊢
  exact Or.inr h

private theorem has_thread_safe {s : ContractSpec} (h : s.hasWord .parallel = true) :
    s.hasWord .thread_safe = true := by
  simp [ContractSpec.hasWord] at h ⊢
  exact Or.inr h

private theorem mask_bit (words : List ContractWord) (i : Nat) :
    (({ explicitWords := words } : ContractSpec).mask).getBit i = true ↔
      ∃ w, w ∈ words ∧ (contractForbids w).getBit i = true := by
  induction words with
  | nil => simp [ContractSpec.mask, EffectMask.empty]
  | cons word rest ih =>
    change ((contractForbids word ∪ₘ ({ explicitWords := rest } : ContractSpec).mask).getBit i =
      true) ↔ _
    simp only [getBit_union, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨w, hw, hb⟩)
      · exact ⟨word, Or.inl rfl, h⟩
      · exact ⟨w, Or.inr hw, hb⟩
    · rintro ⟨w, (rfl | hw), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, hw, h⟩

private theorem forbids_of_has {s : ContractSpec} {w : ContractWord}
    (h : s.hasWord w = true) : EffectMask.Subset (contractForbids w) s.mask := by
  apply (subset_bits _ _).2
  intro i hi hbit
  apply (mask_bit s.explicitWords i).2
  cases w <;> simp only [ContractSpec.hasWord, Bool.or_eq_true, explicit_true] at h
  case no_alloc =>
    rcases h with h | h
    · exact ⟨.no_alloc, h, hbit⟩
    · have sub : EffectMask.Subset (contractForbids .no_alloc) (contractForbids .pure) := by decide
      exact ⟨.pure, h, (subset_bits _ _).1 sub i hi hbit⟩
  case thread_safe =>
    rcases h with h | h
    · exact ⟨.thread_safe, h, hbit⟩
    · have sub : EffectMask.Subset (contractForbids .thread_safe) (contractForbids .parallel) := by decide
      exact ⟨.parallel, h, (subset_bits _ _).1 sub i hi hbit⟩
  all_goals exact ⟨_, h, hbit⟩

private theorem requires_iff (a b : ContractSpec) :
    a.requiresWords b = true ↔
      (∀ w, a.hasWord w = true → b.hasWord w = true) ∧
      (a.noCapture = true → b.noCapture = true) := by
  simp only [ContractSpec.requiresWords, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  have boolImp (x y : Bool) : (x = false ∨ y = true) ↔ (x = true → y = true) := by
    cases x <;> simp
  simp only [boolImp]
  exact ⟨fun ⟨hw, hc⟩ => ⟨fun w => hw w (word_mem_all w), hc⟩,
    fun ⟨hw, hc⟩ => ⟨fun w _ => hw w, hc⟩⟩

private theorem requires_mask {a b : ContractSpec} (h : a.requiresWords b = true) :
    EffectMask.Subset a.mask b.mask := by
  apply (subset_bits _ _).2
  intro i hi hbit
  obtain ⟨w, hw, hb⟩ := (mask_bit a.explicitWords i).1 hbit
  exact (subset_bits _ _).1 (forbids_of_has ((requires_iff a b).1 h |>.1 w
    (explicit_has ((explicit_true a w).2 hw)))) i hi hb

private theorem vars_refl (vars : List EffectParamId) : EffectParamId.isSubset vars vars = true := by
  simp [EffectParamId.isSubset, List.all_eq_true, List.any_eq_true]

theorem accepts_refl (s : ContractSpec) : s.accepts s = true := by
  have hwords := (requires_iff s s).2 ⟨fun _ h => h, fun h => h⟩
  have hmask := (contains_iff _ _).2 (subset_refl s.boundary.mask)
  simp only [ContractSpec.accepts, hwords, Bool.true_and]
  cases ht : s.trace with
  | none => rfl
  | some t =>
    cases he : t.vars.isEmpty <;> simp [he, EffectSet.contains, hmask, vars_refl]

private theorem ground_vars {s : ContractSpec} (h : s.hasNoVars) : s.boundary.vars = [] := by
  cases ht : s.trace with
  | none => simp [ContractSpec.boundary, ht]
  | some t => simp [ContractSpec.boundary, ht, h t ht]

private theorem ground_accepts_iff {a b : ContractSpec} (ha : a.hasNoVars) (hb : b.hasNoVars) :
    a.accepts b = true ↔ a.requiresWords b = true ∧
      (a.trace = none ∨ EffectMask.Subset b.boundary.mask a.boundary.mask) := by
  have hcontains : a.boundary.contains b.boundary = true ↔
      EffectMask.Subset b.boundary.mask a.boundary.mask := by
    simp [EffectSet.contains, ground_vars hb, EffectParamId.isSubset, contains_iff]
  simp only [ContractSpec.accepts, Bool.and_eq_true]
  cases hta : a.trace with
  | none => simp
  | some ta =>
    have hva := ha ta hta
    cases htb : b.trace with
    | none => simp [hva, hcontains]
    | some tb => simp [hva, hb tb htb, hcontains]

private theorem unspecified_accepts_mask {a b : ContractSpec} (ht : a.trace = none)
    (hw : a.requiresWords b = true) : EffectMask.Subset b.boundary.mask a.boundary.mask := by
  have hbound : a.boundary.mask = EffectMask.all.without a.mask := by
    simp [ContractSpec.boundary, ht]
  rw [hbound]
  cases hb : b.trace <;>
    simpa [ContractSpec.boundary, hb] using
      (without_mono (all_superset _) (requires_mask hw))

theorem accepts_trans_ground {a b c : ContractSpec}
    (ha : a.hasNoVars) (hb : b.hasNoVars) (hc : c.hasNoVars)
    (hab : a.accepts b = true) (hbc : b.accepts c = true) : a.accepts c = true := by
  obtain ⟨hwab, htab⟩ := (ground_accepts_iff ha hb).1 hab
  obtain ⟨hwbc, htbc⟩ := (ground_accepts_iff hb hc).1 hbc
  obtain ⟨wordAB, captureAB⟩ := (requires_iff _ _).1 hwab
  obtain ⟨wordBC, captureBC⟩ := (requires_iff _ _).1 hwbc
  apply (ground_accepts_iff ha hc).2
  refine ⟨(requires_iff _ _).2 ⟨fun w h => wordBC w (wordAB w h), fun h => captureBC (captureAB h)⟩, ?_⟩
  rcases htab with h | h
  · exact Or.inl h
  · exact Or.inr (subset_trans (htbc.elim (fun ht => unspecified_accepts_mask ht hwbc) id) h)

private theorem common_explicit {a b : ContractSpec} {w : ContractWord}
    (h : (a.common b).explicit w = true) : a.hasWord w = true ∧ b.hasWord w = true := by
  have hw := (explicit_true _ _).1 h
  simp only [ContractSpec.common, List.mem_filter, Bool.and_eq_true] at hw
  exact ⟨hw.2.1.2, hw.2.2⟩

private theorem common_has {a b : ContractSpec} {w : ContractWord}
    (h : (a.common b).hasWord w = true) : a.hasWord w = true ∧ b.hasWord w = true := by
  cases w <;> simp only [ContractSpec.hasWord, Bool.or_eq_true] at h
  case no_alloc =>
    exact h.elim common_explicit (fun hp =>
      let ⟨ha, hb⟩ := common_explicit hp
      ⟨has_no_alloc ha, has_no_alloc hb⟩)
  case thread_safe =>
    exact h.elim common_explicit (fun hp =>
      let ⟨ha, hb⟩ := common_explicit hp
      ⟨has_thread_safe ha, has_thread_safe hb⟩)
  all_goals exact common_explicit h

private theorem common_mask_subset_left (a b : ContractSpec) :
    EffectMask.Subset (a.common b).mask a.mask := by
  apply (subset_bits _ _).2
  intro i hi hbit
  have hmask : (a.common b).mask =
      ({ explicitWords := (a.common b).explicitWords } : ContractSpec).mask := rfl
  rw [hmask] at hbit
  obtain ⟨w, hw, hwb⟩ := (mask_bit (a.common b).explicitWords i).1 hbit
  have hx := (List.mem_filter.mp hw).2
  simp only [Bool.and_eq_true] at hx
  exact (subset_bits _ _).1 (forbids_of_has hx.1.2) i hi hwb

private theorem common_mask_subset_right (a b : ContractSpec) :
    EffectMask.Subset (a.common b).mask b.mask := by
  apply (subset_bits _ _).2
  intro i hi hbit
  have hmask : (a.common b).mask =
      ({ explicitWords := (a.common b).explicitWords } : ContractSpec).mask := rfl
  rw [hmask] at hbit
  obtain ⟨w, hw, hwb⟩ := (mask_bit (a.common b).explicitWords i).1 hbit
  have hx := (List.mem_filter.mp hw).2
  simp only [Bool.and_eq_true] at hx
  exact (subset_bits _ _).1 (forbids_of_has hx.2) i hi hwb

private theorem common_mask_getBit20_false_left {a b : ContractSpec}
    (ham : a.mask.getBit 20 = false) : (a.common b).mask.getBit 20 = false := by
  cases hb : (a.common b).mask.getBit 20
  · rfl
  · have hsub := (subset_bits _ _).1 (common_mask_subset_left a b) 20 (by decide) hb
    rw [ham] at hsub
    cases hsub

private theorem common_mask_getBit20_false_right {a b : ContractSpec}
    (hbm : b.mask.getBit 20 = false) : (a.common b).mask.getBit 20 = false := by
  cases hb : (a.common b).mask.getBit 20
  · rfl
  · have hsub := (subset_bits _ _).1 (common_mask_subset_right a b) 20 (by decide) hb
    rw [hbm] at hsub
    cases hsub

private theorem raw_union_bounds (a b : EffectSet) :
    EffectMask.Subset a.rawBoundary (a.union b).rawBoundary ∧
      EffectMask.Subset b.rawBoundary (a.union b).rawBoundary := by
  cases ha : a.settled <;> cases hb : b.settled <;>
    simp only [EffectSet.rawBoundary, EffectSet.union, ha, hb,
      Bool.false_eq_true, Bool.false_and, Bool.true_and, ite_false, ite_true]
  · exact ⟨widen_monotone (subset_union_left _ _), widen_monotone (subset_union_right _ _)⟩
  · exact ⟨widen_monotone (subset_union_left _ _), subset_trans (subset_union_right _ _) (widen_extensive _)⟩
  · exact ⟨subset_trans (subset_union_left _ _) (widen_extensive _), widen_monotone (subset_union_right _ _)⟩
  · exact ⟨subset_union_left _ _, subset_union_right _ _⟩

private theorem rawBoundary_extensive (s : EffectSet) :
    EffectMask.Subset s.mask s.rawBoundary := by
  cases hs : s.settled <;> simp [EffectSet.rawBoundary, hs]
  · exact widen_extensive s.mask
  · exact subset_refl s.mask

private theorem rawBoundary_mono {s t : EffectSet}
    (hset : s.settled = t.settled) (hmask : EffectMask.Subset s.mask t.mask) :
    EffectMask.Subset s.rawBoundary t.rawBoundary := by
  cases hs : s.settled <;> cases ht : t.settled
  · simp only [EffectSet.rawBoundary, hs, ht, Bool.false_eq_true, ite_false]
    exact widen_monotone hmask
  · simp_all
  · simp_all
  · simp only [EffectSet.rawBoundary, hs, ht, ite_true]
    exact hmask

private def writePart (t : EffectSet) : EffectMask :=
  if t.vars.isEmpty && !t.settled then writeBit else EffectMask.empty

private theorem boundary_some_mask {s : ContractSpec} {t : EffectSet}
    (h : s.trace = some t) :
    s.boundary.mask = ((t.rawBoundary ∪ₘ writePart t).without s.mask) := by
  simp [ContractSpec.boundary, h, writePart]

private theorem writePart_congr {s t : EffectSet}
    (hv : s.vars = t.vars) (hs : s.settled = t.settled) :
    writePart s = writePart t := by
  simp [writePart, hv, hs]

private theorem writePart_subset_union_empty {a b : EffectSet}
    (hav : a.vars.isEmpty = true) (huv : (a.union b).vars.isEmpty = true) :
    EffectMask.Subset (writePart a) (writePart (a.union b)) := by
  have huv' : EffectParamId.unionSorted a.vars b.vars = [] := List.isEmpty_iff.mp huv
  cases ha : a.settled <;> cases hb : b.settled <;>
    simp only [writePart, EffectSet.union, ha, hb, hav, huv',
      Bool.true_and, Bool.false_and] <;> decide

private theorem writePart_subset_union_right_empty {a b : EffectSet}
    (hbv : b.vars.isEmpty = true) (huv : (a.union b).vars.isEmpty = true) :
    EffectMask.Subset (writePart b) (writePart (a.union b)) := by
  have huv' : EffectParamId.unionSorted a.vars b.vars = [] := List.isEmpty_iff.mp huv
  cases ha : a.settled <;> cases hb : b.settled <;>
    simp only [writePart, EffectSet.union, ha, hb, hbv, huv',
      Bool.true_and, Bool.false_and] <;> decide

private theorem boundary_getBit20_of_trace_none (s : ContractSpec)
    (h : s.mask.getBit 20 = false) (ht : s.trace = none) :
    s.boundary.mask.getBit 20 = true := by
  have hbound : s.boundary.mask = EffectMask.all.without s.mask := by
    simp [ContractSpec.boundary, ht]
  rw [hbound]
  have hall : EffectMask.all.getBit 20 = true := by decide
  simp [getBit_without, hall, h]

private theorem boundary_getBit20_of_trace_some (s : ContractSpec)
    (h : s.mask.getBit 20 = false) {t : EffectSet} (ht : s.trace = some t)
    (htm : t.mask.getBit 20 = true) :
    s.boundary.mask.getBit 20 = true := by
  rw [boundary_some_mask ht]
  have hraw := (subset_bits _ _).1 (rawBoundary_extensive t) 20 (by decide) htm
  simp [getBit_without, getBit_union, hraw, h]

private theorem isEmpty_unionSorted_left {xs ys : List EffectParamId}
    (h : (EffectParamId.unionSorted xs ys).isEmpty = true) : xs.isEmpty = true := by
  rw [List.isEmpty_iff] at h ⊢
  cases xs with
  | nil => rfl
  | cons x rest =>
      have hmem := (mem_unionSorted x (x :: rest) ys).2 (Or.inl (List.Mem.head rest))
      rw [h] at hmem
      cases hmem

private theorem isEmpty_unionSorted_right {xs ys : List EffectParamId}
    (h : (EffectParamId.unionSorted xs ys).isEmpty = true) : ys.isEmpty = true := by
  rw [List.isEmpty_iff] at h ⊢
  cases ys with
  | nil => rfl
  | cons y rest =>
      have hmem := (mem_unionSorted y xs (y :: rest)).2 (Or.inr (List.Mem.head rest))
      rw [h] at hmem
      cases hmem

private theorem intersect_zero_of_subset {m x y : EffectMask}
    (h : m.intersect x = 0#21) (hsub : EffectMask.Subset y x) :
    m.intersect y = 0#21 := by
  apply eq_of_bits
  intro i hi
  have hh := congrArg (fun z : EffectMask => z.getBit i) h
  simp only [getBit_intersect, getBit_zero] at hh
  cases hm : m.getBit i
  · simp [getBit_intersect, getBit_zero, hm]
  · cases hy : y.getBit i
    · simp [getBit_intersect, getBit_zero, hm, hy]
    · have hx := (subset_bits _ _).1 hsub i hi hy
      simp [hm, hx] at hh

private theorem union_intersect_zero {m1 m2 x : EffectMask}
    (h1 : m1.intersect x = 0#21) (h2 : m2.intersect x = 0#21) :
    (m1.union m2).intersect x = 0#21 := by
  apply eq_of_bits
  intro i hi
  have h1i := congrArg (fun z : EffectMask => z.getBit i) h1
  have h2i := congrArg (fun z : EffectMask => z.getBit i) h2
  simp only [getBit_intersect, getBit_zero] at h1i h2i
  simp only [getBit_intersect, getBit_union, getBit_zero]
  cases hb1 : m1.getBit i <;> cases hb2 : m2.getBit i <;>
    cases hx : x.getBit i <;> simp_all

private theorem intersect_boundary_zero_of_subset {c : ContractSpec} {x : EffectMask}
    (h : c.boundary.mask.contains writeBit = true)
    (hsub : EffectMask.Subset x c.mask) :
    writeBit.intersect x = 0#21 := by
  apply eq_of_bits
  intro i hi
  have hc := (subset_bits _ _).1 ((contains_iff _ _).1 h) i hi
  have hdisj := congrArg (fun m : EffectMask => m.getBit i) (boundary_disjoint_mask c)
  simp only [getBit_intersect, getBit_zero] at hdisj
  have hsubi := (subset_bits _ _).1 hsub i hi
  cases hw : writeBit.getBit i
  · simp [getBit_intersect, getBit_zero, hw]
  · have hbnd : c.boundary.mask.getBit i = true := hc hw
    have hnomask : c.mask.getBit i = false := by
      simpa [hbnd] using hdisj
    cases hcm : x.getBit i
    · simp [getBit_intersect, getBit_zero, hw, hcm]
    · have := hsubi hcm
      rw [hnomask] at this
      cases this

private theorem intersect_common_zero_of_boundary {a b : ContractSpec}
    (h : a.boundary.mask.contains writeBit = true) :
    writeBit.intersect (a.common b).mask = 0#21 :=
  intersect_boundary_zero_of_subset h (common_mask_subset_left a b)

private theorem intersect_common_zero_of_boundary_right {a b : ContractSpec}
    (h : b.boundary.mask.contains writeBit = true) :
    writeBit.intersect (a.common b).mask = 0#21 :=
  intersect_boundary_zero_of_subset h (common_mask_subset_right a b)

theorem valid_common (a b : ContractSpec) (ha : a.Valid) (hb : b.Valid) :
    (a.common b).Valid := by
  intro trace ht
  cases hta : a.trace with
  | none =>
      simp only [ContractSpec.common, hta] at ht
      cases ht
  | some ta =>
      cases htb : b.trace with
      | none =>
          simp only [ContractSpec.common, hta, htb] at ht
          cases ht
      | some tb =>
          simp only [ContractSpec.common, hta, htb] at ht
          obtain ⟨hpwa, hdisja⟩ := ha ta hta
          obtain ⟨hpwb, hdisjb⟩ := hb tb htb
          have hpair : (ta.vars.Pairwise (fun a b => a.lt b = true)) →
              ((ta.union tb).vars).Pairwise (fun a b => a.lt b = true) := by
            intro h
            simpa [EffectSet.union] using
              pairwise_unionSorted (xs := ta.vars) (ys := tb.vars) h
          have h1 : ta.mask.intersect (a.common b).mask = 0#21 :=
            intersect_zero_of_subset hdisja (common_mask_subset_left a b)
          have h2 : tb.mask.intersect (a.common b).mask = 0#21 :=
            intersect_zero_of_subset hdisjb (common_mask_subset_right a b)
          have h12 : (ta.mask.union tb.mask).intersect (a.common b).mask = 0#21 :=
            union_intersect_zero h1 h2
          have hpair' := hpair hpwa
          by_cases hcond : (a.boundary.mask.contains writeBit ||
              b.boundary.mask.contains writeBit) = true
          · rw [ite_eq_left hcond] at ht
            injection ht with htrace
            rw [← htrace]
            refine ⟨?_, ?_⟩
            · simpa [EffectSet.union] using hpair'
            · simp only [EffectSet.union]
              apply union_intersect_zero h12
              have hcond' : (a.boundary.mask.contains writeBit ||
                  b.boundary.mask.contains writeBit) = true := hcond
              simp only [Bool.or_eq_true] at hcond'
              exact hcond'.elim
                (fun hl => intersect_common_zero_of_boundary hl)
                (fun hr => intersect_common_zero_of_boundary_right hr)
          · rw [ite_eq_right hcond] at ht
            injection ht with htrace
            rw [← htrace]
            refine ⟨?_, ?_⟩
            · simpa [EffectSet.union] using hpair'
            · simpa [EffectSet.union] using h12

private theorem common_requires_left (a b : ContractSpec) :
    (a.common b).requiresWords a = true :=
  (requires_iff _ _).2 ⟨fun _ h => (common_has h).1,
    fun h => ((Bool.and_eq_true _ _).mp h).1⟩

private theorem common_requires_right (a b : ContractSpec) :
    (a.common b).requiresWords b = true :=
  (requires_iff _ _).2 ⟨fun _ h => (common_has h).2,
    fun h => ((Bool.and_eq_true _ _).mp h).2⟩

private theorem common_boundary_contains_left {a b : ContractSpec} {ta tb t' : EffectSet}
    (hta : a.trace = some ta) (_htb : b.trace = some tb)
    (ht' : (a.common b).trace = some t')
    (hv : t'.vars = (ta.union tb).vars)
    (hs : t'.settled = (ta.union tb).settled)
    (hm : EffectMask.Subset (ta.union tb).mask t'.mask)
    (hreq : (a.common b).requiresWords a = true)
    (hu : (ta.union tb).vars.isEmpty = true) :
    (a.common b).boundary.contains a.boundary = true := by
  have htaEmpty : ta.vars.isEmpty = true := isEmpty_unionSorted_left hu
  have htaBound : a.boundary.mask = (ta.rawBoundary ∪ₘ writePart ta).without a.mask :=
    boundary_some_mask hta
  have hcomBound : (a.common b).boundary.mask =
      (t'.rawBoundary ∪ₘ writePart t').without (a.common b).mask :=
    boundary_some_mask ht'
  have hrawMerged : EffectMask.Subset (ta.union tb).rawBoundary t'.rawBoundary :=
    rawBoundary_mono hs.symm hm
  have hraw : EffectMask.Subset ta.rawBoundary t'.rawBoundary :=
    subset_trans (raw_union_bounds ta tb).1 hrawMerged
  have hwp : EffectMask.Subset (writePart ta) (writePart t') := by
    rw [writePart_congr hv hs]
    exact writePart_subset_union_empty htaEmpty hu
  have hparts : EffectMask.Subset (ta.rawBoundary ∪ₘ writePart ta)
      (t'.rawBoundary ∪ₘ writePart t') := union_mono hraw hwp
  have hreqMask : EffectMask.Subset (a.common b).mask a.mask := requires_mask hreq
  have hmasksub : EffectMask.Subset a.boundary.mask (a.common b).boundary.mask := by
    rw [hcomBound, htaBound]
    exact without_mono hparts hreqMask
  have hcMask : (a.common b).boundary.mask.contains a.boundary.mask = true :=
    (contains_iff _ _).2 hmasksub
  rw [EffectSet.contains, hcMask]
  simp only [Bool.true_and]
  have hbVars : (a.common b).boundary.vars = (ta.union tb).vars := by
    simp [ContractSpec.boundary, ht', hv]
  have haVars : a.boundary.vars = ta.vars := by
    simp [ContractSpec.boundary, hta]
  rw [haVars, hbVars, EffectSet.union]
  exact isSubset_unionSorted_left ta.vars tb.vars

private theorem common_boundary_contains_right {a b : ContractSpec} {ta tb t' : EffectSet}
    (_hta : a.trace = some ta) (htb : b.trace = some tb)
    (ht' : (a.common b).trace = some t')
    (hv : t'.vars = (ta.union tb).vars)
    (hs : t'.settled = (ta.union tb).settled)
    (hm : EffectMask.Subset (ta.union tb).mask t'.mask)
    (hreq : (a.common b).requiresWords b = true)
    (hu : (ta.union tb).vars.isEmpty = true) :
    (a.common b).boundary.contains b.boundary = true := by
  have htbEmpty : tb.vars.isEmpty = true := isEmpty_unionSorted_right hu
  have htbBound : b.boundary.mask = (tb.rawBoundary ∪ₘ writePart tb).without b.mask :=
    boundary_some_mask htb
  have hcomBound : (a.common b).boundary.mask =
      (t'.rawBoundary ∪ₘ writePart t').without (a.common b).mask :=
    boundary_some_mask ht'
  have hrawMerged : EffectMask.Subset (ta.union tb).rawBoundary t'.rawBoundary :=
    rawBoundary_mono hs.symm hm
  have hraw : EffectMask.Subset tb.rawBoundary t'.rawBoundary :=
    subset_trans (raw_union_bounds ta tb).2 hrawMerged
  have hwp : EffectMask.Subset (writePart tb) (writePart t') := by
    rw [writePart_congr hv hs]
    exact writePart_subset_union_right_empty htbEmpty hu
  have hparts : EffectMask.Subset (tb.rawBoundary ∪ₘ writePart tb)
      (t'.rawBoundary ∪ₘ writePart t') := union_mono hraw hwp
  have hreqMask : EffectMask.Subset (a.common b).mask b.mask := requires_mask hreq
  have hmasksub : EffectMask.Subset b.boundary.mask (a.common b).boundary.mask := by
    rw [hcomBound, htbBound]
    exact without_mono hparts hreqMask
  have hcMask : (a.common b).boundary.mask.contains b.boundary.mask = true :=
    (contains_iff _ _).2 hmasksub
  rw [EffectSet.contains, hcMask]
  simp only [Bool.true_and]
  have hbVars : (a.common b).boundary.vars = (ta.union tb).vars := by
    simp [ContractSpec.boundary, ht', hv]
  have hbVars' : b.boundary.vars = tb.vars := by
    simp [ContractSpec.boundary, htb]
  rw [hbVars', hbVars, EffectSet.union]
  exact isSubset_unionSorted_right ta.vars tb.vars

private theorem common_trace_with_write {a b : ContractSpec} {ta tb : EffectSet}
    (hta : a.trace = some ta) (htb : b.trace = some tb)
    (hcond : (a.boundary.mask.contains writeBit ||
      b.boundary.mask.contains writeBit) = true) :
    (a.common b).trace = some { ta.union tb with
      mask := (ta.union tb).mask.union writeBit } := by
  unfold ContractSpec.common
  simp [hta, htb, hcond]

private theorem common_trace_plain {a b : ContractSpec} {ta tb : EffectSet}
    (hta : a.trace = some ta) (htb : b.trace = some tb)
    (hcond : ¬ (a.boundary.mask.contains writeBit ||
      b.boundary.mask.contains writeBit) = true) :
    (a.common b).trace = some (ta.union tb) := by
  unfold ContractSpec.common
  simp [hta, htb, hcond]

theorem common_accepts_left (a b : ContractSpec) :
    (a.common b).accepts a = true := by
  have hreq := common_requires_left a b
  unfold ContractSpec.accepts
  rw [hreq]
  simp only [Bool.true_and]
  cases hta : a.trace with
  | none => simp [ContractSpec.common, hta]
  | some ta =>
      cases htb : b.trace with
      | none => simp [ContractSpec.common, hta, htb]
      | some tb =>
          by_cases hcond : (a.boundary.mask.contains writeBit ||
              b.boundary.mask.contains writeBit) = true
          · have htr := common_trace_with_write (a := a) (b := b) hta htb hcond
            rw [htr]
            dsimp only
            by_cases hu : ((ta.union tb).vars.isEmpty) = true
            · have htaEmpty := isEmpty_unionSorted_left hu
              simp only [hu, htaEmpty, Bool.true_and, ite_true]
              refine common_boundary_contains_left hta htb htr ?_ ?_ ?_ hreq hu
              · rfl
              · rfl
              · exact subset_union_left _ _
            · simp only [hu, Bool.false_eq_true, ite_false]
              simpa [EffectSet.union] using isSubset_unionSorted_left ta.vars tb.vars
          · have htr := common_trace_plain (a := a) (b := b) hta htb hcond
            rw [htr]
            dsimp only
            by_cases hu : ((ta.union tb).vars.isEmpty) = true
            · have htaEmpty := isEmpty_unionSorted_left hu
              simp only [hu, htaEmpty, Bool.true_and, ite_true]
              refine common_boundary_contains_left hta htb htr ?_ ?_ ?_ hreq hu
              · rfl
              · rfl
              · exact subset_refl _
            · simp only [hu, Bool.false_eq_true, ite_false]
              simpa [EffectSet.union] using isSubset_unionSorted_left ta.vars tb.vars

theorem common_accepts_right (a b : ContractSpec) :
    (a.common b).accepts b = true := by
  have hreq := common_requires_right a b
  unfold ContractSpec.accepts
  rw [hreq]
  simp only [Bool.true_and]
  cases hta : a.trace with
  | none => simp [ContractSpec.common, hta]
  | some ta =>
      cases htb : b.trace with
      | none => simp [ContractSpec.common, hta, htb]
      | some tb =>
          by_cases hcond : (a.boundary.mask.contains writeBit ||
              b.boundary.mask.contains writeBit) = true
          · have htr := common_trace_with_write (a := a) (b := b) hta htb hcond
            rw [htr]
            dsimp only
            by_cases hu : ((ta.union tb).vars.isEmpty) = true
            · have htbEmpty := isEmpty_unionSorted_right hu
              simp only [hu, htbEmpty, Bool.true_and, ite_true]
              refine common_boundary_contains_right hta htb htr ?_ ?_ ?_ hreq hu
              · rfl
              · rfl
              · exact subset_union_left _ _
            · simp only [hu, Bool.false_eq_true, ite_false]
              simpa [EffectSet.union] using isSubset_unionSorted_right ta.vars tb.vars
          · have htr := common_trace_plain (a := a) (b := b) hta htb hcond
            rw [htr]
            dsimp only
            by_cases hu : ((ta.union tb).vars.isEmpty) = true
            · have htbEmpty := isEmpty_unionSorted_right hu
              simp only [hu, htbEmpty, Bool.true_and, ite_true]
              refine common_boundary_contains_right hta htb htr ?_ ?_ ?_ hreq hu
              · rfl
              · rfl
              · exact subset_refl _
            · simp only [hu, Bool.false_eq_true, ite_false]
              simpa [EffectSet.union] using isSubset_unionSorted_right ta.vars tb.vars

theorem common_accepts_left_ground {a b : ContractSpec} (_ha : a.hasNoVars) (_hb : b.hasNoVars) :
    (a.common b).accepts a = true := common_accepts_left a b

theorem common_accepts_right_ground {a b : ContractSpec} (_ha : a.hasNoVars) (_hb : b.hasNoVars) :
    (a.common b).accepts b = true := common_accepts_right a b

private theorem listIndexOf_go_lt (xs : List String) (s : String) :
    ∀ (start : Nat) {i : Nat},
      listIndexOf.go s xs start = some i → i < xs.length + start := by
  induction xs with
  | nil => intro start i h; simp [listIndexOf.go] at h
  | cons x rest ih =>
      intro start i h
      simp only [listIndexOf.go, List.length_cons] at h ⊢
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        calc
          start = start + 0 := (Nat.add_zero start).symm
          _ < start + (rest.length + 1) :=
            Nat.add_lt_add_left (Nat.succ_pos rest.length) start
          _ = rest.length + 1 + start := Nat.add_comm start (rest.length + 1)
      · have h' := ih (start + 1) h
        have heq : rest.length + (start + 1) = rest.length + 1 + start := by
          rw [Nat.add_comm start 1, Nat.add_assoc]
        rw [← heq]
        exact h'

private theorem listIndexOf_lt (xs : List String) (s : String) {i : Nat}
    (h : listIndexOf xs s = some i) : i < xs.length := by
  unfold listIndexOf at h
  have hlt := listIndexOf_go_lt xs s 0 h
  simpa using hlt

private theorem effectBitIndex_lt (name : String) {i : Nat}
    (h : effectBitIndex name = some i) : i < 21 := by
  unfold effectBitIndex at h
  cases hobs : listIndexOf observableWords name with
  | none =>
      simp only [hobs] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold writeBitIndex
        decide
      · cases h
  | some j =>
      simp only [hobs] at h
      simp only [Option.some.injEq] at h
      subst h
      have hj := listIndexOf_lt observableWords name hobs
      have hlen : observableWords.length = 20 := by decide
      rw [hlen] at hj
      exact Nat.lt_trans hj (Nat.lt_succ_self 20)

private theorem effectBit_ne_zero (effect : String) {bit : EffectMask}
    (h : effectBit effect = some bit) : bit ≠ 0#21 := by
  unfold effectBit at h
  cases hi : effectBitIndex effect with
  | none => simp [hi] at h
  | some idx =>
      simp only [hi, Option.map_some, Option.some.injEq] at h
      subst h
      have hlt := effectBitIndex_lt effect hi
      have hgetall : ∀ j : Fin 21,
          (EffectMask.bit j.val).getBit j.val = true := by
        decide
      have hget := hgetall ⟨idx, hlt⟩
      intro hzero
      have hthis := congrArg (fun m : EffectMask => m.getBit idx) hzero
      simp [hget, getBit_zero] at hthis

theorem forbids_disjoint_permits (s : ContractSpec) (effect : String)
    (_h : s.Valid) (hf : s.forbids effect = true) : s.permits effect = false := by
  unfold ContractSpec.forbids at hf
  unfold ContractSpec.permits
  cases hbit : effectBit effect with
  | none => simp [hbit] at hf
  | some bit =>
      simp only [hbit, Option.any] at hf ⊢
      cases hp : s.boundary.mask.contains bit
      · rfl
      · exfalso
        have hsubMask : EffectMask.Subset bit s.mask := (contains_iff _ _).1 hf
        have hsubBnd : EffectMask.Subset bit s.boundary.mask := (contains_iff _ _).1 hp
        have hsub0 : EffectMask.Subset bit (s.boundary.mask.intersect s.mask) := by
          apply (subset_bits _ _).2
          intro i hi hbi
          simp only [getBit_intersect, Bool.and_eq_true]
          exact ⟨(subset_bits _ _).1 hsubBnd i hi hbi,
            (subset_bits _ _).1 hsubMask i hi hbi⟩
        rw [boundary_disjoint_mask s] at hsub0
        have hz : bit.intersect 0#21 = 0#21 := by
          apply eq_of_bits
          intro i _
          simp [getBit_intersect]
        have hbitZero : bit = 0#21 := hsub0.symm.trans hz
        exact effectBit_ne_zero effect hbit hbitZero

theorem common_keeps_write_left (a b : ContractSpec) (h : a.permits "write" = true) :
    (a.common b).permits "write" = true := by
  rw [permits_write_iff] at h ⊢
  have ham := boundary_write_implies_mask_false a h
  have hcm := common_mask_getBit20_false_left (a := a) (b := b) ham
  cases hta : a.trace with
  | none =>
      have htr : (a.common b).trace = none := by simp [ContractSpec.common, hta]
      exact boundary_getBit20_of_trace_none (a.common b) hcm htr
  | some ta =>
      cases htb : b.trace with
      | none =>
          have htr : (a.common b).trace = none := by simp [ContractSpec.common, hta, htb]
          exact boundary_getBit20_of_trace_none (a.common b) hcm htr
      | some tb =>
          have hcond : (a.boundary.mask.contains writeBit ||
              b.boundary.mask.contains writeBit) = true := by
            rw [Bool.or_eq_true]
            exact Or.inl ((contains_writeBit_iff _).2 h)
          have htr := common_trace_with_write (a := a) (b := b) hta htb hcond
          have htm : (({ ta.union tb with
              mask := (ta.union tb).mask.union writeBit } : EffectSet).mask).getBit 20 = true := by
            dsimp only
            rw [getBit_union]
            simp [show writeBit.getBit 20 = true from by decide]
          exact boundary_getBit20_of_trace_some (a.common b) hcm htr htm

theorem common_keeps_write_right (a b : ContractSpec) (h : b.permits "write" = true) :
    (a.common b).permits "write" = true := by
  rw [permits_write_iff] at h ⊢
  have hbm := boundary_write_implies_mask_false b h
  have hcm := common_mask_getBit20_false_right (a := a) (b := b) hbm
  cases hta : a.trace with
  | none =>
      have htr : (a.common b).trace = none := by simp [ContractSpec.common, hta]
      exact boundary_getBit20_of_trace_none (a.common b) hcm htr
  | some ta =>
      cases htb : b.trace with
      | none =>
          have htr : (a.common b).trace = none := by simp [ContractSpec.common, hta, htb]
          exact boundary_getBit20_of_trace_none (a.common b) hcm htr
      | some tb =>
          have hcond : (a.boundary.mask.contains writeBit ||
              b.boundary.mask.contains writeBit) = true := by
            rw [Bool.or_eq_true]
            exact Or.inr ((contains_writeBit_iff _).2 h)
          have htr := common_trace_with_write (a := a) (b := b) hta htb hcond
          have htm : (({ ta.union tb with
              mask := (ta.union tb).mask.union writeBit } : EffectSet).mask).getBit 20 = true := by
            dsimp only
            rw [getBit_union]
            simp [show writeBit.getBit 20 = true from by decide]
          exact boundary_getBit20_of_trace_some (a.common b) hcm htr htm

private theorem missing_subst (vars : List EffectParamId) (mask : EffectMask)
    (acc : List EffectParamId) (replaced : Bool) :
    (vars.foldl (ContractSpec.substitutedStep (fun _ => none)) (mask, acc, replaced)).2.2 =
      replaced := by
  induction vars generalizing mask acc replaced with
  | nil => rfl
  | cons id rest ih =>
      simp only [List.foldl_cons]
      dsimp only [ContractSpec.substitutedStep]
      exact ih mask (id.insertSorted acc) replaced

theorem substituted_empty_eq (s : ContractSpec) : s.substituted (fun _ => none) = s := by
  cases ht : s.trace with
  | none => simp [ContractSpec.substituted, ht]
  | some t =>
      unfold ContractSpec.substituted
      rw [ht]
      dsimp only
      generalize hfold : t.vars.foldl (ContractSpec.substitutedStep (fun _ => none))
        (t.rawBoundary, [], false) = res
      rcases res with ⟨mask, vars, replaced⟩
      have hfalse := missing_subst t.vars t.rawBoundary [] false
      rw [hfold] at hfalse
      dsimp only at hfalse
      rw [hfalse]
      rfl

private def fromWords := ContractSpec.fromWords
private def pureSpec := fromWords ["pure"]
private def noAlloc := fromWords ["no_alloc"]
private def noContract := fromWords []

theorem pure_permits_only_panic (effect : String) :
    pureSpec.permits effect = true ↔ effect = "panic" := by
  let effects := observableWords ++ [writeWord]
  have known : effects.all (fun w => pureSpec.permits w == sameWord w "panic") = true := by decide
  have membership : ∀ xs : List String, Decidable (effect ∈ xs) := by
    intro xs
    induction xs with
    | nil => exact isFalse List.not_mem_nil
    | cons word rest ih =>
      let hd := @instDecidableOr (effect = word) (effect ∈ rest) (String.decEq effect word) ih
      exact @decidable_of_iff _ _ List.mem_cons.symm hd
  letI := membership effects
  by_cases h : effect ∈ effects
  · have hw := List.all_eq_true.mp known effect h
    rw [eq_of_beq hw]
    simp [sameWord]
  · have hb : effectBit effect = none := by
      simp only [effectBit, effectBitIndex]
      have idx : ∀ words, effect ∉ words → listIndexOf words effect = none := by
        intro words hn
        unfold listIndexOf
        generalize 0 = start
        induction words generalizing start with
        | nil => rfl
        | cons word rest ih =>
          simp only [List.mem_cons, not_or] at hn
          simp [listIndexOf.go, sameWord, Ne.symm hn.1, ih hn.2]
      have hn : effect ∉ observableWords := fun hw => h (List.mem_append_left _ hw)
      have hw : effect ≠ writeWord := fun he => h (he ▸ List.mem_append_right observableWords (List.Mem.head []))
      rw [idx _ hn]
      simp [sameWord, hw]
    have hp : effect ≠ "panic" := fun he => h (he ▸ List.mem_append_left [writeWord] (List.Mem.tail "alloc" (List.Mem.head _)))
    simp [ContractSpec.permits, hb, hp]

theorem pure_implies_no_alloc (s : ContractSpec) (h : s.has "pure" = true) :
    s.has "no_alloc" = true :=
  has_no_alloc h

theorem parallel_implies_thread_safe (s : ContractSpec) (h : s.has "parallel" = true) :
    s.has "thread_safe" = true :=
  has_thread_safe h

private def e0 : EffectParamId := ⟨0, 0, 0⟩
private def scope : EffectScope := [("E0", e0)]
private def replaceE0 (s : EffectSet) : EffectSubst :=
  fun id => if id == e0 then some s else none

theorem substituted_io_permits_fs :
    ((ContractSpec.fromEffects (some ["io", "E0"]) scope).substituted
      (replaceE0 { settled := true })).permits "fs" = true := by decide

theorem substituted_ffi_no_alloc_forbids_alloc :
    let s := (ContractSpec.fromEffects (some ["ffi", "no_alloc", "E0"]) scope).substituted
      (replaceE0 { settled := true })
    s.forbids "alloc" = true ∧ s.permits "alloc" = false := by decide

theorem substituted_preserves_callee_forbids :
    let callee := ContractSpec.fromEffects (some ["ffi", "no_alloc"]) []
    let poly := ContractSpec.fromEffects (some ["E0"]) scope
    let applied := poly.substituted (replaceE0 callee.boundary)
    callee.boundary.settled = false ∧
      applied.permits "ffi" = true ∧
      applied.permits "fs" = true ∧
      applied.permits "alloc" = false := by decide

theorem pure_forbids_write : pureSpec.forbids "write" = true := by decide

theorem pure_rejects_no_alloc : pureSpec.accepts noAlloc = false := by decide

theorem idempotent_not_thread_safe : (fromWords ["idempotent"]).has "thread_safe" = false := by decide

theorem no_capture_not_implied_by_pure : pureSpec.has "no_capture" = false := by decide

theorem accepts_chain_witness :
    noContract.accepts noAlloc = true ∧ noAlloc.accepts pureSpec = true ∧
      noContract.accepts pureSpec = true := by decide

private def f1 : EffectParamId := ⟨0, 0, 1⟩
private def openScope : EffectScope := [("E0", e0), ("F1", f1)]

theorem accepts_not_transitive_open :
    let a := ContractSpec.fromEffects (some ["E0"]) openScope
    let b := ContractSpec.fromEffects none openScope
    let c := ContractSpec.fromEffects (some ["F1"]) openScope
    a.accepts b = true ∧ b.accepts c = true ∧ a.accepts c = false := by
  decide

end Formal.Proofs.Contracts
