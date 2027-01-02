import Formal.Spec.Utf8

namespace Formal.Proofs.Utf8

open Formal.Utf8

/-! ## Basic arithmetic -/

private theorem scalar_bound (c : Nat) (valid : Scalar c) : c < 0x110000 := by
  rcases valid with h | ⟨_, h⟩
  · exact Nat.lt_of_lt_of_le h (by decide : 0xD800 ≤ 0x110000)
  · exact h

private theorem div_lt_of_lt_mul {m k n : Nat} (pos : 0 < n) (h : m < k * n) :
    m / n < k :=
  (Nat.div_lt_iff_lt_mul pos).mpr h

private theorem div64_lt (c k : Nat) (h : c < k * 64) : c / 64 < k :=
  div_lt_of_lt_mul (by decide : 0 < 64) h

private theorem div4096_lt (c k : Nat) (h : c < k * 4096) : c / 4096 < k :=
  div_lt_of_lt_mul (by decide : 0 < 4096) h

private theorem width_of_2 (b : Nat) (low : 128 ≤ b) (high : b < 224) : width b = 2 := by
  have h1 : ¬ b < 128 := Nat.not_lt.mpr low
  simp [width, h1, high]

private theorem width_of_3 (b : Nat) (low : 224 ≤ b) (high : b < 240) : width b = 3 := by
  have h1 : ¬ b < 128 := Nat.not_lt.mpr (Nat.le_trans (by decide : 128 ≤ 224) low)
  have h2 : ¬ b < 224 := Nat.not_lt.mpr low
  simp [width, h1, h2, high]

private theorem width_of_4 (b : Nat) (low : 240 ≤ b) : width b = 4 := by
  have h1 : ¬ b < 128 := Nat.not_lt.mpr (Nat.le_trans (by decide : 128 ≤ 240) low)
  have h2 : ¬ b < 224 := Nat.not_lt.mpr (Nat.le_trans (by decide : 224 ≤ 240) low)
  have h3 : ¬ b < 240 := Nat.not_lt.mpr low
  simp [width, h1, h2, h3]

private theorem continuation_false_of_lt_128 (b : Nat) (h : b < 128) :
    continuation b = false := by
  have h1 : ¬ 128 ≤ b := Nat.not_le_of_gt h
  simp [continuation, h1]

private theorem continuation_false_of_ge_192 (b : Nat) (h : 192 ≤ b) :
    continuation b = false := by
  have h1 : ¬ b < 192 := Nat.not_lt.mpr h
  simp [continuation, h1]

private theorem continuation_true_of_bounds (b : Nat) (low : 128 ≤ b) (high : b < 192) :
    continuation b = true := by
  simp [continuation, low, high]

private theorem continuation_byte (x : Nat) :
    128 ≤ 0x80 + x % 64 ∧ 0x80 + x % 64 < 192 := by
  have hm : x % 64 < 64 := Nat.mod_lt x (by decide : 0 < 64)
  constructor
  · exact Nat.le_add_right 128 _
  · exact Nat.add_lt_add_left hm 128

private theorem mod32_add192 (x : Nat) : (192 + x) % 32 = x % 32 := by
  rw [Nat.add_comm 192 x, show 192 = 32 * 6 by decide]
  exact Nat.add_mul_mod_self_left x 32 6

private theorem mod16_add224 (x : Nat) : (224 + x) % 16 = x % 16 := by
  rw [Nat.add_comm 224 x, show 224 = 16 * 14 by decide]
  exact Nat.add_mul_mod_self_left x 16 14

private theorem mod8_add240 (x : Nat) : (240 + x) % 8 = x % 8 := by
  rw [Nat.add_comm 240 x, show 240 = 8 * 30 by decide]
  exact Nat.add_mul_mod_self_left x 8 30

private theorem add128_sub (x y : Nat) : x + (128 + y) - 128 = x + y := by
  rw [Nat.add_comm 128 y, ← Nat.add_assoc, Nat.add_sub_cancel]

private theorem base64_step (x : Nat) : x / 64 * 64 + x % 64 = x := by
  rw [Nat.mul_comm (x / 64) 64]
  exact Nat.div_add_mod x 64

private theorem div64_div64 (c : Nat) : c / 64 / 64 = c / 4096 := by
  have h := Nat.div_div_eq_div_mul c 64 64
  simpa using h

private theorem div4096_div64 (c : Nat) : c / 4096 / 64 = c / 262144 := by
  have h := Nat.div_div_eq_div_mul c 4096 64
  simpa using h

private theorem mid4096 (c : Nat) : c / 4096 * 64 + c / 64 % 64 = c / 64 := by
  have h := Nat.div_add_mod (c / 64) 64
  rw [div64_div64 c, Nat.mul_comm 64 (c / 4096)] at h
  exact h

private theorem mid262144 (c : Nat) : c / 262144 * 64 + c / 4096 % 64 = c / 4096 := by
  have h := Nat.div_add_mod (c / 4096) 64
  rw [div4096_div64 c, Nat.mul_comm 64 (c / 262144)] at h
  exact h

private theorem take_append_eq {α : Type} (i : Nat) (l₁ l₂ : List α) :
    (l₁ ++ l₂).take i = l₁.take i ++ l₂.take (i - l₁.length) := by
  induction i generalizing l₁ with
  | zero => cases l₁ <;> simp
  | succ i ih =>
    cases l₁ with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      exact congrArg (List.cons x) (ih xs)

private theorem drop_append_eq {α : Type} (i : Nat) (l₁ l₂ : List α) :
    (l₁ ++ l₂).drop i = l₁.drop i ++ l₂.drop (i - l₁.length) := by
  induction i generalizing l₁ with
  | zero => cases l₁ <;> simp
  | succ i ih =>
    cases l₁ with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, List.drop_succ_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      exact ih xs

/-! ## Encoding -/

theorem encode_nonempty (c : Nat) : encode c ≠ [] := by
  unfold encode
  split
  · simp
  split
  · simp
  split
  · simp
  · simp

theorem encode_width (c b : Nat) (rest : List Nat) (valid : Scalar c)
    (bytes : encode c = b :: rest) : width b = (encode c).length := by
  have _ : Scalar c := valid
  by_cases h1 : c < 0x80
  · have e : encode c = [c] := by simp [encode, h1]
    rw [e] at bytes
    cases bytes
    rw [e]
    simp [width, h1]
  by_cases h2 : c < 0x800
  · have e : encode c = [0xC0 + c / 64, 0x80 + c % 64] := by simp [encode, h1, h2]
    rw [e] at bytes
    cases bytes
    rw [e]
    have hd : c / 64 < 32 := div64_lt c 32 h2
    have high : 0xC0 + c / 64 < 224 := Nat.add_lt_add_left hd 192
    have low : 128 ≤ 0xC0 + c / 64 :=
      Nat.le_trans (by decide : 128 ≤ 192) (Nat.le_add_right 192 _)
    rw [width_of_2 _ low high]
    simp
  by_cases h3 : c < 0x10000
  · have e : encode c = [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e] at bytes
    cases bytes
    rw [e]
    have hd : c / 4096 < 16 := div4096_lt c 16 h3
    have high : 0xE0 + c / 4096 < 240 := Nat.add_lt_add_left hd 224
    have low : 224 ≤ 0xE0 + c / 4096 := Nat.le_add_right 224 _
    rw [width_of_3 _ low high]
    simp
  · have e : encode c = [0xF0 + c / 262144, 0x80 + c / 4096 % 64,
        0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e] at bytes
    cases bytes
    rw [e]
    rw [width_of_4 _ (Nat.le_add_right 240 (c / 262144))]
    simp

theorem encode_lead (c b : Nat) (rest : List Nat) (valid : Scalar c)
    (bytes : encode c = b :: rest) :
    continuation b = false ∧ ∀ x ∈ rest, continuation x = true := by
  have _ : Scalar c := valid
  by_cases h1 : c < 0x80
  · have e : encode c = [c] := by simp [encode, h1]
    rw [e] at bytes
    cases bytes
    refine ⟨?_, ?_⟩
    · exact continuation_false_of_lt_128 c h1
    · intro x hx
      simp at hx
  by_cases h2 : c < 0x800
  · have e : encode c = [0xC0 + c / 64, 0x80 + c % 64] := by simp [encode, h1, h2]
    rw [e] at bytes
    cases bytes
    refine ⟨?_, ?_⟩
    · exact continuation_false_of_ge_192 (0xC0 + c / 64) (Nat.le_add_right 192 _)
    · intro x hx
      simp at hx
      subst x
      exact continuation_true_of_bounds (0x80 + c % 64)
        (continuation_byte c).1 (continuation_byte c).2
  by_cases h3 : c < 0x10000
  · have e : encode c = [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e] at bytes
    cases bytes
    refine ⟨?_, ?_⟩
    · exact continuation_false_of_ge_192 (0xE0 + c / 4096)
        (Nat.le_trans (by decide : 192 ≤ 224) (Nat.le_add_right 224 _))
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact continuation_true_of_bounds (0x80 + c / 64 % 64)
          (continuation_byte (c / 64)).1 (continuation_byte (c / 64)).2
      · exact continuation_true_of_bounds (0x80 + c % 64)
          (continuation_byte c).1 (continuation_byte c).2
  · have e : encode c = [0xF0 + c / 262144, 0x80 + c / 4096 % 64,
        0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e] at bytes
    cases bytes
    refine ⟨?_, ?_⟩
    · exact continuation_false_of_ge_192 (0xF0 + c / 262144)
        (Nat.le_trans (by decide : 192 ≤ 240) (Nat.le_add_right 240 _))
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl
      · exact continuation_true_of_bounds (0x80 + c / 4096 % 64)
          (continuation_byte (c / 4096)).1 (continuation_byte (c / 4096)).2
      · exact continuation_true_of_bounds (0x80 + c / 64 % 64)
          (continuation_byte (c / 64)).1 (continuation_byte (c / 64)).2
      · exact continuation_true_of_bounds (0x80 + c % 64)
          (continuation_byte c).1 (continuation_byte c).2

theorem scalar_encode (c : Nat) (rest : List Nat) (valid : Scalar c) :
    scalar (encode c ++ rest) (encode c).length = c := by
  have hc : c < 0x110000 := scalar_bound c valid
  by_cases h1 : c < 0x80
  · have e : encode c = [c] := by simp [encode, h1]
    rw [e]
    simp [scalar, leadPayload]
  by_cases h2 : c < 0x800
  · have e : encode c = [0xC0 + c / 64, 0x80 + c % 64] := by simp [encode, h1, h2]
    rw [e]
    simp [scalar, leadPayload]
    rw [add128_sub, mod32_add192,
      Nat.mod_eq_of_lt (div64_lt c 32 h2), base64_step c]
  by_cases h3 : c < 0x10000
  · have hd : c / 4096 < 16 := div4096_lt c 16 h3
    have e : encode c = [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e]
    simp [scalar, leadPayload]
    rw [add128_sub, add128_sub, mod16_add224, Nat.mod_eq_of_lt hd,
      mid4096 c, base64_step c]
  · have hd : c / 262144 < 8 := by
      apply div_lt_of_lt_mul (by decide : 0 < 262144)
      exact Nat.lt_of_lt_of_le hc (by decide : 0x110000 ≤ 8 * 262144)
    have e : encode c = [0xF0 + c / 262144, 0x80 + c / 4096 % 64,
        0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e]
    simp [scalar, leadPayload]
    rw [add128_sub, add128_sub, add128_sub, mod8_add240, Nat.mod_eq_of_lt hd,
      mid262144 c, mid4096 c, base64_step c]

theorem encode_bytes (c : Nat) (valid : Scalar c) : ∀ b ∈ encode c, b < 256 := by
  have hc : c < 0x110000 := scalar_bound c valid
  by_cases h1 : c < 0x80
  · rw [show encode c = [c] by simp [encode, h1]]
    intro b hb
    simp at hb
    subst b
    exact Nat.lt_of_lt_of_le h1 (by decide : 128 ≤ 256)
  by_cases h2 : c < 0x800
  · rw [show encode c = [0xC0 + c / 64, 0x80 + c % 64] by simp [encode, h1, h2]]
    intro b hb
    simp at hb
    rcases hb with rfl | rfl
    · have hd : c / 64 < 32 := div64_lt c 32 h2
      have hlt : 0xC0 + c / 64 < 224 := Nat.add_lt_add_left hd 192
      exact Nat.lt_of_lt_of_le hlt (by decide : 224 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte c).2 (by decide : 192 ≤ 256)
  by_cases h3 : c < 0x10000
  · rw [show encode c = [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] by
        simp [encode, h1, h2, h3]]
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl
    · have hd : c / 4096 < 16 := div4096_lt c 16 h3
      have hlt : 0xE0 + c / 4096 < 240 := Nat.add_lt_add_left hd 224
      exact Nat.lt_of_lt_of_le hlt (by decide : 240 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte (c / 64)).2
        (by decide : 192 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte c).2 (by decide : 192 ≤ 256)
  · rw [show encode c = [0xF0 + c / 262144, 0x80 + c / 4096 % 64,
        0x80 + c / 64 % 64, 0x80 + c % 64] by simp [encode, h1, h2, h3]]
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl | rfl
    · have hd : c / 262144 < 8 := by
        apply div_lt_of_lt_mul (by decide : 0 < 262144)
        exact Nat.lt_of_lt_of_le hc (by decide : 0x110000 ≤ 8 * 262144)
      have hlt : 0xF0 + c / 262144 < 248 := Nat.add_lt_add_left hd 240
      exact Nat.lt_of_lt_of_le hlt (by decide : 248 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte (c / 4096)).2
        (by decide : 192 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte (c / 64)).2
        (by decide : 192 ≤ 256)
    · exact Nat.lt_of_lt_of_le (continuation_byte c).2 (by decide : 192 ≤ 256)

private theorem encode_cons_cancel {c d : Nat} {rc rd : List Nat}
    (vc : Scalar c) (vd : Scalar d)
    (h : encode c ++ rc = encode d ++ rd) : c = d ∧ rc = rd := by
  cases hce : encode c with
  | nil => exact absurd hce (encode_nonempty c)
  | cons b0 restc =>
    cases hde : encode d with
    | nil => exact absurd hde (encode_nonempty d)
    | cons b1 restd =>
      have hp := h
      rw [hce, hde] at hp
      simp only [List.cons_append] at hp
      injection hp with hb hrest
      have len_eq : (encode c).length = (encode d).length := by
        have wc := encode_width c b0 restc vc hce
        have wd := encode_width d b1 restd vd hde
        rw [← wc, ← wd, hb]
      have sc := scalar_encode c rc vc
      have sd := scalar_encode d rd vd
      have cd : c = d := by
        rw [← sc, h, len_eq]
        exact sd
      constructor
      · exact cd
      · subst d
        exact List.append_cancel_left h

private theorem encodeAll_injective_aux : (a : List Nat) → (∀ c ∈ a, Scalar c) →
    ∀ b, (∀ c ∈ b, Scalar c) → encodeAll a = encodeAll b → a = b
  | [], _, [], _, _ => rfl
  | [], _, d :: ds, _, same => by
      have h : [] = encode d ++ encodeAll ds := by
        simpa [encodeAll, List.flatMap_cons] using same
      have hd : encode d = [] := (List.append_eq_nil_iff.mp h.symm).1
      exact absurd hd (encode_nonempty d)
  | c :: cs, _, [], _, same => by
      have h : encode c ++ encodeAll cs = [] := by
        simpa [encodeAll, List.flatMap_cons] using same
      have hc : encode c = [] := (List.append_eq_nil_iff.mp h).1
      exact absurd hc (encode_nonempty c)
  | c :: cs, va, d :: ds, vb, same => by
      have vc : Scalar c := va c (by simp)
      have vd : Scalar d := vb d (by simp)
      have h : encode c ++ encodeAll cs = encode d ++ encodeAll ds := by
        simpa [encodeAll, List.flatMap_cons] using same
      obtain ⟨cd, hrest⟩ := encode_cons_cancel vc vd h
      subst d
      have ih' := encodeAll_injective_aux cs (fun x hx => va x (by simp [hx]))
        ds (fun x hx => vb x (by simp [hx])) hrest
      exact congrArg (List.cons c) ih'

theorem encodeAll_injective (a b : List Nat) (va : ∀ c ∈ a, Scalar c) (vb : ∀ c ∈ b, Scalar c)
    (same : encodeAll a = encodeAll b) : a = b :=
  encodeAll_injective_aux a va b vb same

/-! ## Validity -/

theorem valid_nil : Valid [] := by
  exact ⟨[], by simp, rfl⟩

theorem valid_append (a b : List Nat) (va : Valid a) (vb : Valid b) : Valid (a ++ b) := by
  obtain ⟨as, vas, rfl⟩ := va
  obtain ⟨bs, vbs, rfl⟩ := vb
  refine ⟨as ++ bs, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact vas c h
    · exact vbs c h
  · simp [encodeAll, List.flatMap_append]

theorem valid_head (bytes : List Nat) (valid : Valid bytes) (nonempty : bytes ≠ []) :
    ∃ x, bytes.head? = some x ∧ continuation x = false := by
  obtain ⟨cs, vcs, rfl⟩ := valid
  cases cs with
  | nil => exact absurd rfl nonempty
  | cons c cs =>
    have vc : Scalar c := vcs c (by simp)
    cases h : encode c with
    | nil => exact absurd h (encode_nonempty c)
    | cons b rest =>
      have lead := encode_lead c b rest vc h
      refine ⟨b, ?_, lead.1⟩
      simp [encodeAll, List.flatMap_cons, h]

private theorem append_eq_take_drop {α : Type} (a b x y : List α)
    (h : a ++ b = x ++ y) (le : a.length ≤ x.length) :
    a = x.take a.length ∧ b = x.drop a.length ++ y := by
  induction x generalizing a with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at le
    have ha : a = [] := List.eq_nil_of_length_eq_zero le
    subst ha
    simp only [List.nil_append] at h
    exact ⟨rfl, by simp [h]⟩
  | cons z xs ih =>
    cases a with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons w ws =>
      simp only [List.length_cons] at le
      simp only [List.cons_append] at h
      have hw : w = z := by injection h with h1
      have htail : ws ++ b = xs ++ y := by injection h with _
      have le' : ws.length ≤ xs.length := Nat.le_of_succ_le_succ le
      obtain ⟨ha, hb⟩ := ih ws htail le'
      constructor
      · rw [List.length_cons, List.take_succ_cons, ← hw]
        exact congrArg (List.cons w) ha
      · simpa using hb

private theorem valid_cut_aux : (cs : List Nat) → (∀ c ∈ cs, Scalar c) →
    ∀ a b, a ++ b = encodeAll cs →
      (∀ x, b.head? = some x → continuation x = false) → Valid a ∧ Valid b
  | [], _, a, b, h, _ => by
    have h' : a ++ b = [] := by simpa [encodeAll] using h
    rcases List.append_eq_nil_iff.mp h' with ⟨rfl, rfl⟩
    exact ⟨valid_nil, valid_nil⟩
  | c :: cs, vcs, a, b, h, boundary => by
    have vc : Scalar c := vcs c (by simp)
    have h' : a ++ b = encode c ++ encodeAll cs := by
      simpa [encodeAll, List.flatMap_cons] using h
    by_cases hle : a.length ≤ (encode c).length
    · obtain ⟨ha, hb⟩ := append_eq_take_drop a b (encode c) (encodeAll cs) h' hle
      by_cases hzero : a.length = 0
      · have ha0 : a = [] := List.eq_nil_of_length_eq_zero hzero
        subst a
        exact ⟨valid_nil, ⟨c :: cs, vcs, by simpa using h⟩⟩
      · by_cases heq : a.length = (encode c).length
        · have ha' : a = encode c := by
            rw [ha, heq, List.take_length]
          have hb' : b = encodeAll cs := by
            rw [hb, heq, List.drop_length]
            simp
          have va' : Valid a := by
            refine ⟨[c], ?_, ?_⟩
            · intro x hx
              simp at hx
              rw [hx]
              exact vc
            · rw [ha']
              simp [encodeAll]
          have vb' : Valid b :=
            ⟨cs, fun x hx => vcs x (by simp [hx]), hb'⟩
          exact ⟨va', vb'⟩
        · have hlt : a.length < (encode c).length := Nat.lt_of_le_of_ne hle heq
          have hne : (encode c).drop a.length ≠ [] := by
            intro hnil
            have hle' : (encode c).length ≤ a.length := List.drop_eq_nil_iff.mp hnil
            exact Nat.lt_irrefl (encode c).length (Nat.lt_of_le_of_lt hle' hlt)
          cases hdrop : (encode c).drop a.length with
          | nil => exact absurd hdrop hne
          | cons y ys =>
            have hby : b.head? = some y := by
              rw [hb, hdrop]
              rfl
            have hcont : continuation y = true := by
              cases hce : encode c with
              | nil => exact absurd hce (encode_nonempty c)
              | cons b0 rest =>
                have hrest := (encode_lead c b0 rest vc hce).2
                have hpos : 0 < a.length := Nat.pos_of_ne_zero hzero
                cases hk : a.length with
                | zero => exact absurd hk hzero
                | succ m =>
                  rw [hce, hk] at hdrop
                  simp only [List.drop_succ_cons] at hdrop
                  have hy : y ∈ rest.drop m := by
                    rw [hdrop]
                    simp
                  exact hrest y (List.mem_of_mem_drop hy)
            have := boundary y hby
            rw [hcont] at this
            exact Bool.noConfusion this
    · have hgt : (encode c).length < a.length := Nat.lt_of_not_le hle
      have hle' : (encode c).length ≤ a.length := Nat.le_of_lt hgt
      let k := a.length - (encode c).length
      have ha' : a = encode c ++ (encodeAll cs).take k := by
        have htake : a = (encode c ++ encodeAll cs).take a.length := by
          rw [← h', take_append_eq]
          simp
        rw [htake, take_append_eq, List.take_of_length_le hle']
      have hb' : b = (encodeAll cs).drop k := by
        calc b = (a ++ b).drop a.length := by
              rw [drop_append_eq]
              simp
          _ = (encode c ++ encodeAll cs).drop a.length := by rw [h']
          _ = (encode c).drop a.length ++
                (encodeAll cs).drop (a.length - (encode c).length) :=
                  drop_append_eq a.length (encode c) (encodeAll cs)
          _ = (encodeAll cs).drop k := by
              rw [List.drop_of_length_le hle']
              simp [k]
      have boundary' : ∀ x, ((encodeAll cs).drop k).head? = some x →
          continuation x = false := by
        intro x hx
        apply boundary x
        rwa [hb']
      obtain ⟨vtake, vdrop⟩ := valid_cut_aux cs
        (fun x hx => vcs x (by simp [hx]))
        ((encodeAll cs).take k) ((encodeAll cs).drop k)
        (List.take_append_drop k (encodeAll cs)) boundary'
      have venc : Valid (encode c) := by
        refine ⟨[c], ?_, ?_⟩
        · intro x hx
          simp at hx
          rw [hx]
          exact vc
        · simp [encodeAll]
      refine ⟨?_, ?_⟩
      · rw [ha']
        exact valid_append (encode c) ((encodeAll cs).take k) venc vtake
      · rw [hb']
        exact vdrop

/-- A cut before a byte that is not a continuation is between characters. -/
theorem valid_cut (a b : List Nat) (valid : Valid (a ++ b))
    (boundary : ∀ x, b.head? = some x → continuation x = false) : Valid a ∧ Valid b := by
  obtain ⟨cs, vcs, h⟩ := valid
  exact valid_cut_aux cs vcs a b h boundary

private theorem valid_prefix_split : (ds : List Nat) → (∀ c ∈ ds, Scalar c) →
    ∀ (cs : List Nat), (∀ c ∈ cs, Scalar c) →
      ∀ s, encodeAll ds ++ s = encodeAll cs →
        ∃ es, s = encodeAll es ∧ cs = ds ++ es
  | [], _, cs, _, s, h => ⟨cs, by simpa [encodeAll] using h, by simp⟩
  | d :: ds, vd, cs, vc, s, h => by
    cases cs with
    | nil =>
      have h' : encode d ++ (encodeAll ds ++ s) = [] := by
        simpa [encodeAll, List.flatMap_cons, List.append_assoc] using h
      have hd : encode d = [] := (List.append_eq_nil_iff.mp h').1
      exact absurd hd (encode_nonempty d)
    | cons c cs =>
      have vd0 : Scalar d := vd d (by simp)
      have vc0 : Scalar c := vc c (by simp)
      have h' : encode d ++ (encodeAll ds ++ s) = encode c ++ encodeAll cs := by
        simpa [encodeAll, List.flatMap_cons, List.append_assoc] using h
      obtain ⟨dc, hrest⟩ := encode_cons_cancel vd0 vc0 h'
      subst c
      obtain ⟨es, hs, hcs⟩ := valid_prefix_split ds
        (fun x hx => vd x (by simp [hx]))
        cs (fun x hx => vc x (by simp [hx])) s hrest
      refine ⟨es, hs, ?_⟩
      simp [hcs]

theorem valid_suffix (p s : List Nat) (vp : Valid p) (vps : Valid (p ++ s)) :
    Valid s := by
  obtain ⟨ds, vd, rfl⟩ := vp
  obtain ⟨cs, vc, h⟩ := vps
  obtain ⟨es, hs, hcs⟩ := valid_prefix_split ds vd cs vc s h
  refine ⟨es, ?_, hs⟩
  intro x hx
  apply vc x
  rw [hcs]
  exact List.mem_append.mpr (Or.inr hx)

/-- A valid text found in a valid text begins and ends between characters. -/
theorem valid_around (a needle b : List Nat) (valid : Valid (a ++ needle ++ b))
    (found : Valid needle) (some_ : needle ≠ []) : Valid a ∧ Valid b := by
  have hboundary : ∀ x, (needle ++ b).head? = some x → continuation x = false := by
    obtain ⟨y, hy, hcont⟩ := valid_head needle found some_
    intro x hx
    rw [List.head?_append, hy] at hx
    simp at hx
    rw [← hx]
    exact hcont
  have hcut := valid_cut a (needle ++ b)
    (by simpa only [List.append_assoc] using valid) hboundary
  exact ⟨hcut.1, valid_suffix needle b found hcut.2⟩

end Formal.Proofs.Utf8
