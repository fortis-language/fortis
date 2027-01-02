import Formal.Spec.Line
import Formal.Proofs.Utf8

namespace Formal.Proofs.Line

open Formal.Utf8 Formal.Line Formal.Proofs.Utf8

/-! ## Arithmetic helpers -/

private theorem scalar_bound (c : Nat) (valid : Scalar c) : c < 0x110000 := by
  rcases valid with h | ⟨_, h⟩
  · exact Nat.lt_of_lt_of_le h (by decide : 0xD800 ≤ 0x110000)
  · exact h

private theorem base64_step (x : Nat) : x / 64 * 64 + x % 64 = x := by
  rw [Nat.mul_comm (x / 64) 64]
  exact Nat.div_add_mod x 64

private theorem mod64_add128 (x : Nat) : (128 + x) % 64 = x % 64 := by
  rw [Nat.add_comm 128 x, show 128 = 64 * 2 by decide]
  exact Nat.add_mul_mod_self_left x 64 2

private theorem mod64_mod (x : Nat) : x % 64 % 64 = x % 64 :=
  Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 64))

private theorem div64_lt (c k : Nat) (h : c < k * 64) : c / 64 < k :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr h

private theorem div4096_lt (c k : Nat) (h : c < k * 4096) : c / 4096 < k :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr h

private theorem div262144_lt (c k : Nat) (h : c < k * 262144) : c / 262144 < k :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 262144)).mpr h

private theorem mod32_add192 (x : Nat) : (192 + x) % 32 = x % 32 := by
  rw [Nat.add_comm 192 x, show 192 = 32 * 6 by decide]
  exact Nat.add_mul_mod_self_left x 32 6

private theorem mod16_add224 (x : Nat) : (224 + x) % 16 = x % 16 := by
  rw [Nat.add_comm 224 x, show 224 = 16 * 14 by decide]
  exact Nat.add_mul_mod_self_left x 16 14

private theorem combine64 (a b : Nat) : a * 4096 + b * 64 = (a * 64 + b) * 64 := by
  rw [Nat.add_mul, Nat.mul_assoc]

private theorem div64_div64 (c : Nat) : c / 64 / 64 = c / 4096 := by
  have h := Nat.div_div_eq_div_mul c 64 64
  simpa using h

private theorem mid4096 (c : Nat) : c / 4096 * 64 + c / 64 % 64 = c / 64 := by
  have h := Nat.div_add_mod (c / 64) 64
  rw [div64_div64 c, Nat.mul_comm 64 (c / 4096)] at h
  exact h

private theorem nbeq_false {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  have ht : (Nat.beq x y = true) = (x = y) := Nat.beq_eq
  cases hb : Nat.beq x y with
  | false => rfl
  | true =>
    have : x = y := by
      rw [← ht]
      exact hb
    exact absurd this h

private theorem refused_false_of_big (c : Nat) (h : 0x10000 ≤ c) : refused c = false := by
  unfold refused
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have h1 : ¬ c ≤ 0x1f := by
    intro hc
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 0x1f < 0x10000) h) hc
  have h2 : (c == 0x5c) = false := by
    apply nbeq_false
    intro heq
    have hlt : 0x5c < c := Nat.lt_of_lt_of_le (by decide : 0x5c < 0x10000) h
    rw [heq] at hlt
    exact Nat.lt_irrefl 0x5c hlt
  have hnot159 : ¬ c ≤ 159 :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 159 < 0x10000) h)
  have hnot8238 : ¬ c ≤ 8238 :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 8238 < 0x10000) h)
  have hnot8297 : ¬ c ≤ 8297 :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 8297 < 0x10000) h)
  refine ⟨⟨⟨⟨h1, h2⟩, Or.inr hnot159⟩, Or.inr hnot8238⟩, Or.inr hnot8297⟩

theorem special_encode (c : Nat) (rest : List Nat) (valid : Scalar c) :
    special (encode c ++ rest) =
      (if refused c then some c else none, (encode c).length) := by
  have hc : c < 0x110000 := scalar_bound c valid
  by_cases h1 : c < 0x80
  · have e : encode c = [c] := by simp [encode, h1]
    rw [e]
    dsimp only [special]
    simp only [List.cons_append, List.nil_append, byteAt]
    have hle : c ≤ 0x7f := Nat.le_of_lt_succ h1
    rw [ite_eq_left hle]
    rfl
  by_cases h2 : c < 0x800
  · have e : encode c = [0xC0 + c / 64, 0x80 + c % 64] := by simp [encode, h1, h2]
    rw [e]
    dsimp only [special]
    simp only [List.cons_append, List.nil_append, byteAt]
    have hd : c / 64 < 32 := div64_lt c 32 (by simpa using h2)
    have hlow : 0xc0 ≤ 0xC0 + c / 64 := Nat.le_add_right 192 _
    have hhigh : 0xC0 + c / 64 ≤ 0xdf := by
      have : 0xC0 + c / 64 < 224 := Nat.add_lt_add_left hd 192
      exact Nat.le_of_lt_succ this
    have hnot : ¬ 0xC0 + c / 64 ≤ 0x7f := by
      intro hle
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 0x7f < 192) hlow) hle
    have hm : (0xC0 + c / 64) % 32 = c / 64 := by
      rw [mod32_add192, Nat.mod_eq_of_lt hd]
    rw [ite_eq_right hnot, ite_eq_left ⟨hlow, hhigh⟩]
    rw [hm, mod64_add128, mod64_mod c, base64_step c]
    rfl
  by_cases h3 : c < 0x10000
  · have e : encode c = [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e]
    dsimp only [special]
    simp only [List.cons_append, List.nil_append, byteAt]
    have hd : c / 4096 < 16 := div4096_lt c 16 (by simpa using h3)
    have hlow : 0xe0 ≤ 0xE0 + c / 4096 := Nat.le_add_right 224 _
    have hhigh : 0xE0 + c / 4096 ≤ 0xef := by
      have : 0xE0 + c / 4096 < 240 := Nat.add_lt_add_left hd 224
      exact Nat.le_of_lt_succ this
    have hnot1 : ¬ 0xE0 + c / 4096 ≤ 0x7f := by
      intro hle
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 0x7f < 224) hlow) hle
    have hnot2 : ¬ (0xc0 ≤ 0xE0 + c / 4096 ∧ 0xE0 + c / 4096 ≤ 0xdf) := by
      intro ⟨_, hle⟩
      exact Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (by decide : 0xdf < 0xe0) hlow) hle
    have hm : (0xE0 + c / 4096) % 16 = c / 4096 := by
      rw [mod16_add224, Nat.mod_eq_of_lt hd]
    have hcode : c / 4096 * 4096 + c / 64 % 64 * 64 + c % 64 = c := by
      change (c / 4096 * 4096 + c / 64 % 64 * 64) + c % 64 = c
      rw [combine64, mid4096, base64_step]
    rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left ⟨hlow, hhigh⟩]
    rw [hm, mod64_add128, mod64_add128, mod64_mod (c / 64), mod64_mod c, hcode]
    rfl
  · have hge : 0x10000 ≤ c := Nat.le_of_not_lt h3
    have e : encode c = [0xF0 + c / 262144, 0x80 + c / 4096 % 64,
        0x80 + c / 64 % 64, 0x80 + c % 64] := by
      simp [encode, h1, h2, h3]
    rw [e]
    dsimp only [special]
    simp only [List.cons_append, List.nil_append, byteAt]
    have hd : c / 262144 < 16 :=
      div262144_lt c 16 (Nat.lt_of_lt_of_le hc (by decide : 0x110000 ≤ 16 * 262144))
    have hlow : 0xf0 ≤ 0xF0 + c / 262144 := Nat.le_add_right 240 _
    have hhigh : 0xF0 + c / 262144 ≤ 0xff := by
      have : 0xF0 + c / 262144 < 256 := Nat.add_lt_add_left hd 240
      exact Nat.le_of_lt_succ this
    have hnot1 : ¬ 0xF0 + c / 262144 ≤ 0x7f := by
      intro hle
      exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 0x7f < 240) hlow) hle
    have hnot2 : ¬ (0xc0 ≤ 0xF0 + c / 262144 ∧ 0xF0 + c / 262144 ≤ 0xdf) := by
      intro ⟨_, hle⟩
      exact Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (by decide : 0xdf < 240) hlow) hle
    have hnot3 : ¬ (0xe0 ≤ 0xF0 + c / 262144 ∧ 0xF0 + c / 262144 ≤ 0xef) := by
      intro ⟨_, hle⟩
      exact Nat.not_le_of_gt
        (Nat.lt_of_lt_of_le (by decide : 0xef < 240) hlow) hle
    rw [refused_false_of_big c hge]
    rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3,
      ite_eq_left ⟨hlow, hhigh⟩]
    rfl

/-! ## Put and escape -/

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

private theorem take_left {α : Type} (a b : List α) : (a ++ b).take a.length = a := by
  rw [take_append_eq, List.take_length, Nat.sub_self]
  simp

private theorem drop_left {α : Type} (a b : List α) : (a ++ b).drop a.length = b := by
  rw [drop_append_eq, List.drop_length, Nat.sub_self]
  simp

private theorem encodeAll_append (a b : List Nat) :
    encodeAll (a ++ b) = encodeAll a ++ encodeAll b := by
  simp only [encodeAll, List.flatMap_append]

private theorem hexDigit_bounds (n : Nat) (h : n < 16) :
    0x30 ≤ hexDigit n ∧ hexDigit n < 0x7f := by
  unfold hexDigit
  by_cases hn : n < 10
  · rw [ite_eq_left hn]
    constructor
    · exact Nat.le_trans (by decide : 0x30 ≤ 48) (Nat.le_add_right 48 n)
    · have hn79 : n < 79 := Nat.lt_trans hn (by decide : 10 < 79)
      have := Nat.add_lt_add_left hn79 48
      exact this
  · rw [ite_eq_right hn]
    constructor
    · exact Nat.le_trans (by decide : 0x30 ≤ 87) (Nat.le_add_right 87 n)
    · have hn40 : n < 40 := Nat.lt_trans h (by decide : 16 < 40)
      have := Nat.add_lt_add_left hn40 87
      exact this

private theorem escape_bounds (code : Nat) :
    ∀ b ∈ escape code, 0x30 ≤ b ∧ b < 0x7f := by
  unfold escape
  by_cases h1 : code = 0x5c
  · rw [ite_eq_left h1]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  by_cases h2 : code = 0x0a
  · rw [ite_eq_right h1, ite_eq_left h2]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  by_cases h3 : code = 0x0d
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  by_cases h4 : code = 0x09
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  by_cases h5 : code = 0
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_left h5]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
      ite_eq_right h5]
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · rw [List.mem_append] at hb
      rcases hb with hb | hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> decide
      · rcases List.mem_map.mp hb with ⟨d, _, rfl⟩
        exact hexDigit_bounds _
          (Nat.mod_lt (code / 16 ^ d) (by decide : 0 < 16))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rw [hb]
      decide

private theorem refused_false_of_range (b : Nat) (low : 0x30 ≤ b) (high : b < 0x7f)
    (ne : b ≠ 0x5c) : refused b = false := by
  unfold refused
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have h1 : ¬ b ≤ 0x1f :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 0x1f < 0x30) low)
  have h2 : (b == 0x5c) = false := nbeq_false ne
  have h3 : ¬ 0x7f ≤ b := Nat.not_le_of_gt high
  have h4 : ¬ 0x2028 ≤ b :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le high (by decide : 0x7f ≤ 0x2028))
  have h5 : ¬ 0x2066 ≤ b :=
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le high (by decide : 0x7f ≤ 0x2066))
  refine ⟨⟨⟨⟨h1, h2⟩, Or.inl h3⟩, Or.inl h4⟩, Or.inl h5⟩

private theorem encodeAll_eq_self_of_bounds (xs : List Nat)
    (all : ∀ b ∈ xs, b < 0x80) : encodeAll xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x < 0x80 := all x (by simp)
    have hrest : ∀ b ∈ rest, b < 0x80 := fun b hb => all b (by simp [hb])
    have hxenc : encode x = [x] := by simp [encode, hx]
    have hcons : encodeAll (x :: rest) = encode x ++ encodeAll rest := by
      simp only [encodeAll, List.flatMap_cons]
    rw [hcons, hxenc, ih hrest]
    simp only [List.cons_append, List.nil_append]

private theorem encodeAll_escape (code : Nat) :
    encodeAll (escape code) = escape code := by
  apply encodeAll_eq_self_of_bounds
  intro b hb
  have := (escape_bounds code b hb).2
  exact Nat.lt_trans this (by decide : 0x7f < 0x80)

private theorem putFrom_succ_cons (f : Nat) (x : Nat) (xs : List Nat) :
    putFrom (f + 1) (x :: xs) =
      let (code, width) := special (x :: xs)
      (match code with
        | some code => escape code
        | none => (x :: xs).take width) ++ putFrom f ((x :: xs).drop width) := rfl

private theorem putFrom_encodeAll : (cs : List Nat) → (∀ c ∈ cs, Scalar c) →
    ∀ fuel, (encodeAll cs).length ≤ fuel →
      putFrom fuel (encodeAll cs) = encodeAll (escapeText cs)
  | [], _, fuel, _ => by cases fuel <;> rfl
  | c :: cs, vcs, fuel, hfuel => by
      cases fuel with
      | zero =>
        have hsplit : encodeAll (c :: cs) = encode c ++ encodeAll cs := by
          simp only [encodeAll, List.flatMap_cons]
        have hposc : 0 < (encode c).length := by
          cases h : encode c with
          | nil => exact absurd h (encode_nonempty c)
          | cons b bs => simp only [List.length_cons]; exact Nat.succ_pos _
        have hpos : 0 < (encodeAll (c :: cs)).length := by
          rw [hsplit, List.length_append]
          exact Nat.lt_of_lt_of_le hposc (Nat.le_add_right _ _)
        have hzero : (encodeAll (c :: cs)).length = 0 := Nat.le_zero.mp hfuel
        rw [hzero] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
      | succ f =>
        have vc : Scalar c := vcs c (by simp)
        have hsplit : encodeAll (c :: cs) = encode c ++ encodeAll cs := by
          simp only [encodeAll, List.flatMap_cons]
        have hlen : (encode c).length + (encodeAll cs).length ≤ f + 1 := by
          rw [hsplit, List.length_append] at hfuel
          exact hfuel
        have hposc : 0 < (encode c).length := by
          cases h : encode c with
          | nil => exact absurd h (encode_nonempty c)
          | cons b bs => simp only [List.length_cons]; exact Nat.succ_pos _
        have h1le : 1 ≤ (encode c).length := Nat.succ_le_of_lt hposc
        have hadd : 1 + (encodeAll cs).length ≤
            (encode c).length + (encodeAll cs).length :=
          Nat.add_le_add_right h1le _
        have hsum : (encodeAll cs).length + 1 ≤ f + 1 := by
          rw [Nat.add_comm (encodeAll cs).length 1]
          exact Nat.le_trans hadd hlen
        have hrestfuel : (encodeAll cs).length ≤ f := Nat.le_of_succ_le_succ hsum
        have hspec := special_encode c (encodeAll cs) vc
        cases hc : encode c with
        | nil => exact absurd hc (encode_nonempty c)
        | cons b0 bs =>
          have htext : encodeAll (c :: cs) = b0 :: (bs ++ encodeAll cs) := by
            rw [hsplit, hc]
            rfl
          rw [htext, putFrom_succ_cons]
          rw [hc] at hspec
          simp only [List.cons_append] at hspec
          rw [hspec]
          have htake : (b0 :: (bs ++ encodeAll cs)).take (b0 :: bs).length =
              encode c := by
            change ((b0 :: bs) ++ encodeAll cs).take (b0 :: bs).length = encode c
            rw [take_left (b0 :: bs) (encodeAll cs)]
            exact hc.symm
          have hdrop : (b0 :: (bs ++ encodeAll cs)).drop (b0 :: bs).length =
              encodeAll cs := by
            change ((b0 :: bs) ++ encodeAll cs).drop (b0 :: bs).length =
              encodeAll cs
            exact drop_left (b0 :: bs) (encodeAll cs)
          have hih := putFrom_encodeAll cs (fun x hx => vcs x (by simp [hx])) f hrestfuel
          cases hr : refused c with
          | true =>
            have hesc : escapeText (c :: cs) = escape c ++ escapeText cs := by
              simp only [escapeText, List.flatMap_cons, hr, ite_true]
            rw [hesc, encodeAll_append, encodeAll_escape c]
            simp only [ite_true]
            rw [hdrop, hih]
          | false =>
            have hfalse : ¬ (false = true) := by decide
            have hesc : escapeText (c :: cs) = c :: escapeText cs := by
              simp only [escapeText, List.flatMap_cons, hr]
              rw [ite_eq_right hfalse]
              simp only [List.cons_append, List.nil_append]
            rw [hesc]
            have hcenc : encodeAll (c :: escapeText cs) =
                encode c ++ encodeAll (escapeText cs) := by
              simp only [encodeAll, List.flatMap_cons]
            rw [hcenc]
            dsimp only
            rw [ite_eq_right hfalse]
            dsimp only
            rw [htake, hdrop, hih]

/-- The loop over bytes does what the rule over characters says. -/
theorem put_chars (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    put (encodeAll cs) = encodeAll (escapeText cs) := by
  apply putFrom_encodeAll cs valid (encodeAll cs).length
  exact Nat.le_refl _

private theorem escape_plain (code : Nat) :
    ∀ b ∈ escape code, b = 0x5c ∨ refused b = false := by
  intro b hb
  have hbnd := escape_bounds code b hb
  by_cases he : b = 0x5c
  · exact Or.inl he
  · exact Or.inr (refused_false_of_range b hbnd.1 hbnd.2 he)

/-- An escaped text has no line end and no other control character. -/
theorem escaped_is_plain (cs : List Nat) :
    ∀ c ∈ escapeText cs, c = 0x5c ∨ refused c = false := by
  intro c hc
  unfold escapeText at hc
  rcases List.mem_flatMap.mp hc with ⟨d, _, hmem⟩
  cases hr : refused d with
  | true =>
    simp only [hr, ite_true] at hmem
    exact escape_plain d c hmem
  | false =>
    have hfalse : ¬ (false = true) := by decide
    rw [hr] at hmem
    rw [ite_eq_right hfalse] at hmem
    simp only [List.mem_singleton] at hmem
    rw [hmem]
    exact Or.inr hr

theorem escaped_is_one_line (cs : List Nat) : 10 ∉ escapeText cs ∧ 13 ∉ escapeText cs := by
  constructor
  · intro hmem
    rcases escaped_is_plain cs 10 hmem with h | h
    · exact absurd h (by decide)
    · have h10 : refused 10 = true := by decide
      rw [h10] at h
      exact Bool.noConfusion h
  · intro hmem
    rcases escaped_is_plain cs 13 hmem with h | h
    · exact absurd h (by decide)
    · have h13 : refused 13 = true := by decide
      rw [h13] at h
      exact Bool.noConfusion h

/-! ## Decoding escaped text -/

private theorem mod16_step (code n : Nat) :
    (code / 16 ^ n % 16) * 16 ^ n + code % 16 ^ n = code % 16 ^ (n + 1) := by
  let P := 16 ^ n
  let q := code / P
  let r := code % P
  let v := q % 16
  let q2 := q / 16
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 16)
  have hcode : P * q + r = code := Nat.div_add_mod code P
  have hq : 16 * q2 + v = q := Nat.div_add_mod q 16
  have hrg : r < P := Nat.mod_lt code hPpos
  have hvg : v < 16 := Nat.mod_lt q (by decide : 0 < 16)
  have hlt : v * P + r < P * 16 := by
    have h1 : v * P + r < v * P + P := Nat.add_lt_add_left hrg (v * P)
    have h2 : v * P + P ≤ P * 16 := by
      have hv1 : v + 1 ≤ 16 := Nat.succ_le_of_lt hvg
      have hm := Nat.mul_le_mul_left P hv1
      have heq : v * P + P = P * (v + 1) := by
        rw [Nat.mul_add, Nat.mul_comm v P, Nat.mul_one]
      rw [heq]
      exact hm
    exact Nat.lt_of_lt_of_le h1 h2
  have hcode2 : code = (P * 16) * q2 + (v * P + r) := by
    rw [← hcode, ← hq]
    rw [Nat.mul_add P (16 * q2) v, Nat.add_assoc,
      Nat.mul_assoc P 16 q2, Nat.mul_comm P v]
  have hmod : code % (P * 16) = v * P + r := by
    rw [hcode2]
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hlt
  have hpow : P * 16 = 16 ^ (n + 1) := by
    show 16 ^ n * 16 = 16 ^ (n + 1)
    exact (Nat.pow_succ 16 n).symm
  show (code / 16 ^ n % 16) * 16 ^ n + code % 16 ^ n = code % 16 ^ (n + 1)
  change v * P + r = code % 16 ^ (n + 1)
  rw [← hpow]
  exact hmod.symm

private theorem hexCount_enough (code : Nat) (pos : code ≠ 0) :
    code < 16 ^ hexCount code := by
  have hlog := (Nat.log2_eq_iff pos).mp rfl
  let k := code.log2
  let q := (k + 4) / 4
  have hle : k + 1 ≤ 4 * q := by
    have hmod := Nat.div_add_mod (k + 4) 4
    have hr : (k + 4) % 4 < 4 := Nat.mod_lt (k + 4) (by decide : 0 < 4)
    have hr3 : (k + 4) % 4 ≤ 3 := Nat.le_of_lt_succ hr
    have h1 : (k + 1) + (k + 4) % 4 ≤ k + 4 := by
      have hle' : 1 + (k + 4) % 4 ≤ 4 :=
        Nat.add_le_add_left hr3 1
      have := Nat.add_le_add_left hle' k
      rw [← Nat.add_assoc] at this
      exact this
    have h2 : (k + 1) + (k + 4) % 4 ≤ 4 * q + (k + 4) % 4 := by
      rw [hmod]
      exact h1
    exact Nat.le_of_add_le_add_right h2
  have hpow1 : code < 2 ^ (4 * q) := by
    have hlt : code < 2 ^ (k + 1) := hlog.2
    have hpowle : 2 ^ (k + 1) ≤ 2 ^ (4 * q) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    exact Nat.lt_of_lt_of_le hlt hpowle
  have h16 : 2 ^ (4 * q) = 16 ^ q := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  show code < 16 ^ hexCount code
  change code < 16 ^ q
  rw [← h16]
  exact hpow1

private def digitsOf (code n : Nat) : List Nat :=
  (List.range n).reverse.map (fun d => hexDigit (code / 16 ^ d % 16))

private def hexValue (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else none

private def readHex (acc : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b = 125 then some (acc, rest)
    else
      match hexValue b with
      | some d => readHex (acc * 16 + d) rest
      | none => none

private theorem readHex_cons (acc : Nat) (b : Nat) (rest : List Nat) :
    readHex acc (b :: rest) =
      if b = 125 then some (acc, rest)
      else
        match hexValue b with
        | some d => readHex (acc * 16 + d) rest
        | none => none := rfl

private def decodeEscapedRest : List Nat → Option (Nat × List Nat)
  | [] => none
  | y :: more =>
      if y = 92 then some (92, more)
      else if y = 110 then some (10, more)
      else if y = 114 then some (13, more)
      else if y = 116 then some (9, more)
      else if y = 48 then some (0, more)
      else if y = 117 then
        match more with
        | [] => none
        | z :: more' => if z = 123 then readHex 0 more' else none
      else none

private def decodeEscaped : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: rest => if x ≠ 92 then some (x, rest) else decodeEscapedRest rest

private theorem decodeEscaped_cons (x : Nat) (rest : List Nat) :
    decodeEscaped (x :: rest) =
      if x ≠ 92 then some (x, rest) else decodeEscapedRest rest := rfl

private theorem hexDigit_lt_103 (n : Nat) (h : n < 16) : hexDigit n < 103 := by
  unfold hexDigit
  by_cases hn : n < 10
  · rw [ite_eq_left hn]
    have hle := Nat.add_le_add_left (Nat.le_of_lt_succ hn) 48
    exact Nat.lt_of_le_of_lt hle (by decide : 57 < 103)
  · rw [ite_eq_right hn]
    have hle := Nat.add_le_add_left (Nat.le_of_lt_succ h) 87
    exact Nat.lt_of_le_of_lt hle (by decide : 102 < 103)

private theorem hexValue_hexDigit (n : Nat) (h : n < 16) :
    hexValue (hexDigit n) = some n := by
  unfold hexDigit
  by_cases hn : n < 10
  · rw [ite_eq_left hn]
    unfold hexValue
    have hcond : 48 ≤ 48 + n ∧ 48 + n ≤ 57 := by
      constructor
      · exact Nat.le_add_right 48 n
      · exact Nat.add_le_add_left (Nat.le_of_lt_succ hn) 48
    rw [ite_eq_left hcond]
    rw [Nat.add_sub_cancel_left]
  · rw [ite_eq_right hn]
    unfold hexValue
    have hnot1 : ¬ (48 ≤ 87 + n ∧ 87 + n ≤ 57) := by
      intro hc
      have hge : 97 ≤ 87 + n :=
        Nat.add_le_add_left (Nat.le_of_not_lt hn) 87
      exact absurd (Nat.le_trans hge hc.2) (by decide : ¬ 97 ≤ 57)
    have hcond2 : 97 ≤ 87 + n ∧ 87 + n ≤ 102 := by
      constructor
      · exact Nat.add_le_add_left (Nat.le_of_not_lt hn) 87
      · exact Nat.add_le_add_left (Nat.le_of_lt_succ h) 87
    rw [ite_eq_right hnot1, ite_eq_left hcond2]
    rw [Nat.add_sub_cancel_left]

private theorem readHex_digits (code : Nat) :
    ∀ n acc rest,
      readHex acc (digitsOf code n ++ 125 :: rest) =
        some (acc * 16 ^ n + code % 16 ^ n, rest) := by
  intro n
  induction n with
  | zero =>
    intro acc rest
    simp only [digitsOf, List.range_zero, List.reverse_nil, List.map_nil,
      List.nil_append]
    rw [readHex_cons, ite_eq_left rfl]
    have h : acc * 16 ^ 0 + code % 16 ^ 0 = acc := by
      simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    rw [h]
  | succ n ih =>
    intro acc rest
    have hdigits : digitsOf code (n + 1) =
        hexDigit (code / 16 ^ n % 16) :: digitsOf code n := by
      unfold digitsOf
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.map_cons, List.singleton_append]
    rw [hdigits, List.cons_append, readHex_cons]
    have hv : code / 16 ^ n % 16 < 16 :=
      Nat.mod_lt (code / 16 ^ n) (by decide : 0 < 16)
    have hbne : hexDigit (code / 16 ^ n % 16) ≠ 125 := by
      intro heq
      have hb := hexDigit_lt_103 _ hv
      rw [heq] at hb
      exact absurd hb (by decide : ¬ 125 < 103)
    rw [ite_eq_right hbne, hexValue_hexDigit _ hv]
    dsimp only
    rw [ih (acc * 16 + code / 16 ^ n % 16) rest]
    apply congrArg (fun x => some (x, rest))
    have hstep := mod16_step code n
    calc (acc * 16 + code / 16 ^ n % 16) * 16 ^ n + code % 16 ^ n
        = acc * 16 * 16 ^ n + (code / 16 ^ n % 16) * 16 ^ n +
            code % 16 ^ n := by rw [Nat.add_mul]
      _ = acc * 16 * 16 ^ n + code % 16 ^ (n + 1) := by
            rw [Nat.add_assoc, hstep]
      _ = acc * 16 ^ (n + 1) + code % 16 ^ (n + 1) := by
            rw [Nat.mul_assoc]
            congr 1
            rw [Nat.mul_comm 16 (16 ^ n), ← Nat.pow_succ]

private theorem readHex_escape (code : Nat) (rest : List Nat) (pos : code ≠ 0) :
    readHex 0 (digitsOf code (hexCount code) ++ 125 :: rest) = some (code, rest) := by
  rw [readHex_digits]
  have hlt := hexCount_enough code pos
  rw [Nat.mod_eq_of_lt hlt]
  rw [Nat.zero_mul, Nat.zero_add]

private theorem escape_generic (code : Nat) (h1 : code ≠ 0x5c) (h2 : code ≠ 0x0a)
    (h3 : code ≠ 0x0d) (h4 : code ≠ 0x09) (h5 : code ≠ 0) :
    escape code = [92, 117, 123] ++ digitsOf code (hexCount code) ++ [125] := by
  unfold escape digitsOf
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    ite_eq_right h5]

private theorem decode_raw (c : Nat) (rest : List Nat) (hr : refused c = false) :
    decodeEscaped (c :: rest) = some (c, rest) := by
  have h92 : refused 0x5c = true := by decide
  have hne : c ≠ 92 := by
    intro heq
    rw [heq] at hr
    rw [h92] at hr
    exact Bool.noConfusion hr
  rw [decodeEscaped_cons, ite_eq_left hne]

private theorem decode_escape (c : Nat) (rest : List Nat) (hr : refused c = true) :
    decodeEscaped (escape c ++ rest) = some (c, rest) := by
  by_cases h1 : c = 0x5c
  · subst c
    have he : escape 0x5c = [92, 92] := by
      unfold escape
      rw [ite_eq_left rfl]
    rw [he]
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    rfl
  by_cases h2 : c = 0x0a
  · subst c
    have he : escape 0x0a = [92, 110] := by
      unfold escape
      rw [ite_eq_right h1, ite_eq_left rfl]
    rw [he]
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    rfl
  by_cases h3 : c = 0x0d
  · subst c
    have he : escape 0x0d = [92, 114] := by
      unfold escape
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
    rw [he]
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    rfl
  by_cases h4 : c = 0x09
  · subst c
    have he : escape 0x09 = [92, 116] := by
      unfold escape
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]
    rw [he]
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    rfl
  by_cases h5 : c = 0
  · subst c
    have he : escape 0 = [92, 48] := by
      unfold escape
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        ite_eq_left rfl]
    rw [he]
    simp only [List.cons_append, List.nil_append]
    rw [decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    rfl
  · have he := escape_generic c h1 h2 h3 h4 h5
    rw [he]
    have hconcat : ([92, 117, 123] ++ digitsOf c (hexCount c) ++ [125]) ++ rest =
        92 :: 117 :: 123 :: (digitsOf c (hexCount c) ++ 125 :: rest) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hconcat, decodeEscaped_cons]
    have hnot : ¬ ((92 : Nat) ≠ 92) := by decide
    rw [ite_eq_right hnot]
    exact readHex_escape c rest h5

private theorem escapeText_cons (c : Nat) (cs : List Nat) :
    escapeText (c :: cs) =
      (if refused c then escape c else [c]) ++ escapeText cs := by
  simp only [escapeText, List.flatMap_cons]

private theorem decode_token (c : Nat) (rest : List Nat) :
    decodeEscaped ((if refused c then escape c else [c]) ++ rest) = some (c, rest) := by
  by_cases hr : refused c = true
  · have hleft : (if refused c then escape c else [c]) ++ rest =
        escape c ++ rest := by
      rw [ite_eq_left hr]
    rw [hleft]
    exact decode_escape c rest hr
  · have hrf : refused c = false := by
      cases hb : refused c with
      | false => rfl
      | true => exact absurd hb hr
    have hright : (if refused c then escape c else [c]) ++ rest = c :: rest := by
      rw [ite_eq_right hr]
      simp only [List.cons_append, List.nil_append]
    rw [hright]
    exact decode_raw c rest hrf

private theorem escape_injective_aux : (a : List Nat) → ∀ b, escapeText a = escapeText b → a = b
  | [], b, same => by
      cases b with
      | nil => rfl
      | cons d ds =>
        have hdec := congrArg decodeEscaped same
        have hnil : escapeText [] = [] := by
          simp only [escapeText, List.flatMap_nil]
        rw [hnil, escapeText_cons, decode_token d] at hdec
        cases hdec
  | c :: cs, b, same => by
      cases b with
      | nil =>
        have hdec := congrArg decodeEscaped same
        have hnil : escapeText [] = [] := by
          simp only [escapeText, List.flatMap_nil]
        rw [escapeText_cons, decode_token c, hnil] at hdec
        cases hdec
      | cons d ds =>
        have hdec := congrArg decodeEscaped same
        rw [escapeText_cons, decode_token c, escapeText_cons, decode_token d] at hdec
        have hpair := Option.some.inj hdec
        have hcd : c = d := congrArg Prod.fst hpair
        have htail : escapeText cs = escapeText ds := congrArg Prod.snd hpair
        subst d
        exact congrArg (List.cons c) (escape_injective_aux cs ds htail)

/-- Two texts never look the same after escaping. -/
theorem escape_injective (a b : List Nat) (same : escapeText a = escapeText b) : a = b :=
  escape_injective_aux a b same

/-! ## Buffer -/

private def BufferLine (room : Nat) (line : Line) : Prop :=
  line.buf.length ≤ room ∧ ∀ part ∈ line.sent, part ≠ [] ∧ part.length ≤ room

private theorem send_buf_nil (line : Line) : (send line).buf = [] := by
  unfold send
  by_cases hb : line.buf = []
  · rw [ite_eq_left hb]
    exact hb
  · rw [ite_eq_right hb]

private theorem send_full_buf (line : Line) (hbne : line.buf ≠ []) : (send line).buf = [] := by
  unfold send
  rw [ite_eq_right hbne]

private theorem send_flatten (line : Line) :
    (send line).sent.flatten ++ (send line).buf = line.sent.flatten ++ line.buf := by
  unfold send
  by_cases hb : line.buf = []
  · rw [ite_eq_left hb]
  · rw [ite_eq_right hb]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.nil_append, List.append_nil]

private theorem send_good (room : Nat) (line : Line) (good : BufferLine room line) :
    BufferLine room (send line) := by
  unfold send
  by_cases hb : line.buf = []
  · rw [ite_eq_left hb]
    exact good
  · rw [ite_eq_right hb]
    refine ⟨?_, ?_⟩
    · simp only [List.length_nil]
      exact Nat.zero_le room
    · intro part hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · exact good.2 part hp
      · simp only [List.mem_singleton] at hp
        rw [hp]
        exact ⟨hb, good.1⟩

private theorem raw_zero (room : Nat) (line : Line) (bytes : List Nat) :
    raw room 0 line bytes = line := rfl

private theorem raw_nil (room : Nat) (fuel : Nat) (line : Line) :
    raw room (fuel + 1) line [] = line := rfl

private theorem raw_succ_cons (room : Nat) (fuel : Nat) (line : Line)
    (b : Nat) (bs : List Nat) :
    raw room (fuel + 1) line (b :: bs) =
      let line1 := if line.buf.length = room then send line else line
      let now := min (b :: bs).length (room - line1.buf.length)
      raw room fuel ⟨line1.sent, line1.buf ++ (b :: bs).take now⟩
        ((b :: bs).drop now) := rfl

private theorem raw_spec (room : Nat) (hpos : 0 < room) :
    (fuel : Nat) → (line : Line) → (bytes : List Nat) →
      bytes.length ≤ fuel → BufferLine room line →
      BufferLine room (raw room fuel line bytes) ∧
      (raw room fuel line bytes).sent.flatten ++ (raw room fuel line bytes).buf =
        line.sent.flatten ++ line.buf ++ bytes
  | 0, line, bytes, hle, good => by
      have hbytes : bytes = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
      subst hbytes
      rw [raw_zero]
      refine ⟨good, ?_⟩
      simp only [List.append_nil]
  | fuel + 1, line, [], _, good => by
      rw [raw_nil]
      refine ⟨good, ?_⟩
      simp only [List.append_nil]
  | fuel + 1, line, b :: bs, hle, good => by
      let line1 := if line.buf.length = room then send line else line
      let now := min (b :: bs).length (room - line1.buf.length)
      have hline1_eq : line1 = (if line.buf.length = room then send line else line) := rfl
      have hnow_eq : now = min (b :: bs).length (room - line1.buf.length) := rfl
      have hgood1 : BufferLine room line1 := by
        rw [hline1_eq]
        by_cases heq : line.buf.length = room
        · rw [ite_eq_left heq]
          exact send_good room line good
        · rw [ite_eq_right heq]
          exact good
      have hline1_le : line1.buf.length ≤ room := hgood1.1
      have hlt1 : line1.buf.length < room := by
        rw [hline1_eq]
        by_cases heq : line.buf.length = room
        · rw [ite_eq_left heq]
          have hbne : line.buf ≠ [] := by
            intro hnil
            rw [hnil] at heq
            simp only [List.length_nil] at heq
            have hzero : 0 < room := hpos
            rw [← heq] at hzero
            exact Nat.lt_irrefl 0 hzero
          rw [send_full_buf line hbne]
          exact hpos
        · rw [ite_eq_right heq]
          exact Nat.lt_of_le_of_ne good.1 heq
      have hbytespos : 0 < (b :: bs).length := by
        simp only [List.length_cons]
        exact Nat.succ_pos _
      have hsubpos : 0 < room - line1.buf.length := Nat.sub_pos_of_lt hlt1
      have hnowpos : 0 < now := by
        rw [hnow_eq]
        exact Nat.lt_min.mpr ⟨hbytespos, hsubpos⟩
      have hnow_right : now ≤ room - line1.buf.length := by
        rw [hnow_eq]
        exact Nat.min_le_right _ _
      have hgood2 : BufferLine room ⟨line1.sent, line1.buf ++ (b :: bs).take now⟩ := by
        refine ⟨?_, ?_⟩
        · rw [List.length_append]
          have htake : ((b :: bs).take now).length ≤ room - line1.buf.length := by
            rw [List.length_take]
            exact Nat.le_trans (Nat.min_le_left _ _) hnow_right
          have hadd := Nat.add_le_add_left htake line1.buf.length
          have hsum : line1.buf.length + (room - line1.buf.length) = room :=
            Nat.add_sub_of_le hline1_le
          rw [hsum] at hadd
          exact hadd
        · intro part hp
          exact hgood1.2 part hp
      have hrestfuel : ((b :: bs).drop now).length ≤ fuel := by
        rw [List.length_drop]
        have hnow1 : 1 ≤ now := Nat.succ_le_of_lt hnowpos
        have hstep1 : (b :: bs).length - now ≤ (b :: bs).length - 1 :=
          Nat.sub_le_sub_left hnow1 (b :: bs).length
        have hsub1 : (b :: bs).length - 1 = bs.length := by
          rw [List.length_cons, Nat.add_sub_cancel]
        have hbsle : bs.length ≤ fuel := by
          rw [List.length_cons] at hle
          exact Nat.le_of_succ_le_succ hle
        calc (b :: bs).length - now ≤ (b :: bs).length - 1 := hstep1
          _ = bs.length := hsub1
          _ ≤ fuel := hbsle
      have hstep : raw room (fuel + 1) line (b :: bs) =
          raw room fuel ⟨line1.sent, line1.buf ++ (b :: bs).take now⟩
            ((b :: bs).drop now) :=
        raw_succ_cons room fuel line b bs
      have hrec := raw_spec room hpos fuel
        ⟨line1.sent, line1.buf ++ (b :: bs).take now⟩ ((b :: bs).drop now)
        hrestfuel hgood2
      have hline1_flatten : line1.sent.flatten ++ line1.buf =
          line.sent.flatten ++ line.buf := by
        rw [hline1_eq]
        by_cases heq : line.buf.length = room
        · rw [ite_eq_left heq]
          exact send_flatten line
        · rw [ite_eq_right heq]
      rw [hstep]
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2]
      simp only [List.append_assoc, List.take_append_drop]
      rw [← List.append_assoc, hline1_flatten, List.append_assoc]

private theorem foldl_buffer (room : Nat) (hpos : 0 < room) :
    (pieces : List (List Nat)) → ∀ line, BufferLine room line →
      BufferLine room (pieces.foldl (fun line piece => raw room piece.length line piece) line) ∧
      (pieces.foldl (fun line piece => raw room piece.length line piece) line).sent.flatten ++
        (pieces.foldl (fun line piece => raw room piece.length line piece) line).buf =
        line.sent.flatten ++ line.buf ++ pieces.flatten
  | [], line, good => by
      refine ⟨good, ?_⟩
      simp only [List.foldl_nil, List.flatten_nil, List.append_nil]
  | piece :: rest, line, good => by
      let line' := raw room piece.length line piece
      have hraw := raw_spec room hpos piece.length line piece (Nat.le_refl _) good
      have hrec := foldl_buffer room hpos rest line' hraw.1
      refine ⟨hrec.1, ?_⟩
      rw [List.foldl_cons]
      change (List.foldl (fun line piece => raw room piece.length line piece) line' rest).sent.flatten ++
        (List.foldl (fun line piece => raw room piece.length line piece) line' rest).buf = _
      rw [hrec.2]
      rw [List.flatten_cons]
      have hrawflat : line'.sent.flatten ++ line'.buf =
          line.sent.flatten ++ line.buf ++ piece := hraw.2
      calc line'.sent.flatten ++ line'.buf ++ rest.flatten
          = (line'.sent.flatten ++ line'.buf) ++ rest.flatten := by
              rw [List.append_assoc]
        _ = (line.sent.flatten ++ line.buf ++ piece) ++ rest.flatten := by rw [hrawflat]
        _ = line.sent.flatten ++ line.buf ++ (piece ++ rest.flatten) := by
              simp only [List.append_assoc]

private theorem raw_nil_any (room fuel : Nat) (line : Line) :
    raw room fuel line [] = line := by
  cases fuel <;> rfl

private theorem raw_fit (room : Nat) :
    (fuel : Nat) → (line : Line) → (bytes : List Nat) →
      bytes.length ≤ fuel → line.sent = [] →
      line.buf.length + bytes.length ≤ room →
      raw room fuel line bytes = ⟨line.sent, line.buf ++ bytes⟩
  | 0, line, bytes, hle, hsent, hfits => by
      have hbytes : bytes = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
      subst hbytes
      rw [raw_zero]
      simp only [List.append_nil]
  | fuel + 1, line, [], _, _, _ => by
      rw [raw_nil]
      simp only [List.append_nil]
  | fuel + 1, line, b :: bs, hle, hsent, hfits => by
      have hposlen : 0 < (b :: bs).length := by
        simp only [List.length_cons]
        exact Nat.succ_pos _
      have hne : line.buf.length ≠ room := by
        intro heq
        have hgt : room < line.buf.length + (b :: bs).length := by
          rw [heq]
          have h := Nat.add_lt_add_left hposlen room
          simpa only [Nat.add_zero] using h
        exact (Nat.not_le_of_gt hgt) hfits
      have hle_sub : (b :: bs).length ≤ room - line.buf.length := by
        rw [Nat.add_comm] at hfits
        exact Nat.le_sub_of_add_le hfits
      have hmin : min (b :: bs).length (room - line.buf.length) = (b :: bs).length :=
        Nat.min_eq_left hle_sub
      rw [raw_succ_cons]
      dsimp only
      rw [ite_eq_right hne, hmin, List.take_length, List.drop_length, raw_nil_any]

private theorem fold_fit (room : Nat) :
    (pieces : List (List Nat)) → ∀ line, line.sent = [] →
      line.buf.length + pieces.flatten.length ≤ room →
      pieces.foldl (fun line piece => raw room piece.length line piece) line =
        ⟨[], line.buf ++ pieces.flatten⟩
  | [], line, hsent, hfits => by
      rw [List.foldl_nil, List.flatten_nil]
      cases line with
      | mk sent buf =>
        simp only at hsent
        subst sent
        simp only [List.append_nil]
  | piece :: rest, line, hsent, hfits => by
      rw [List.flatten_cons] at hfits ⊢
      have hle_piece : piece.length ≤ (piece ++ rest.flatten).length := by
        rw [List.length_append]
        exact Nat.le_add_right piece.length rest.flatten.length
      have hfits_piece : line.buf.length + piece.length ≤ room := by
        have hadd := Nat.add_le_add_left hle_piece line.buf.length
        exact Nat.le_trans hadd hfits
      have hraw := raw_fit room piece.length line piece (Nat.le_refl _) hsent hfits_piece
      rw [List.foldl_cons]
      rw [hraw]
      have hfits' : (line.buf ++ piece).length + rest.flatten.length ≤ room := by
        rw [List.length_append, Nat.add_assoc]
        rw [List.length_append] at hfits
        exact hfits
      have hih := fold_fit room rest ⟨line.sent, line.buf ++ piece⟩ hsent hfits'
      rw [hih]
      rw [List.append_assoc]

/-- The buffer loses nothing and changes no order. -/
theorem write_whole (room : Nat) (pieces : List (List Nat)) (positive : 0 < room) :
    (write room pieces).flatten = pieces.flatten := by
  have good0 : BufferLine room ⟨[], []⟩ := by
    refine ⟨?_, ?_⟩
    · simp only [List.length_nil]
      exact Nat.zero_le room
    · intro part hp
      exact absurd hp List.not_mem_nil
  have hfold := foldl_buffer room positive pieces ⟨[], []⟩ good0
  let fold := pieces.foldl (fun line piece => raw room piece.length line piece) ⟨[], []⟩
  have hflat_fold : fold.sent.flatten ++ fold.buf = pieces.flatten := by
    have h := hfold.2
    simpa only [fold, List.flatten_nil, List.nil_append] using h
  unfold write
  have hsend := send_flatten fold
  have hbufnil := send_buf_nil fold
  rw [hbufnil, List.append_nil] at hsend
  change (send fold).sent.flatten = pieces.flatten
  rw [hsend, hflat_fold]

theorem write_fits (room : Nat) (pieces : List (List Nat)) (positive : 0 < room) :
    ∀ part ∈ write room pieces, part ≠ [] ∧ part.length ≤ room := by
  have good0 : BufferLine room ⟨[], []⟩ := by
    refine ⟨?_, ?_⟩
    · simp only [List.length_nil]
      exact Nat.zero_le room
    · intro part hp
      exact absurd hp List.not_mem_nil
  have hfold := (foldl_buffer room positive pieces ⟨[], []⟩ good0).1
  have hsend := send_good room
    (pieces.foldl (fun line piece => raw room piece.length line piece) ⟨[], []⟩) hfold
  unfold write
  exact hsend.2

/-- A message that fits leaves in one write. -/
theorem write_once (room : Nat) (pieces : List (List Nat))
    (fits : pieces.flatten.length ≤ room) (some_ : pieces.flatten ≠ []) :
    write room pieces = [pieces.flatten] := by
  have hfits0 : (⟨[], []⟩ : Line).buf.length + pieces.flatten.length ≤ room := by
    simp only [List.length_nil, Nat.zero_add]
    exact fits
  have hfit := fold_fit room pieces ⟨[], []⟩ rfl hfits0
  simp only [List.nil_append] at hfit
  unfold write
  rw [hfit]
  unfold send
  rw [ite_eq_right some_]
  simp only [List.nil_append]

private def civilEra (r : Int) : Date :=
  let year := yearOfEra r
  let day := r - (365 * year + year / 4 - year / 100)
  let shifted := (5 * day + 2) / 153
  let month := if shifted < 10 then shifted + 3 else shifted - 9
  ⟨year + (if month ≤ 2 then 1 else 0), month,
    day - (153 * shifted + 2) / 5 + 1⟩

private def shiftDate (k : Int) (d : Date) : Date :=
  ⟨d.year + 400 * k, d.month, d.day⟩

private theorem civil_shift (days : Int) :
    civil days = shiftDate ((days + 719468) / 146097)
      (civilEra ((days + 719468) % 146097)) := by
  unfold civil
  dsimp only
  generalize hx : days + 719468 = x
  generalize hq : x / 146097 = q
  generalize hr : x % 146097 = r
  dsimp only [civilEra, shiftDate]
  simp only [Date.mk.injEq]
  constructor
  simp only [Int.mul_comm, Int.add_comm, Int.add_assoc, Int.add_left_comm]
  · constructor <;> trivial

private theorem leap_shift (year k : Int) : leap (year + 400 * k) = leap year := by
  unfold leap
  have h4 : (year + 400 * k) % 4 = year % 4 := by
    have hm : (400 : Int) * k = 4 * (100 * k) := by
      rw [← Int.mul_assoc]
      rw [show (4 : Int) * 100 = 400 by decide]
    rw [hm, Int.add_mul_emod_self_left]
  have h100 : (year + 400 * k) % 100 = year % 100 := by
    have hm : (400 : Int) * k = 100 * (4 * k) := by
      rw [← Int.mul_assoc]
      rw [show (100 : Int) * 4 = 400 by decide]
    rw [hm, Int.add_mul_emod_self_left]
  have h400 : (year + 400 * k) % 400 = year % 400 := by
    rw [Int.add_mul_emod_self_left]
  rw [h4, h100, h400]

private theorem monthLength_shift (year month k : Int) :
    monthLength (year + 400 * k) month = monthLength year month := by
  unfold monthLength
  by_cases hm : month = 2
  · rw [ite_eq_left hm, ite_eq_left hm]
    rw [leap_shift year k]
  · rw [ite_eq_right hm, ite_eq_right hm]

private theorem nextDay_shift (k : Int) (d : Date) :
    nextDay (shiftDate k d) = shiftDate k (nextDay d) := by
  rcases d with ⟨year, month, day⟩
  unfold nextDay shiftDate
  dsimp only
  have hml : monthLength (year + 400 * k) month = monthLength year month :=
    monthLength_shift year month k
  by_cases hday : day < monthLength year month
  · have hday' : day < monthLength (year + 400 * k) month := by
      rw [hml]
      exact hday
    rw [ite_eq_left hday, ite_eq_left hday']
  · have hday' : ¬ day < monthLength (year + 400 * k) month := by
      rw [hml]
      exact hday
    rw [ite_eq_right hday, ite_eq_right hday']
    by_cases hm : month < 12
    · rw [ite_eq_left hm, ite_eq_left hm]
    · rw [ite_eq_right hm, ite_eq_right hm]
      simp only [Date.mk.injEq]
      constructor
      simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
      · constructor <;> trivial


private theorem intCast_succ (n : Nat) : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
  simpa using Int.natCast_succ n

private def yearStart (k : Int) : Int :=
  365 * k + k / 4 - k / 100 + k / 400

private def eraNumer (r : Int) : Int :=
  r - r / 1460 + r / 36524 - r / 146096

private theorem ediv_succ_le (a d : Int) (hd : 0 < d) :
    (a + 1) / d ≤ a / d + 1 := by
  have hdecomp : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hremlt : a % d < d := Int.emod_lt_of_pos a hd
  have hrem1 : a % d + 1 ≤ d := Int.add_one_le_iff.mpr hremlt
  have haeq : a + 1 = d * (a / d) + a % d + 1 :=
    (congrArg (fun x => x + 1) hdecomp).symm
  have ha1 : a + 1 ≤ d * (a / d) + d := by
    calc a + 1 = d * (a / d) + a % d + 1 := haeq
      _ = d * (a / d) + (a % d + 1) := by rw [Int.add_assoc]
      _ ≤ d * (a / d) + d := Int.add_le_add_left hrem1 (d * (a / d))
  have hrew : (a / d + 1) * d = d * (a / d) + d := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (a / d) d]
  rw [← hrew] at ha1
  exact Int.ediv_le_of_le_mul hd ha1

private theorem eraNumer_le_succ (r : Int) (hr0 : 0 ≤ r) (hr : r ≤ 146095) :
    eraNumer r ≤ eraNumer (r + 1) := by
  by_cases hlt : r < 146095
  · have hstep_r : r + 1 < 146096 := by
      have := Int.add_lt_add_right hlt 1
      simpa using this
    have h0r1 : 0 ≤ r + 1 := by
      have := Int.add_le_add hr0 (by decide : (0 : Int) ≤ 1)
      simpa using this
    have hc_eq : (r + 1) / 146096 = r / 146096 := by
      have h1 : (r + 1) / 146096 = 0 := Int.ediv_eq_zero_of_lt h0r1 hstep_r
      have h2 : r / 146096 = 0 :=
        Int.ediv_eq_zero_of_lt hr0 (Int.lt_of_lt_of_le hlt (by decide))
      rw [h1, h2]
    have hA : (r + 1) / 1460 ≤ r / 1460 + 1 :=
      ediv_succ_le r 1460 (by decide)
    have hB : r / 36524 ≤ (r + 1) / 36524 :=
      Int.ediv_le_ediv (by decide : (0 : Int) < 36524)
        (Int.le_of_lt ((Int.lt_add_one_iff).mpr (Int.le_refl r)))
    have hleft : r - r / 1460 ≤ (r + 1) - (r + 1) / 1460 := by
      have hsub := Int.sub_le_sub_left hA (r + 1)
      have heq : (r + 1) - (r / 1460 + 1) = r - r / 1460 := by
        rw [Int.add_sub_add_right]
      rw [heq] at hsub
      exact hsub
    have hright : r / 36524 - r / 146096 ≤
        (r + 1) / 36524 - (r + 1) / 146096 := by
      rw [hc_eq]
      exact Int.sub_le_sub_right hB (r / 146096)
    unfold eraNumer
    rw [Int.add_sub_assoc, Int.add_sub_assoc]
    exact Int.add_le_add hleft hright
  · have heq : r = 146095 := by
      exact Int.le_antisymm hr (Int.le_of_not_gt hlt)
    subst heq
    decide

private def leapC (year : Int) : Bool :=
  decide (year % 4 = 0) &&
    (decide (year % 100 ≠ 0) || decide (year % 400 = 0))

private theorem leapC_eq_leap (year : Int) : leapC year = leap year := by
  unfold leapC leap
  rfl

private def yearCheck (y : Nat) : Bool :=
  let Y : Int := Int.ofNat y
  let A := yearStart Y
  let B := yearStart (Y + 1) - 1
  decide (0 ≤ A) && decide (yearStart (Y + 1) ≤ 146097) &&
    decide (yearStart (Y + 1) - yearStart Y =
      365 + (if leapC (Y + 1) then (1 : Int) else 0)) &&
    decide (365 * Y ≤ eraNumer A) && decide (eraNumer B < 365 * (Y + 1))

private def checkYears : Nat → Bool
  | 0 => true
  | n + 1 => yearCheck n && checkYears n

private theorem checkYears_true : checkYears 400 = true := by decide +kernel

private theorem checkYears_sound : (n : Nat) → checkYears n = true →
    ∀ y : Nat, y < n → yearCheck y = true
  | 0, _, y, hy => absurd hy (Nat.not_lt_zero y)
  | k + 1, h, y, hy => by
      rw [checkYears] at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hk, hrest⟩
      by_cases hylt : y < k
      · exact checkYears_sound k hrest y hylt
      · have hle : y ≤ k := Nat.le_of_lt_succ hy
        have hyk : y = k := Nat.le_antisymm hle (Nat.le_of_not_lt hylt)
        subst hyk
        exact hk

private theorem yearCheck_unpack (y : Nat) (h : yearCheck y = true) :
    let Y : Int := Int.ofNat y
    0 ≤ yearStart Y ∧ yearStart (Y + 1) ≤ 146097 ∧
      yearStart (Y + 1) - yearStart Y =
        365 + (if leapC (Y + 1) then (1 : Int) else 0) ∧
      365 * Y ≤ eraNumer (yearStart Y) ∧
      eraNumer (yearStart (Y + 1) - 1) < 365 * (Y + 1) := by
  dsimp only [yearCheck] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
    of_decide_eq_true h4, of_decide_eq_true h5⟩

private theorem yearStart_400 : yearStart (Int.ofNat 400) = 146097 := by decide

private theorem find_year_aux (r : Int) (hr0 : 0 ≤ r) :
    (k : Nat) → r < yearStart (Int.ofNat k) →
      ∃ j : Nat, j < k ∧ yearStart (Int.ofNat j) ≤ r ∧
        r < yearStart (Int.ofNat (j + 1))
  | 0, h => by
      have h0 : yearStart (Int.ofNat 0) = 0 := by decide
      rw [h0] at h
      exact absurd h (Int.not_lt_of_ge hr0)
  | k + 1, h => by
      by_cases hk : r < yearStart (Int.ofNat k)
      · obtain ⟨j, hj, hlo, hhi⟩ := find_year_aux r hr0 k hk
        exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
      · have hkle : yearStart (Int.ofNat k) ≤ r := Int.le_of_not_gt hk
        exact ⟨k, Nat.lt_succ_self k, hkle, h⟩

private theorem eraNumer_natCast_le (r : Int) (hr0 : 0 ≤ r) :
    (n : Nat) → r + Int.ofNat n ≤ 146096 →
      eraNumer r ≤ eraNumer (r + Int.ofNat n)
  | 0, _ => by
      have h : r + Int.ofNat 0 = r := by
        rw [show Int.ofNat 0 = (0 : Int) by decide, Int.add_zero]
      rw [h]
      exact Int.le_refl _
  | n + 1, hle => by
      have hle' : r + Int.ofNat n ≤ 146095 := by
        have hlt : r + Int.ofNat n < 146096 := by
          apply Int.add_one_le_iff.mp
          rw [intCast_succ n, ← Int.add_assoc] at hle
          exact hle
        exact Int.le_sub_one_of_lt hlt
      have h0n : 0 ≤ r + Int.ofNat n := by
        have := Int.add_le_add hr0 (Int.natCast_nonneg n)
        simpa using this
      have hboundn : r + Int.ofNat n ≤ 146096 := by
        have : r + Int.ofNat n + 1 ≤ 146096 := by
          rw [intCast_succ n, ← Int.add_assoc] at hle
          exact hle
        exact Int.le_of_lt (Int.add_one_le_iff.mp this)
      have ih := eraNumer_natCast_le r hr0 n hboundn
      have hstep := eraNumer_le_succ (r + Int.ofNat n) h0n hle'
      have heq : r + Int.ofNat n + 1 = r + Int.ofNat (n + 1) := by
        rw [intCast_succ n, Int.add_assoc]
      rw [heq] at hstep
      exact Int.le_trans ih hstep

private theorem eraNumer_mono {r s : Int} (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (hs : s ≤ 146096) : eraNumer r ≤ eraNumer s := by
  have hnonneg : 0 ≤ s - r := Int.sub_nonneg.mpr hrs
  let n := Int.toNat (s - r)
  have hn : Int.ofNat n = s - r := by
    simpa [n] using Int.toNat_of_nonneg hnonneg
  have hsr : s = r + Int.ofNat n := by
    rw [hn, Int.add_comm r (s - r), Int.sub_add_cancel]
  have hbound : r + Int.ofNat n ≤ 146096 := by rw [← hsr]; exact hs
  have h := eraNumer_natCast_le r hr0 n hbound
  rw [hsr]
  exact h

private theorem yearOfEra_bounds (r : Int) (hr0 : 0 ≤ r) (hrlt : r < 146097) :
    let y := yearOfEra r
    0 ≤ y ∧ y < 400 ∧ yearStart y ≤ r ∧ r < yearStart (y + 1) := by
  have hr400 : r < yearStart (Int.ofNat 400) := by
    rw [yearStart_400]
    exact hrlt
  obtain ⟨j, hj, hjlo, hjhi⟩ := find_year_aux r hr0 400 hr400
  let J : Int := Int.ofNat j
  have hJ0 : 0 ≤ J := Int.natCast_nonneg j
  have hcheck := checkYears_sound 400 checkYears_true j hj
  have hbounds := yearCheck_unpack j hcheck
  dsimp only at hbounds
  rcases hbounds with ⟨hA0, hBtop, hstep, hlow0, hup0⟩
  have hJ_B : r ≤ yearStart (J + 1) - 1 := Int.le_sub_one_of_lt hjhi
  have hr146096 : r ≤ 146096 := by
    have := Int.le_sub_one_of_lt hrlt
    simpa using this
  have hB_B : yearStart (J + 1) - 1 ≤ 146096 := by
    change yearStart (Int.ofNat j + 1) - 1 ≤ 146096
    have := Int.sub_le_sub_right hBtop 1
    simpa using this
  have hmono_lo : eraNumer (yearStart J) ≤ eraNumer r :=
    eraNumer_mono hA0 hjlo hr146096
  have hmono_hi : eraNumer r ≤ eraNumer (yearStart (J + 1) - 1) :=
    eraNumer_mono hr0 hJ_B hB_B
  have hb_low : 365 * J ≤ eraNumer r := Int.le_trans hlow0 hmono_lo
  have hb_up : eraNumer r < 365 * (J + 1) :=
    Int.lt_of_le_of_lt hmono_hi hup0
  have hy_eq : yearOfEra r = J := by
    unfold yearOfEra
    change eraNumer r / 365 = J
    have hle : J ≤ eraNumer r / 365 := by
      apply (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 365)).mpr
      rw [Int.mul_comm]
      exact hb_low
    have hlt : eraNumer r / 365 < J + 1 := by
      apply (Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 365)).mpr
      rw [Int.mul_comm]
      exact hb_up
    exact Int.le_antisymm (Int.le_of_lt_add_one hlt) hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy_eq]; exact hJ0
  · rw [hy_eq]; exact Int.ofNat_lt.mpr hj
  · rw [hy_eq]; exact hjlo
  · rw [hy_eq]
    have hsucc : J + 1 = Int.ofNat (j + 1) := intCast_succ j
    rw [hsucc]
    exact hjhi

private theorem yearCheck_step (y : Nat) (hy : y < 400) :
    yearStart (Int.ofNat (y + 1)) - yearStart (Int.ofNat y) =
      365 + (if leapC (Int.ofNat (y + 1)) then (1 : Int) else 0) := by
  have h := checkYears_sound 400 checkYears_true y hy
  have hb := yearCheck_unpack y h
  dsimp only at hb
  exact hb.2.2.1

private theorem yearStep_pos (y : Nat) (hy : y < 400) :
    0 < yearStart (Int.ofNat (y + 1)) - yearStart (Int.ofNat y) := by
  rw [yearCheck_step y hy]
  by_cases hb : leapC (Int.ofNat (y + 1)) = true
  · have h : (if leapC (Int.ofNat (y + 1)) then (1 : Int) else 0) = 1 :=
      ite_eq_left hb
    rw [h]
    decide
  · have h : (if leapC (Int.ofNat (y + 1)) then (1 : Int) else 0) = 0 :=
      ite_eq_right hb
    rw [h]
    decide

private theorem yearStart_le_of_le : (b : Nat) → b ≤ 400 →
    ∀ a : Nat, a ≤ b → yearStart (Int.ofNat a) ≤ yearStart (Int.ofNat b)
  | 0, _, a, ha => by
      have : a = 0 := Nat.eq_zero_of_le_zero ha
      subst this
      exact Int.le_refl _
  | b + 1, hb, a, ha => by
      by_cases hab : a = b + 1
      · rw [hab]
        exact Int.le_refl _
      · have hale : a ≤ b := by
          have hlt : a < b + 1 := Nat.lt_of_le_of_ne ha hab
          exact Nat.le_of_lt_succ hlt
        have ih := yearStart_le_of_le b (Nat.le_of_lt (Nat.lt_of_succ_le hb)) a hale
        have hpos := yearStep_pos b (Nat.lt_of_succ_le hb)
        have hadd : yearStart (Int.ofNat (b + 1)) =
            yearStart (Int.ofNat b) +
              (yearStart (Int.ofNat (b + 1)) - yearStart (Int.ofNat b)) := by
          rw [Int.add_comm, Int.sub_add_cancel]
        have hlt_step : yearStart (Int.ofNat b) < yearStart (Int.ofNat (b + 1)) := by
          rw [hadd]
          have := Int.add_lt_add_left hpos (yearStart (Int.ofNat b))
          simpa using this
        exact Int.le_trans ih (Int.le_of_lt hlt_step)

private theorem yearOfEra_of_bounds {r : Int} {y : Nat} (hy : y < 400)
    (hlo : yearStart (Int.ofNat y) ≤ r) (hhi : r < yearStart (Int.ofNat (y + 1)))
    (hr0 : 0 ≤ r) (hrlt : r < 146097) :
    yearOfEra r = Int.ofNat y := by
  have hb := yearOfEra_bounds r hr0 hrlt
  dsimp only at hb
  rcases hb with ⟨hz0, hzlt, hzlo, hzhi⟩
  let z : Nat := (yearOfEra r).toNat
  have hzcast : Int.ofNat z = yearOfEra r := by
    simpa [z] using Int.toNat_of_nonneg hz0
  have hzltN : z < 400 := by
    have h : Int.ofNat z < (400 : Int) := by
      rw [hzcast]
      exact hzlt
    exact Int.ofNat_lt.mp h
  have hzlo' : yearStart (Int.ofNat z) ≤ r := by
    rw [hzcast]
    exact hzlo
  have hzhi' : r < yearStart (Int.ofNat (z + 1)) := by
    have h' : r < yearStart (yearOfEra r + 1) := hzhi
    rw [← hzcast, ← intCast_succ z] at h'
    exact h'
  have hzy : z ≤ y := by
    by_cases hgt : y + 1 ≤ z
    · have hle1 := yearStart_le_of_le z (Nat.le_of_lt hzltN) (y + 1) hgt
      have hlt1 : yearStart (Int.ofNat (y + 1)) <
          yearStart (Int.ofNat (y + 1)) :=
        Int.lt_of_le_of_lt (Int.le_trans hle1 hzlo') hhi
      exact absurd hlt1 (Int.lt_irrefl _)
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hgt)
  have hyz : y ≤ z := by
    by_cases hgt : z + 1 ≤ y
    · have hle1 := yearStart_le_of_le y (Nat.le_of_lt hy) (z + 1) hgt
      have hlt1 : yearStart (Int.ofNat (z + 1)) <
          yearStart (Int.ofNat (z + 1)) :=
        Int.lt_of_le_of_lt (Int.le_trans hle1 hlo) hzhi'
      exact absurd hlt1 (Int.lt_irrefl _)
    · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge hgt)
  have hz_eq : z = y := Nat.le_antisymm hzy hyz
  rw [← hzcast]
  rw [hz_eq]

private def monthLen (b : Bool) (m : Int) : Int :=
  if m = 2 then (if b then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

private def monthOfInt (d : Int) : Int :=
  let k := (5 * d + 2) / 153
  if k < 10 then k + 3 else k - 9

private def dayOfInt (d : Int) : Int :=
  let k := (5 * d + 2) / 153
  d - (153 * k + 2) / 5 + 1

private def monthP (b : Bool) (D : Int) : Prop :=
  let k := (5 * D + 2) / 153
  let m := if k < 10 then k + 3 else k - 9
  let day := D - (153 * k + 2) / 5 + 1
  let len : Int := if b then 366 else 365
  1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ monthLen b m ∧
    (D + 1 < len →
      let k1 := (5 * (D + 1) + 2) / 153
      let m1 := if k1 < 10 then k1 + 3 else k1 - 9
      let day1 := D + 1 - (153 * k1 + 2) / 5 + 1
      (day < monthLen b m →
        m1 = m ∧ day1 = day + 1 ∧ (m1 ≤ 2 ↔ m ≤ 2)) ∧
      (day = monthLen b m →
        m ≠ 2 ∧ m1 = (if m = 12 then 1 else m + 1) ∧ day1 = 1 ∧
          ((m1 ≤ 2) ↔ ((m ≤ 2) ∨ (m = 12))))) ∧
    (D + 1 = len → m = 2 ∧ day = monthLen b 2)

private instance (b : Bool) (D : Int) : Decidable (monthP b D) := by
  unfold monthP
  infer_instance

private def checkMonth (b : Bool) (d : Nat) : Bool :=
  decide (monthP b (Int.ofNat d))

private def checkMonths (b : Bool) : Nat → Bool
  | 0 => true
  | n + 1 => checkMonth b n && checkMonths b n

private theorem checkMonths_false : checkMonths false 365 = true := by decide +kernel
private theorem checkMonths_true : checkMonths true 366 = true := by decide +kernel

private theorem checkMonths_sound (b : Bool) :
    (n : Nat) → checkMonths b n = true →
      ∀ d : Nat, d < n → monthP b (Int.ofNat d)
  | 0, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | k + 1, h, d, hd => by
      rw [checkMonths] at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hk, hrest⟩
      by_cases hdk : d < k
      · exact checkMonths_sound b k hrest d hdk
      · have hdk' : d = k := by
          have hle : d ≤ k := Nat.le_of_lt_succ hd
          exact Nat.le_antisymm hle (Nat.le_of_not_lt hdk)
        subst hdk'
        exact of_decide_eq_true hk

private theorem monthP_of_int (b : Bool) (D : Int) (hD0 : 0 ≤ D)
    (hDlt : D < (if b then 366 else 365)) : monthP b D := by
  let n := Int.toNat D
  have hn : Int.ofNat n = D := by
    simpa [n] using Int.toNat_of_nonneg hD0
  cases b with
  | false =>
      have hDlt' : D < 365 := by simpa using hDlt
      have hnlt : n < 365 := by
        exact Int.ofNat_lt.mp (by
          have hInt : Int.ofNat n < Int.ofNat 365 := by
            rw [hn]
            exact hDlt'
          exact hInt)
      have hcase := checkMonths_sound false 365 checkMonths_false n hnlt
      rwa [hn] at hcase
  | true =>
      have hDlt' : D < 366 := by simpa using hDlt
      have hnlt : n < 366 := by
        exact Int.ofNat_lt.mp (by
          have hInt : Int.ofNat n < Int.ofNat 366 := by
            rw [hn]
            exact hDlt'
          exact hInt)
      have hcase := checkMonths_sound true 366 checkMonths_true n hnlt
      rwa [hn] at hcase

private theorem monthP_local (b : Bool) (D : Int) (hD0 : 0 ≤ D)
    (hDlt : D < (if b then 366 else 365)) :
    let m := monthOfInt D
    let day := dayOfInt D
    1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ day ∧ day ≤ monthLen b m ∧
    (D + 1 < (if b then 366 else 365) →
      let m1 := monthOfInt (D + 1)
      let day1 := dayOfInt (D + 1)
      (day < monthLen b m →
        m1 = m ∧ day1 = day + 1 ∧ (m1 ≤ 2 ↔ m ≤ 2)) ∧
      (day = monthLen b m →
        m ≠ 2 ∧ m1 = (if m = 12 then 1 else m + 1) ∧ day1 = 1 ∧
          ((m1 ≤ 2) ↔ ((m ≤ 2) ∨ (m = 12))))) ∧
    (D + 1 = (if b then 366 else 365) → m = 2 ∧ day = monthLen b 2) := by
  have h := monthP_of_int b D hD0 hDlt
  dsimp only [monthP] at h
  dsimp only [monthOfInt, dayOfInt]
  exact h

private theorem yearData (r : Int) (hr0 : 0 ≤ r) (hrlt : r < 146097) :
    let z := (yearOfEra r).toNat
    yearOfEra r = Int.ofNat z ∧ z < 400 ∧
      yearStart (Int.ofNat z) ≤ r ∧ r < yearStart (Int.ofNat (z + 1)) := by
  have hb := yearOfEra_bounds r hr0 hrlt
  dsimp only at hb
  rcases hb with ⟨hy0, hy400, hlo, hhi⟩
  let z : Nat := (yearOfEra r).toNat
  have hzcast : Int.ofNat z = yearOfEra r := by
    simpa [z] using Int.toNat_of_nonneg hy0
  refine ⟨hzcast.symm, ?_, ?_, ?_⟩
  · have h : Int.ofNat z < (400 : Int) := by rw [hzcast]; exact hy400
    exact Int.ofNat_lt.mp h
  · rw [hzcast]; exact hlo
  · rw [← hzcast, ← intCast_succ z] at hhi
    exact hhi

private def localDate (y : Nat) (d : Int) : Date :=
  let m := monthOfInt d
  let day := dayOfInt d
  ⟨Int.ofNat y + (if m ≤ 2 then 1 else 0), m, day⟩

private theorem civilEra_eq_local (r : Int) (y : Nat) (hy : y < 400)
    (hyEq : yearOfEra r = Int.ofNat y) :
    civilEra r = localDate y (r - yearStart (Int.ofNat y)) := by
  unfold civilEra localDate monthOfInt dayOfInt yearStart
  dsimp only
  rw [hyEq]
  have hydiv : (Int.ofNat y) / 400 = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg y) (Int.ofNat_lt.mpr hy)
  rw [hydiv]
  simp only [Int.add_zero]

private theorem monthLength_eq_monthLen (y : Nat) (q : Int) (m : Int) :
    monthLength (Int.ofNat y + (if m ≤ 2 then 1 else 0) + 400 * q) m =
      monthLen (leap (Int.ofNat (y + 1))) m := by
  unfold monthLength monthLen
  by_cases hm : m = 2
  · rw [ite_eq_left hm, ite_eq_left hm]
    have hyear : Int.ofNat y + (if m ≤ 2 then 1 else 0) + 400 * q =
        Int.ofNat (y + 1) + 400 * q := by
      have hmle : m ≤ 2 := by rw [hm]; decide
      rw [ite_eq_left hmle, intCast_succ y]
    rw [hyear, leap_shift (Int.ofNat (y + 1)) q]
  · rw [ite_eq_right hm, ite_eq_right hm]

private theorem ite_le_two_eq (a b : Int) (h : (a ≤ 2) ↔ (b ≤ 2)) :
    (if a ≤ 2 then (1 : Int) else 0) = (if b ≤ 2 then (1 : Int) else 0) := by
  by_cases hb : b ≤ 2
  · have ha : a ≤ 2 := h.mpr hb
    rw [ite_eq_left ha, ite_eq_left hb]
  · have ha : ¬ a ≤ 2 := fun ha' => hb (h.mp ha')
    rw [ite_eq_right ha, ite_eq_right hb]

private theorem localDate_next_within (z : Nat) (D : Int) (hD0 : 0 ≤ D)
    (hDlt : D < (if leap (Int.ofNat (z + 1)) then 366 else 365))
    (hDnext : D + 1 < (if leap (Int.ofNat (z + 1)) then 366 else 365)) :
    nextDay (localDate z D) = localDate z (D + 1) := by
  have hP := monthP_local (leap (Int.ofNat (z + 1))) D hD0 hDlt
  dsimp only at hP
  rcases hP with ⟨hm1, hm12, hd1, hd4, hnext, _⟩
  have hn := hnext hDnext
  rcases hn with ⟨hltbranch, heqbranch⟩
  have hml : monthLength
      (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0)) (monthOfInt D) =
      monthLen (leap (Int.ofNat (z + 1))) (monthOfInt D) := by
    simpa using monthLength_eq_monthLen z 0 (monthOfInt D)
  dsimp only [localDate]
  unfold nextDay
  dsimp only
  by_cases hlt : dayOfInt D <
      monthLength (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0))
        (monthOfInt D)
  · rw [ite_eq_left hlt]
    have hlt' : dayOfInt D < monthLen (leap (Int.ofNat (z + 1))) (monthOfInt D) := by
      rwa [hml] at hlt
    rcases hltbranch hlt' with ⟨hmEq, hdayEq, hiff⟩
    rw [hmEq, hdayEq]
  · rw [ite_eq_right hlt]
    have hle : dayOfInt D ≤
        monthLength (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0))
          (monthOfInt D) := by
      rw [hml]
      exact hd4
    have hdayEq : dayOfInt D =
        monthLength (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0))
          (monthOfInt D) := Int.le_antisymm hle (Int.le_of_not_gt hlt)
    have hval : dayOfInt D = monthLen (leap (Int.ofNat (z + 1))) (monthOfInt D) := by
      rw [hdayEq, hml]
    rcases heqbranch hval with ⟨hmneq2, hm1Eq, hday1Eq, hiff2⟩
    by_cases hm12case : monthOfInt D = 12
    · have hnotlt : ¬ monthOfInt D < 12 := by
        rw [hm12case]
        decide
      rw [ite_eq_right hnotlt, hm1Eq, hm12case, hday1Eq]
      have hm1val : (if (12 : Int) = 12 then (1 : Int) else 12 + 1) = 1 := by
        rw [ite_eq_left rfl]
      rw [hm1val]
      rw [ite_eq_left (by decide : (1 : Int) ≤ 2)]
      rw [ite_eq_right (by decide : ¬ (12 : Int) ≤ 2)]
      simp
    · have hmlt12 : monthOfInt D < 12 := by
        by_cases h : monthOfInt D < 12
        · exact h
        · have hge : 12 ≤ monthOfInt D := Int.le_of_not_gt h
          exact absurd (Int.le_antisymm hm12 hge) hm12case
      rw [ite_eq_left hmlt12]
      have hiff' : (monthOfInt (D + 1) ≤ 2) ↔ (monthOfInt D ≤ 2) := by
        constructor
        · intro h
          rcases hiff2.mp h with hq | heq
          · exact hq
          · exact absurd heq hm12case
        · intro h
          exact hiff2.mpr (Or.inl h)
      have hind := ite_le_two_eq _ _ hiff'
      rw [hind, hm1Eq, ite_eq_right hm12case, hday1Eq]

private theorem localDate_next_end (z : Nat) (D : Int) (hD0 : 0 ≤ D)
    (hDlt : D < (if leap (Int.ofNat (z + 1)) then 366 else 365))
    (hDend : D + 1 = (if leap (Int.ofNat (z + 1)) then 366 else 365)) :
    nextDay (localDate z D) = localDate (z + 1) 0 := by
  have hP := monthP_local (leap (Int.ofNat (z + 1))) D hD0 hDlt
  dsimp only at hP
  rcases hP with ⟨hm1, hm12, hd1, hd4, _, hend⟩
  rcases hend hDend with ⟨hmEq2, hdayEq⟩
  have hm3 : monthOfInt D = 2 := hmEq2
  have hday2 : dayOfInt D = (if leap (Int.ofNat (z + 1)) then 29 else 28) := by
    rw [hdayEq]
    unfold monthLen
    rw [ite_eq_left (by decide : (2 : Int) = 2)]
  have hml : monthLength
      (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0)) (monthOfInt D) =
      (if leap (Int.ofNat (z + 1)) then 29 else 28) := by
    have h := monthLength_eq_monthLen z 0 (monthOfInt D)
    have hb : monthLen (leap (Int.ofNat (z + 1))) (monthOfInt D) =
        (if leap (Int.ofNat (z + 1)) then 29 else 28) := by
      rw [hm3]
      unfold monthLen
      rw [ite_eq_left (by decide : (2 : Int) = 2)]
    rw [← hb]
    simpa using h
  dsimp only [localDate]
  unfold nextDay
  dsimp only
  have hnotlt : ¬ dayOfInt D <
      monthLength (Int.ofNat z + (if monthOfInt D ≤ 2 then 1 else 0))
        (monthOfInt D) := by
    rw [hml, hday2]
    exact Int.lt_irrefl _
  rw [ite_eq_right hnotlt]
  have hm2le : monthOfInt D ≤ 2 := by rw [hm3]; decide
  have hmlt : monthOfInt D < 12 := by rw [hm3]; decide
  rw [ite_eq_left hmlt]
  have hm3eq : monthOfInt 0 = 3 := by decide
  have hd0eq : dayOfInt 0 = 1 := by decide
  rw [hm3eq, hd0eq, hm3]
  have hle2 : (2 : Int) ≤ 2 := by decide
  have hnot3 : ¬ (3 : Int) ≤ 2 := by decide
  rw [ite_eq_left hle2, ite_eq_right hnot3]
  simp only [Date.mk.injEq]
  constructor
  · rw [intCast_succ z]
    simp only [Int.add_zero]
  · constructor <;> trivial

private theorem yearStart_step_len (z : Nat) (hz : z < 400) :
    yearStart (Int.ofNat (z + 1)) =
      (if leap (Int.ofNat (z + 1)) then (366 : Int) else 365) +
        yearStart (Int.ofNat z) := by
  have hstep := yearCheck_step z hz
  have hlen : yearStart (Int.ofNat (z + 1)) - yearStart (Int.ofNat z) =
      (if leap (Int.ofNat (z + 1)) then (366 : Int) else 365) := by
    rw [hstep, ← leapC_eq_leap (Int.ofNat (z + 1))]
    by_cases hb : leapC (Int.ofNat (z + 1)) = true
    · have h1 : (if leapC (Int.ofNat (z + 1)) then (1 : Int) else 0) = 1 :=
        ite_eq_left hb
      have h2 : (if leapC (Int.ofNat (z + 1)) then (366 : Int) else 365) = 366 := by
        exact ite_eq_left hb
      rw [h1, h2]
      decide
    · have h1 : (if leapC (Int.ofNat (z + 1)) then (1 : Int) else 0) = 0 :=
        ite_eq_right hb
      have h2 : (if leapC (Int.ofNat (z + 1)) then (366 : Int) else 365) = 365 := by
        exact ite_eq_right hb
      rw [h1, h2]
      decide
  rw [← hlen]
  exact (Int.sub_add_cancel _ _).symm

private theorem yearStart_lt_succ (z : Nat) (hz : z < 400) :
    yearStart (Int.ofNat z) < yearStart (Int.ofNat (z + 1)) := by
  have hpos := yearStep_pos z hz
  have hadd : yearStart (Int.ofNat (z + 1)) =
      yearStart (Int.ofNat z) +
        (yearStart (Int.ofNat (z + 1)) - yearStart (Int.ofNat z)) := by
    rw [Int.add_comm, Int.sub_add_cancel]
  rw [hadd]
  have := Int.add_lt_add_left hpos (yearStart (Int.ofNat z))
  simpa using this

private theorem civilEra_step (r : Int) (hr0 : 0 ≤ r) (hrlt : r < 146096) :
    nextDay (civilEra r) = civilEra (r + 1) := by
  have hdata := yearData r hr0 (Int.lt_of_lt_of_le hrlt (by decide))
  dsimp only at hdata
  rcases hdata with ⟨hyEq, hzlt, hzlo, hzhi⟩
  let z : Nat := (yearOfEra r).toNat
  let bs : Bool := leap (Int.ofNat (z + 1))
  let D : Int := r - yearStart (Int.ofNat z)
  have hce := civilEra_eq_local r z hzlt hyEq
  have hD0 : 0 ≤ D := Int.sub_nonneg.mpr hzlo
  have hlen := yearStart_step_len z hzlt
  have hDlt : D < (if bs then 366 else 365) := by
    have hD_eq : D + yearStart (Int.ofNat z) = r := by
      dsimp only [D]
      exact Int.sub_add_cancel r (yearStart (Int.ofNat z))
    have h := hzhi
    rw [hlen] at h
    rw [← hD_eq] at h
    rw [Int.add_comm D (yearStart (Int.ofNat z)),
      Int.add_comm (if bs then (366 : Int) else 365)
        (yearStart (Int.ofNat z))] at h
    exact (Int.add_lt_add_iff_left (yearStart (Int.ofNat z))).mp h
  have hr_eq : r = yearStart (Int.ofNat z) + D := by
    have h : D + yearStart (Int.ofNat z) = r := by
      dsimp only [D]
      exact Int.sub_add_cancel r (yearStart (Int.ofNat z))
    rw [Int.add_comm D (yearStart (Int.ofNat z))] at h
    exact h.symm
  have hr1pos : 0 ≤ r + 1 := by
    have := Int.add_le_add hr0 (by decide : (0 : Int) ≤ 1)
    simpa using this
  have hr1lt : r + 1 < 146097 := by
    have := Int.add_lt_add_right hrlt 1
    simpa using this
  have hr1_le : r ≤ r + 1 :=
    Int.le_of_lt ((Int.lt_add_one_iff).mpr (Int.le_refl r))
  by_cases hnext : D + 1 < (if bs then 366 else 365)
  · have harg : r + 1 - yearStart (Int.ofNat z) = D + 1 := by
      rw [hr_eq]
      have hre : yearStart (Int.ofNat z) + D + 1 =
          (D + 1) + yearStart (Int.ofNat z) := by
        simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
      rw [hre, Int.add_sub_cancel]
    have hlo1 : yearStart (Int.ofNat z) ≤ r + 1 :=
      Int.le_trans hzlo hr1_le
    have hhi1 : r + 1 < yearStart (Int.ofNat (z + 1)) := by
      rw [hlen]
      have h1 : yearStart (Int.ofNat z) + (D + 1) <
          yearStart (Int.ofNat z) + (if bs then 366 else 365) :=
        Int.add_lt_add_left hnext (yearStart (Int.ofNat z))
      have h2 : r + 1 = yearStart (Int.ofNat z) + (D + 1) := by
        rw [hr_eq]
        simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
      rw [h2, Int.add_comm (if bs then (366 : Int) else 365)
        (yearStart (Int.ofNat z))]
      exact h1
    have hy1 : yearOfEra (r + 1) = Int.ofNat z :=
      yearOfEra_of_bounds hzlt hlo1 hhi1 hr1pos hr1lt
    have hce1 := civilEra_eq_local (r + 1) z hzlt hy1
    rw [hce, hce1, harg]
    exact localDate_next_within z D hD0 hDlt hnext
  · have hle : D + 1 ≤ (if bs then 366 else 365) :=
      Int.add_one_le_iff.mpr hDlt
    have hge : (if bs then 366 else 365) ≤ D + 1 :=
      Int.le_of_not_gt hnext
    have hDend : D + 1 = (if bs then 366 else 365) :=
      Int.le_antisymm hle hge
    have hr1_eq : r + 1 = yearStart (Int.ofNat (z + 1)) := by
      rw [hlen, hr_eq]
      have h : yearStart (Int.ofNat z) + D + 1 =
          yearStart (Int.ofNat z) + (D + 1) := by
        simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
      rw [h, hDend]
      have hbs : (if bs = true then (366 : Int) else 365) =
          (if leap (Int.ofNat (z + 1)) = true then (366 : Int) else 365) := rfl
      rw [hbs]
      exact Int.add_comm _ _
    have hzlt399 : z < 399 := by
      by_cases h399 : z = 399
      · exfalso
        have h400 : yearStart (Int.ofNat (z + 1)) = 146097 := by
          rw [h399]
          exact yearStart_400
        rw [h400] at hr1_eq
        have hcontr : r + 1 < 146097 := hr1lt
        rw [hr1_eq] at hcontr
        exact (Int.lt_irrefl 146097) hcontr
      · have hle399 : z ≤ 399 := Nat.le_of_lt_succ hzlt
        have : z < 399 := by
          by_cases h : z < 399
          · exact h
          · have hzge : 399 ≤ z := Nat.le_of_not_gt h
            exact absurd (Nat.le_antisymm hle399 hzge) h399
        exact this
    have hznextlt : z + 1 < 400 := by
      have := Nat.succ_lt_succ hzlt399
      simpa using this
    have hy1 : yearOfEra (r + 1) = Int.ofNat (z + 1) := by
      apply yearOfEra_of_bounds hznextlt
      · rw [hr1_eq]
        exact Int.le_refl _
      · have hstep := yearStart_lt_succ (z + 1) hznextlt
        rw [hr1_eq]
        exact hstep
      · exact hr1pos
      · exact hr1lt
    have harg : r + 1 - yearStart (Int.ofNat (z + 1)) = 0 := by
      rw [hr1_eq]
      exact Int.sub_self _
    have hce1 := civilEra_eq_local (r + 1) (z + 1) hznextlt hy1
    rw [hce, hce1, harg]
    exact localDate_next_end z D hD0 hDlt hDend

private theorem civilEra_last :
    nextDay (civilEra 146096) = shiftDate 1 (civilEra 0) := by
  decide

private theorem civilEra_valid (r : Int) (hr0 : 0 ≤ r) (hrlt : r < 146097) :
    1 ≤ (civilEra r).month ∧ (civilEra r).month ≤ 12 ∧
      1 ≤ (civilEra r).day ∧
      (civilEra r).day ≤ monthLength (civilEra r).year (civilEra r).month := by
  have hdata := yearData r hr0 hrlt
  dsimp only at hdata
  rcases hdata with ⟨hyEq, hzlt, hzlo, hzhi⟩
  let z : Nat := (yearOfEra r).toNat
  let b : Bool := leap (Int.ofNat (z + 1))
  let D : Int := r - yearStart (Int.ofNat z)
  have hstep := yearCheck_step z hzlt
  have hlen : yearStart (Int.ofNat (z + 1)) - yearStart (Int.ofNat z) =
      (if b then (366 : Int) else 365) := by
    dsimp only [b]
    rw [hstep]
    have hbC := leapC_eq_leap (Int.ofNat (z + 1))
    by_cases hb : leap (Int.ofNat (z + 1)) = true
    · have hbC' : leapC (Int.ofNat (z + 1)) = true := by
        rw [hbC]
        exact hb
      have h1 : (if leapC (Int.ofNat (z + 1)) then (1 : Int) else 0) = 1 :=
        ite_eq_left hbC'
      have h2 : (if leap (Int.ofNat (z + 1)) then (366 : Int) else 365) = 366 :=
        ite_eq_left hb
      rw [h1, h2]
      decide
    · have hbC' : ¬ leapC (Int.ofNat (z + 1)) = true := by
        intro hc
        apply hb
        rw [← hbC]
        exact hc
      have h1 : (if leapC (Int.ofNat (z + 1)) then (1 : Int) else 0) = 0 :=
        ite_eq_right hbC'
      have h2 : (if leap (Int.ofNat (z + 1)) then (366 : Int) else 365) = 365 :=
        ite_eq_right hb
      rw [h1, h2]
      decide
  have hD0 : 0 ≤ D := Int.sub_nonneg.mpr hzlo
  have hnext : yearStart (Int.ofNat (z + 1)) =
      (if b then (366 : Int) else 365) + yearStart (Int.ofNat z) := by
    rw [← hlen]
    exact (Int.sub_add_cancel _ _).symm
  have hDlt : D < (if b then 366 else 365) := by
    have hD_eq : D + yearStart (Int.ofNat z) = r := by
      dsimp only [D]
      exact Int.sub_add_cancel r (yearStart (Int.ofNat z))
    have h := hzhi
    rw [hnext] at h
    rw [← hD_eq] at h
    rw [Int.add_comm D (yearStart (Int.ofNat z)),
      Int.add_comm (if b then (366 : Int) else 365) (yearStart (Int.ofNat z))] at h
    exact (Int.add_lt_add_iff_left (yearStart (Int.ofNat z))).mp h
  have hce := civilEra_eq_local r z hzlt hyEq
  have hP := monthP_local b D hD0 hDlt
  dsimp only at hP
  rcases hP with ⟨hm1, hm12, hd1, hd4, _⟩
  dsimp only [D, b, z] at hce hm1 hm12 hd1 hd4
  rw [hce]
  dsimp only [localDate]
  refine ⟨hm1, hm12, hd1, ?_⟩
  have hml := monthLength_eq_monthLen z 0 (monthOfInt D)
  dsimp only [b, z] at hml
  simp only [Int.mul_zero, Int.add_zero] at hml
  rw [hml]
  exact hd4

theorem civil_epoch : civil 0 = ⟨1970, 1, 1⟩ := by decide

private theorem shiftDate_add (a b : Int) (d : Date) :
    shiftDate a (shiftDate b d) = shiftDate (a + b) d := by
  rcases d with ⟨year, month, day⟩
  unfold shiftDate
  simp only [Date.mk.injEq]
  constructor
  · rw [Int.mul_add]
    simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
  · constructor <;> trivial

private theorem divmod_succ_lt (x q r b : Int) (hb : 0 < b)
    (hx : b * q + r = x) (hr0 : 0 ≤ r) (hrnext : r + 1 < b) :
    (x + 1) / b = q ∧ (x + 1) % b = r + 1 := by
  have hr1nonneg : 0 ≤ r + 1 := by
    have := Int.add_le_add hr0 (by decide : (0 : Int) ≤ 1)
    simpa using this
  have hx1 : x + 1 = (r + 1) + b * q := by
    rw [← hx]
    simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
  constructor
  · rw [hx1]
    rw [Int.add_mul_ediv_left (r + 1) (b := b) q (Int.ne_of_gt hb)]
    have h0 : (r + 1) / b = 0 := Int.ediv_eq_zero_of_lt hr1nonneg hrnext
    rw [h0]
    simp only [Int.zero_add]
  · rw [hx1, Int.add_mul_emod_self_left (r + 1) b q]
    exact Int.emod_eq_of_lt hr1nonneg hrnext

private theorem divmod_succ_eq (x q r b : Int) (hb : 0 < b)
    (hx : b * q + r = x) (hr : r + 1 = b) :
    (x + 1) / b = q + 1 ∧ (x + 1) % b = 0 := by
  have hx1 : x + 1 = (q + 1) * b := by
    rw [← hx, Int.add_assoc, hr]
    rw [Int.add_mul, Int.one_mul, Int.mul_comm q b]
  constructor
  · exact Int.ediv_eq_of_eq_mul_left (Int.ne_of_gt hb) hx1
  · rw [hx1, Int.mul_comm (q + 1) b]
    exact Int.mul_emod_right b (q + 1)

/-- The formula follows the calendar day by day, so with `civil_epoch` it is
    right for every day before and after 1970. -/
theorem civil_next (days : Int) : civil (days + 1) = nextDay (civil days) := by
  let x := days + 719468
  let q := x / 146097
  let r := x % 146097
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by decide : (146097 : Int) ≠ 0)
  have hrlt : r < 146097 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 146097)
  have hx : 146097 * q + r = x := Int.mul_ediv_add_emod x 146097
  have hshift : civil days = shiftDate q (civilEra r) := civil_shift days
  have hx1 : days + 1 + 719468 = x + 1 := by
    dsimp only [x]
    simp only [Int.add_comm, Int.add_assoc, Int.add_left_comm]
  have hshift1 : civil (days + 1) =
      shiftDate ((x + 1) / 146097) (civilEra ((x + 1) % 146097)) := by
    have h := civil_shift (days + 1)
    rw [hx1] at h
    exact h
  by_cases hlast : r = 146096
  · have hdivmod := divmod_succ_eq x q r 146097 (by decide) hx (by
      rw [hlast]
      decide)
    rcases hdivmod with ⟨hq1, hr1⟩
    rw [hshift, hshift1, hq1, hr1, hlast, nextDay_shift, civilEra_last]
    rw [shiftDate_add q 1 (civilEra 0)]
  · have hrlt2 : r < 146096 := by
      by_cases h : r < 146096
      · exact h
      · have hge : 146096 ≤ r := Int.le_of_not_gt h
        have hle : r ≤ 146096 := by
          have := Int.le_sub_one_of_lt hrlt
          simpa using this
        exact absurd (Int.le_antisymm hle hge) hlast
    have hrnext : r + 1 < 146097 := by
      have := Int.add_lt_add_right hrlt2 1
      simpa using this
    have hdivmod := divmod_succ_lt x q r 146097 (by decide) hx hr0 hrnext
    rcases hdivmod with ⟨hq1, hr1⟩
    rw [hshift, hshift1, hq1, hr1, ← civilEra_step r hr0 hrlt2, nextDay_shift]

theorem civil_valid (days : Int) :
    1 ≤ (civil days).month ∧ (civil days).month ≤ 12 ∧ 1 ≤ (civil days).day ∧
      (civil days).day ≤ monthLength (civil days).year (civil days).month := by
  let x := days + 719468
  let q := x / 146097
  let r := x % 146097
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by decide : (146097 : Int) ≠ 0)
  have hrlt : r < 146097 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 146097)
  have hshift : civil days = shiftDate q (civilEra r) := civil_shift days
  have hv := civilEra_valid r hr0 hrlt
  rw [hshift]
  dsimp only [shiftDate]
  refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_⟩
  have hml := monthLength_shift (civilEra r).year (civilEra r).month q
  rw [hml]
  exact hv.2.2.2

theorem clock_exact (millis : Int) :
    let (h, m, s, ms) := clock millis
    h * 3600000 + m * 60000 + s * 1000 + ms = millis % 86400000 ∧
      0 ≤ h ∧ h < 24 ∧ 0 ≤ m ∧ m < 60 ∧ 0 ≤ s ∧ s < 60 ∧ 0 ≤ ms ∧ ms < 1000 := by
  dsimp only [clock]
  let rest := millis % 86400000
  let h := rest / 3600000
  let m := rest / 60000 % 60
  let s := rest / 1000 % 60
  let ms := rest % 1000
  have hrest_eq : rest = 1000 * (rest / 1000) + rest % 1000 :=
    (Int.mul_ediv_add_emod rest 1000).symm
  have hrest_nonneg : 0 ≤ rest :=
    Int.emod_nonneg millis (by decide : (86400000 : Int) ≠ 0)
  have hdiv1000 : rest / 1000 = 60 * (rest / 60000) + s := by
    have hdiv : rest / 1000 / 60 = rest / 60000 := by
      let n := rest.toNat
      have hcast : Int.ofNat n = rest := by
        simpa [n] using Int.toNat_of_nonneg hrest_nonneg
      have h1 : Int.ofNat n / 1000 = Int.ofNat (n / 1000) :=
        (Int.natCast_ediv n 1000).symm
      have h2 : Int.ofNat (n / 1000) / 60 = Int.ofNat ((n / 1000) / 60) :=
        (Int.natCast_ediv (n / 1000) 60).symm
      have h3 : Int.ofNat ((n / 1000) / 60) = Int.ofNat (n / 60000) :=
        congrArg Int.ofNat (Nat.div_div_eq_div_mul n 1000 60)
      have h4 : Int.ofNat (n / 60000) = Int.ofNat n / 60000 :=
        Int.natCast_ediv n 60000
      calc
        rest / 1000 / 60
            = (Int.ofNat n / 1000) / 60 := by rw [← hcast]
          _ = Int.ofNat (n / 1000) / 60 := by rw [h1]
          _ = Int.ofNat ((n / 1000) / 60) := by rw [h2]
          _ = Int.ofNat (n / 60000) := h3
          _ = Int.ofNat n / 60000 := h4
          _ = rest / 60000 := by rw [hcast]
    have h := Int.mul_ediv_add_emod (rest / 1000) 60
    rw [hdiv] at h
    exact h.symm
  have hdiv60000 : rest / 60000 = 60 * h + m := by
    have hdiv : rest / 60000 / 60 = h := by
      let n := rest.toNat
      have hcast : Int.ofNat n = rest := by
        simpa [n] using Int.toNat_of_nonneg hrest_nonneg
      have h1 : Int.ofNat n / 60000 = Int.ofNat (n / 60000) :=
        (Int.natCast_ediv n 60000).symm
      have h2 : Int.ofNat (n / 60000) / 60 =
          Int.ofNat ((n / 60000) / 60) :=
        (Int.natCast_ediv (n / 60000) 60).symm
      have h3 : Int.ofNat ((n / 60000) / 60) = Int.ofNat (n / 3600000) :=
        congrArg Int.ofNat (Nat.div_div_eq_div_mul n 60000 60)
      have h4 : Int.ofNat (n / 3600000) = Int.ofNat n / 3600000 :=
        Int.natCast_ediv n 3600000
      calc
        rest / 60000 / 60
            = (Int.ofNat n / 60000) / 60 := by rw [← hcast]
          _ = Int.ofNat (n / 60000) / 60 := by rw [h1]
          _ = Int.ofNat ((n / 60000) / 60) := by rw [h2]
          _ = Int.ofNat (n / 3600000) := h3
          _ = Int.ofNat n / 3600000 := h4
          _ = rest / 3600000 := by rw [hcast]
          _ = h := rfl
    have h := Int.mul_ediv_add_emod (rest / 60000) 60
    rw [hdiv] at h
    exact h.symm
  have hrest_decomp : rest = 60000 * (rest / 60000) + 1000 * s + ms := by
    calc rest = 1000 * (rest / 1000) + ms := hrest_eq
      _ = 1000 * (60 * (rest / 60000) + s) + ms := by rw [hdiv1000]
      _ = 60000 * (rest / 60000) + 1000 * s + ms := by
            rw [Int.mul_add, ← Int.mul_assoc]
            simp only [show (1000 : Int) * 60 = 60000 by decide]
  have hsum : 60000 * (rest / 60000) = 3600000 * h + 60000 * m := by
    rw [hdiv60000, Int.mul_add, ← Int.mul_assoc]
    simp only [show (60000 : Int) * 60 = 3600000 by decide]
  have heq : h * 3600000 + m * 60000 + s * 1000 + ms = rest := by
    rw [hrest_decomp, hsum]
    simp only [Int.mul_comm, Int.add_comm, Int.add_assoc, Int.add_left_comm]
  have hnonneg : 0 ≤ rest := Int.emod_nonneg millis (by decide : (86400000 : Int) ≠ 0)
  have hlt : rest < 86400000 := Int.emod_lt_of_pos millis (by decide : (0 : Int) < 86400000)
  have hh0 : 0 ≤ h := Int.ediv_nonneg hnonneg (by decide : (0 : Int) ≤ 3600000)
  have hhlt : h < 24 := by
    apply (Int.ediv_lt_iff_lt_mul (by decide : (0 : Int) < 3600000)).mpr
    simpa [show (24 : Int) * 3600000 = 86400000 by decide] using hlt
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by decide : (60 : Int) ≠ 0)
  have hmlt : m < 60 := Int.emod_lt_of_pos _ (by decide : (0 : Int) < 60)
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by decide : (60 : Int) ≠ 0)
  have hslt : s < 60 := Int.emod_lt_of_pos _ (by decide : (0 : Int) < 60)
  have hms0 : 0 ≤ ms := Int.emod_nonneg _ (by decide : (1000 : Int) ≠ 0)
  have hmslt : ms < 1000 := Int.emod_lt_of_pos _ (by decide : (0 : Int) < 1000)
  exact ⟨heq, hh0, hhlt, hm0, hmlt, hs0, hslt, hms0, hmslt⟩

end Formal.Proofs.Line
