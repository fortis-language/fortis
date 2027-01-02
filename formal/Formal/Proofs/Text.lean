import Formal.Spec.Text
import Formal.Proofs.Utf8

namespace Formal.Proofs.Text

open Formal.Utf8 Formal.Text Formal.Proofs.Utf8

/-- `needle` stands in `text` at `i`. -/
def At (text needle : Bytes) (i : Nat) : Prop := ∃ a b, text = a ++ needle ++ b ∧ a.length = i

private theorem nat_beq_true (a b : Nat) : (a == b) = true ↔ a = b := by
  have h : (a == b) = Nat.beq a b := rfl
  rw [h, Nat.beq_eq]

private theorem byteAt_nil (i : Nat) : byteAt ([] : List Nat) i = 0 := by
  cases i <;> rfl

private theorem byteAt_of_length_le (xs : List Nat) :
    ∀ i, xs.length ≤ i → byteAt xs i = 0
  | 0, h => by
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [List.length_cons] at h
        exact absurd h (Nat.not_succ_le_zero rest.length)
  | i + 1, h => by
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [List.length_cons] at h
        exact byteAt_of_length_le rest i (Nat.le_of_succ_le_succ h)

private theorem byteAt_take_of_lt (xs : List Nat) :
    ∀ n i, i < n → i < xs.length →
      byteAt (xs.take n) i = byteAt xs i
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi, hix => by
      cases xs with
      | nil => exact absurd hix (Nat.not_lt_zero i)
      | cons x rest =>
        cases i with
        | zero =>
          simp only [List.take_succ_cons]
          rfl
        | succ j =>
          have hj : j < n := Nat.lt_of_succ_lt_succ hi
          have hjx : j < rest.length := Nat.lt_of_succ_lt_succ hix
          simp only [List.take_succ_cons]
          exact byteAt_take_of_lt rest n j hj hjx

private theorem byteAt_drop (xs : List Nat) :
    ∀ k i, byteAt (xs.drop k) i = byteAt xs (k + i)
  | 0, i => by
      rw [List.drop_zero, Nat.zero_add]
  | k + 1, i => by
      cases xs with
      | nil => cases i <;> rfl
      | cons x rest =>
        rw [List.drop_succ_cons]
        have harg : k + 1 + i = (k + i) + 1 := by
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        rw [harg]
        exact byteAt_drop rest k i

private theorem byteAt_append : (a : List Nat) → ∀ b i,
    byteAt (a ++ b) i =
      if i < a.length then byteAt a i else byteAt b (i - a.length)
  | [], b, i => by
      change byteAt b i =
        if i < 0 then byteAt ([] : List Nat) i else byteAt b (i - 0)
      rw [ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
  | x :: xs, b, i => by
      cases i with
      | zero =>
        have hlt : 0 < (x :: xs).length := Nat.succ_pos xs.length
        rw [ite_eq_left hlt]
        rfl
      | succ j =>
        by_cases hj : j < xs.length
        · have hlt : j + 1 < (x :: xs).length := by
            simp only [List.length_cons]
            exact Nat.succ_lt_succ hj
          rw [ite_eq_left hlt]
          change byteAt (xs ++ b) j = byteAt xs j
          rw [byteAt_append xs b j, ite_eq_left hj]
        · have hnot : ¬ j + 1 < (x :: xs).length := by
            intro h
            simp only [List.length_cons] at h
            exact hj (Nat.lt_of_succ_lt_succ h)
          rw [ite_eq_right hnot]
          change byteAt (xs ++ b) j = byteAt b (j + 1 - (x :: xs).length)
          rw [byteAt_append xs b j, ite_eq_right hj]
          rw [List.length_cons, Nat.succ_sub_succ_eq_sub]

private theorem list_eq_of_byteAt (a b : List Nat) (hlen : a.length = b.length)
    (h : ∀ i, byteAt a i = byteAt b i) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [List.length_nil, List.length_cons] at hlen
        exact absurd hlen.symm (Nat.succ_ne_zero ys.length)
  | cons x xs ih =>
      cases b with
      | nil =>
        simp only [List.length_nil, List.length_cons] at hlen
        exact absurd hlen (Nat.succ_ne_zero xs.length)
      | cons y ys =>
        have hxy : x = y := h 0
        subst y
        have hlen' : xs.length = ys.length := Nat.succ.inj hlen
        have htail : ∀ i, byteAt xs i = byteAt ys i := fun i => h (i + 1)
        exact congrArg (List.cons x) (ih ys hlen' htail)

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

private theorem drop_drop_eq {α : Type} (i j : Nat) (l : List α) :
    (l.drop i).drop j = l.drop (i + j) := by
  induction i generalizing l with
  | zero => simp only [List.drop_zero, Nat.zero_add]
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      simp only [List.drop_succ_cons, Nat.add_right_comm]
      exact ih xs

private theorem byteAt_mid_eq (text needle : Bytes) (i : Nat)
    (fits : i + needle.length ≤ text.length)
    (all : ∀ j < needle.length, byteAt text (i + j) = byteAt needle j) :
    (text.drop i).take needle.length = needle := by
  apply list_eq_of_byteAt
  · have hle : needle.length ≤ (text.drop i).length := by
      rw [List.length_drop]
      rw [Nat.add_comm] at fits
      exact Nat.le_sub_of_add_le fits
    rw [List.length_take]
    exact Nat.min_eq_left hle
  · intro j
    have hlen : ((text.drop i).take needle.length).length = needle.length := by
      have hle : needle.length ≤ (text.drop i).length := by
        rw [List.length_drop]
        rw [Nat.add_comm] at fits
        exact Nat.le_sub_of_add_le fits
      rw [List.length_take]
      exact Nat.min_eq_left hle
    by_cases hj : j < needle.length
    · have hjl : j < (text.drop i).length := by
        rw [List.length_drop]
        have hlen2 : needle.length ≤ text.length - i := by
          rw [Nat.add_comm] at fits
          exact Nat.le_sub_of_add_le fits
        exact Nat.lt_of_lt_of_le hj hlen2
      rw [byteAt_take_of_lt (text.drop i) needle.length j hj hjl]
      rw [byteAt_drop text i j]
      exact all j hj
    · have hlej : needle.length ≤ j := Nat.le_of_not_lt hj
      rw [byteAt_of_length_le _ j (by rw [hlen]; exact hlej)]
      rw [byteAt_of_length_le needle j hlej]

private theorem matchesAt_of_At (text needle : Bytes) (i : Nat)
    (fits : i + needle.length ≤ text.length) (at_ : At text needle i) :
    matchesAt text needle i needle.length = true := by
  have _ := fits
  rcases at_ with ⟨a, b, htext, ha⟩
  apply List.all_eq_true.mpr
  intro j hj
  rw [List.mem_range] at hj
  apply (nat_beq_true _ _).mpr
  rw [htext, List.append_assoc, ← ha]
  rw [byteAt_append a (needle ++ b) (a.length + j)]
  have hnot : ¬ a.length + j < a.length := by
    exact Nat.not_lt.mpr (Nat.le_add_right a.length j)
  rw [ite_eq_right hnot]
  have hsub : a.length + j - a.length = j := Nat.add_sub_cancel_left a.length j
  rw [hsub, byteAt_append needle b j, ite_eq_left hj]

theorem matchesAt_iff (text needle : Bytes) (i : Nat) (fits : i + needle.length ≤ text.length) :
    matchesAt text needle i needle.length = true ↔ At text needle i := by
  constructor
  · intro hm
    have hall := List.all_eq_true.mp hm
    have all : ∀ j < needle.length, byteAt text (i + j) = byteAt needle j := by
      intro j hj
      have hmem : j ∈ List.range needle.length := List.mem_range.mpr hj
      exact (nat_beq_true _ _).mp (hall j hmem)
    have hmid := byteAt_mid_eq text needle i fits all
    refine ⟨text.take i, (text.drop i).drop needle.length, ?_, ?_⟩
    · have hdrop : text.drop i =
          (text.drop i).take needle.length ++
            (text.drop i).drop needle.length :=
        (List.take_append_drop needle.length (text.drop i)).symm
      have hstep1 := congrArg (fun x => text.take i ++ x) hdrop
      have hstep2 : text.take i ++
          ((text.drop i).take needle.length ++
            (text.drop i).drop needle.length) =
          text.take i ++ (needle ++ (text.drop i).drop needle.length) := by
        rw [hmid]
      calc text = text.take i ++ text.drop i :=
            (List.take_append_drop i text).symm
        _ = text.take i ++ ((text.drop i).take needle.length ++
              (text.drop i).drop needle.length) := hstep1
        _ = text.take i ++ (needle ++ (text.drop i).drop needle.length) := hstep2
        _ = text.take i ++ needle ++ (text.drop i).drop needle.length := by
              rw [List.append_assoc]
    · have hi_le : i ≤ text.length := by
        exact Nat.le_trans (Nat.le_add_right i needle.length) fits
      rw [List.length_take]
      exact Nat.min_eq_left hi_le
  · intro at_
    exact matchesAt_of_At text needle i fits at_

private theorem find_range' (f : Nat → Bool) :
    ∀ (s n k : Nat),
      (List.range' s n).find? f = some k ↔
        s ≤ k ∧ k < s + n ∧ f k = true ∧
          ∀ j, s ≤ j → j < k → f j = false
  | s, 0, k => by
      rw [List.range'_zero, List.find?_nil]
      constructor
      · intro h
        cases h
      · rintro ⟨hs, hlt, _, _⟩
        have hlt' : k < s := by simpa using hlt
        exact absurd (Nat.lt_of_le_of_lt hs hlt') (Nat.lt_irrefl s)
  | s, n + 1, k => by
      rw [List.range'_succ, List.find?_cons_eq_some]
      have hsn : s + (n + 1) = (s + 1) + n := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      constructor
      · rintro (⟨hfs, rfl⟩ | ⟨hnot, hrest⟩)
        · refine ⟨Nat.le_refl s, ?_, hfs, ?_⟩
          · rw [hsn]
            exact Nat.lt_of_le_of_lt (Nat.le_add_right s n)
              (Nat.add_lt_add_right (Nat.lt_succ_self s) n)
          · intro j hsj hjk
            exact absurd (Nat.lt_of_le_of_lt hsj hjk) (Nat.lt_irrefl s)
        · have hfs0 : f s = false := by
            cases h : f s with
            | false => rfl
            | true =>
              rw [h] at hnot
              exact Bool.noConfusion hnot
          have ih := (find_range' f (s + 1) n k).mp hrest
          rcases ih with ⟨hle, hlt, hfk, hearly⟩
          refine ⟨?_, ?_, hfk, ?_⟩
          · exact Nat.le_trans (Nat.le_succ s) hle
          · rw [hsn]
            exact hlt
          · intro j hsj hjk
            by_cases hjs : j = s
            · subst hjs
              exact hfs0
            · have hltjs : s < j := by
                exact Nat.lt_of_le_of_ne hsj (fun h => hjs h.symm)
              exact hearly j (Nat.succ_le_of_lt hltjs) hjk
      · rintro ⟨hsle, hlt, hfk, hearly⟩
        by_cases hks : k = s
        · left
          subst hks
          exact ⟨hfk, rfl⟩
        · right
          have hsk : s < k := by
            exact Nat.lt_of_le_of_ne hsle (fun h => hks h.symm)
          have hfs0 : f s = false :=
            hearly s (Nat.le_refl s) hsk
          have hnot : (!f s) = true := by
            rw [hfs0]
            rfl
          refine ⟨hnot, ?_⟩
          have hlt' : k < (s + 1) + n := by
            rw [← hsn]
            exact hlt
          exact (find_range' f (s + 1) n k).mpr
            ⟨Nat.succ_le_of_lt hsk, hlt', hfk, fun j hj hjk =>
              hearly j (Nat.le_trans (Nat.le_succ s) hj) hjk⟩

private theorem mem_range_zero (n i : Nat) :
    i ∈ List.range' 0 n ↔ i < n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨k, hk, hik⟩
    have : i = k := by simpa using hik
    rwa [this]
  · intro hi
    exact ⟨i, hi, by simp⟩

private theorem fits_of_At (text needle : Bytes) (i : Nat) (at_ : At text needle i) :
    i + needle.length ≤ text.length := by
  rcases at_ with ⟨a, b, htext, ha⟩
  have hlenb : (a ++ needle ++ b).length =
      (a ++ needle).length + b.length := by
    change ((a ++ needle) ++ b).length = (a ++ needle).length + b.length
    exact List.length_append
  have hpref : (a ++ needle).length ≤ (a ++ needle ++ b).length := by
    rw [hlenb]
    exact Nat.le_add_right _ _
  have hpref2 : (a ++ needle).length = a.length + needle.length :=
    List.length_append
  rw [htext, ← ha, ← hpref2]
  exact hpref

private theorem of_lt_stopOf (text needle : Bytes) (i : Nat)
    (h : i < stopOf text needle) : i + needle.length ≤ text.length := by
  unfold stopOf at h
  have hlt : i + needle.length < text.length + 1 :=
    (Nat.lt_sub_iff_add_lt).mp h
  exact Nat.le_of_lt_succ hlt

private theorem find_eq_range (text needle : Bytes) (hne : needle.length ≠ 0) :
    find text needle =
      (List.range' 0 (stopOf text needle)).find?
        (fun i => matchesAt text needle i needle.length) := by
  unfold find locate
  rw [ite_eq_right hne, Nat.sub_zero]

private theorem find_empty (text needle : Bytes) (hne : needle.length = 0) :
    find text needle = some 0 := by
  unfold find locate
  rw [ite_eq_left hne]

private theorem At_empty_zero (text needle : Bytes) (hne : needle.length = 0) :
    At text needle 0 := by
  have hnil : needle = [] := List.eq_nil_of_length_eq_zero hne
  refine ⟨[], text, ?_, rfl⟩
  rw [hnil]
  rfl

/-- `find` answers the first place, and nothing when there is none. -/
theorem find_some_iff (text needle : Bytes) (i : Nat) :
    find text needle = some i ↔ At text needle i ∧ ∀ j, j < i → ¬ At text needle j := by
  by_cases hne : needle.length = 0
  · rw [find_empty text needle hne]
    constructor
    · intro h
      have hi : 0 = i := Option.some.inj h
      subst hi
      refine ⟨At_empty_zero text needle hne, ?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    · rintro ⟨_, noearlier⟩
      have hi : i = 0 := by
        by_cases h0 : i = 0
        · exact h0
        · have hpos : 0 < i := Nat.pos_of_ne_zero h0
          exact absurd (At_empty_zero text needle hne) (noearlier 0 hpos)
      subst hi
      rfl
  · rw [find_eq_range text needle hne]
    let p : Nat → Bool := fun k => matchesAt text needle k needle.length
    have hrange := find_range' p 0 (stopOf text needle) i
    constructor
    · intro h
      have hh := hrange.mp h
      rcases hh with ⟨_, hilt, hp, hearly⟩
      have hilt' : i < stopOf text needle := by simpa only [Nat.zero_add] using hilt
      have fits_i := of_lt_stopOf text needle i hilt'
      refine ⟨(matchesAt_iff text needle i fits_i).mp hp, ?_⟩
      intro j hj atj
      have fits_j : j + needle.length ≤ text.length := by
        have hle : j + needle.length ≤ i + needle.length :=
          Nat.add_le_add_right (Nat.le_of_lt hj) needle.length
        exact Nat.le_trans hle fits_i
      have hpj : p j = true := (matchesAt_iff text needle j fits_j).mpr atj
      have hfalse : p j = false := hearly j (Nat.zero_le j) hj
      rw [hpj] at hfalse
      exact Bool.noConfusion hfalse
    · rintro ⟨at_i, noearlier⟩
      have fits_i := fits_of_At text needle i at_i
      have hi_lt : i < stopOf text needle := by
        unfold stopOf
        rw [Nat.lt_sub_iff_add_lt]
        exact (Nat.lt_succ_iff).mpr fits_i
      have hp_i : p i = true := (matchesAt_iff text needle i fits_i).mpr at_i
      have hearly : ∀ j, 0 ≤ j → j < i → p j = false := by
        intro j _ hj
        cases hb : p j with
        | false => rfl
        | true =>
          have fits_j : j + needle.length ≤ text.length := by
            have hle : j + needle.length ≤ i + needle.length :=
              Nat.add_le_add_right (Nat.le_of_lt hj) needle.length
            exact Nat.le_trans hle fits_i
          have atj := (matchesAt_iff text needle j fits_j).mp hb
          exact absurd atj (noearlier j hj)
      exact hrange.mpr
        ⟨Nat.zero_le i, by simpa only [Nat.zero_add] using hi_lt, hp_i, hearly⟩

theorem find_none_iff (text needle : Bytes) :
    find text needle = none ↔ ∀ i, ¬ At text needle i := by
  by_cases hne : needle.length = 0
  · rw [find_empty text needle hne]
    constructor
    · intro h
      cases h
    · intro h
      exact absurd (At_empty_zero text needle hne) (h 0)
  · rw [find_eq_range text needle hne, List.find?_eq_none]
    constructor
    · intro h i at_i
      have fits_i := fits_of_At text needle i at_i
      have hi_lt : i < stopOf text needle := by
        unfold stopOf
        rw [Nat.lt_sub_iff_add_lt]
        exact (Nat.lt_succ_iff).mpr fits_i
      have hmem : i ∈ List.range' 0 (stopOf text needle) :=
        (mem_range_zero _ _).mpr hi_lt
      have hpi : matchesAt text needle i needle.length = true :=
        (matchesAt_iff text needle i fits_i).mpr at_i
      exact h i hmem hpi
    · intro h x hmem hpx
      have hxlt : x < stopOf text needle := (mem_range_zero _ _).mp hmem
      have fits_x := of_lt_stopOf text needle x hxlt
      have atx := (matchesAt_iff text needle x fits_x).mp hpx
      exact h x atx

theorem startsWith_iff (text pre : Bytes) :
    startsWith text pre = true ↔ ∃ rest, text = pre ++ rest := by
  unfold startsWith
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hlen_b, hm⟩
    have hlen : pre.length ≤ text.length := of_decide_eq_true hlen_b
    have fits : 0 + pre.length ≤ text.length := by simpa using hlen
    rcases (matchesAt_iff text pre 0 fits).mp hm with ⟨a, b, htext, ha⟩
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
    subst ha0
    refine ⟨b, ?_⟩
    simpa only [List.nil_append] using htext
  · rintro ⟨rest, htext⟩
    have hlen : pre.length ≤ text.length := by
      rw [htext]
      change pre.length ≤ (pre ++ rest).length
      rw [List.length_append]
      exact Nat.le_add_right _ _
    have hm : matchesAt text pre 0 pre.length = true := by
      apply (matchesAt_iff text pre 0 (by simpa using hlen)).mpr
      refine ⟨[], rest, ?_, rfl⟩
      simpa only [List.nil_append] using htext
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true_iff.mpr hlen, hm⟩

theorem endsWith_iff (text post : Bytes) :
    endsWith text post = true ↔ ∃ rest, text = rest ++ post := by
  unfold endsWith
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hlen_b, hm⟩
    have hlen : post.length ≤ text.length := of_decide_eq_true hlen_b
    have hfits : (text.length - post.length) + post.length ≤ text.length := by
      rw [Nat.sub_add_cancel hlen]
      exact Nat.le_refl _
    rcases (matchesAt_iff text post (text.length - post.length) hfits).mp hm with
      ⟨a, b, htext, ha⟩
    have hLeq : text.length =
        (a.length + post.length) + b.length := by
      have hl : text.length = (a ++ post ++ b).length := congrArg List.length htext
      have hlb : (a ++ post ++ b).length =
          (a ++ post).length + b.length := by
        change ((a ++ post) ++ b).length = (a ++ post).length + b.length
        exact List.length_append
      have hla : (a ++ post).length = a.length + post.length :=
        List.length_append
      rw [hl, hlb, hla]
    have hLeq' : text.length = text.length + b.length := by
      rw [ha] at hLeq
      rw [Nat.sub_add_cancel hlen] at hLeq
      exact hLeq
    have hzero_len : b.length = 0 := by
      have h0 : text.length + 0 = text.length + b.length := by
        rw [Nat.add_zero]
        exact hLeq'
      exact (Nat.add_left_cancel h0).symm
    have hb : b = [] := List.eq_nil_of_length_eq_zero hzero_len
    subst hb
    refine ⟨a, ?_⟩
    have htext' : text = a ++ post ++ [] := htext
    rw [List.append_nil] at htext'
    exact htext'
  · rintro ⟨rest, htext⟩
    have hlen : post.length ≤ text.length := by
      rw [htext]
      have hl : (rest ++ post).length = rest.length + post.length :=
        List.length_append
      rw [hl]
      exact Nat.le_add_left _ _
    have hfits : (text.length - post.length) + post.length ≤ text.length := by
      rw [Nat.sub_add_cancel hlen]
      exact Nat.le_refl _
    have hk : rest.length = text.length - post.length := by
      have hl : text.length = rest.length + post.length := by
        rw [htext, List.length_append]
      rw [hl, Nat.add_sub_cancel]
    have hm : matchesAt text post (text.length - post.length) post.length = true := by
      apply (matchesAt_iff text post (text.length - post.length) hfits).mpr
      refine ⟨rest, [], ?_, hk⟩
      rw [List.append_nil]
      exact htext
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true_iff.mpr hlen, hm⟩

private theorem and4_true (a b c d : Bool) :
    (((a && b) && c) && d) = true ↔
      (((a = true ∧ b = true) ∧ c = true) ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

private theorem byteAt_zero_of_head (l : List Nat) (x : Nat) (h : l.head? = some x) :
    byteAt l 0 = x := by
  cases l with
  | nil => cases h
  | cons y ys =>
    change y = x
    exact Option.some.inj h

private theorem boundary_true_iff (text : Bytes) (at_ : Nat) :
    boundary text at_ = true ↔
      at_ = text.length ∨ continuation (byteAt text at_) = false := by
  unfold boundary
  constructor
  · intro h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl ((nat_beq_true _ _).mp h)
    · right
      cases hc : continuation (byteAt text at_) with
      | false => rfl
      | true =>
        rw [hc] at h
        exact Bool.noConfusion h
  · intro h
    rw [Bool.or_eq_true]
    rcases h with h | h
    · left
      exact (nat_beq_true _ _).mpr h
    · right
      rw [h]
      rfl

private theorem boundary_iff_take (text : Bytes) (valid : Valid text) (at_ : Nat)
    (hle : at_ ≤ text.length) :
    boundary text at_ = true ↔ Valid (text.take at_) := by
  constructor
  · intro hb
    rw [boundary_true_iff] at hb
    rcases hb with hlen | hcont
    · subst hlen
      rw [List.take_length]
      exact valid
    · by_cases hlt : at_ < text.length
      · have hdec : Valid (text.take at_ ++ text.drop at_) := by
          rw [List.take_append_drop]
          exact valid
        have hbound : ∀ x, (text.drop at_).head? = some x → continuation x = false := by
          intro x hx
          have hxval : x = byteAt text at_ := by
            have h1 : byteAt (text.drop at_) 0 = x := byteAt_zero_of_head _ x hx
            have h2 : byteAt (text.drop at_) 0 = byteAt text at_ := by
              have hd := byteAt_drop text at_ 0
              rw [Nat.add_zero] at hd
              exact hd
            exact h1.symm.trans h2
          rw [hxval]
          exact hcont
        exact (valid_cut (text.take at_) (text.drop at_) hdec hbound).1
      · have heq : at_ = text.length :=
          Nat.le_antisymm hle (Nat.le_of_not_gt hlt)
        subst heq
        rw [List.take_length]
        exact valid
  · intro vtake
    rw [boundary_true_iff]
    by_cases hlen : at_ = text.length
    · exact Or.inl hlen
    · right
      have hlt : at_ < text.length := by
        by_cases h : at_ < text.length
        · exact h
        · have hge : text.length ≤ at_ := Nat.le_of_not_gt h
          exact absurd (Nat.le_antisymm hle hge) hlen
      have hdrop : Valid (text.drop at_) := by
        apply valid_suffix (text.take at_) (text.drop at_) vtake
        rw [List.take_append_drop]
        exact valid
      have hnonempty : text.drop at_ ≠ [] := by
        intro hnil
        have hlen_drop : (text.drop at_).length = text.length - at_ :=
          List.length_drop
        rw [hnil, List.length_nil] at hlen_drop
        have hpos : 0 < text.length - at_ := Nat.sub_pos_of_lt hlt
        rw [← hlen_drop] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
      obtain ⟨y, hy, hycont⟩ := valid_head (text.drop at_) hdrop hnonempty
      have hyval : y = byteAt text at_ := by
        have h1 : byteAt (text.drop at_) 0 = y := byteAt_zero_of_head _ y hy
        have h2 : byteAt (text.drop at_) 0 = byteAt text at_ := by
          have hd := byteAt_drop text at_ 0
          rw [Nat.add_zero] at hd
          exact hd
        exact h1.symm.trans h2
      rw [← hyval]
      exact hycont

private theorem take_cut (text : Bytes) (start stop : Nat)
    (hstart : start ≤ text.length) (hst : start ≤ stop) :
    text.take stop = text.take start ++ cut text start stop := by
  have l1len : (text.take start).length = start := by
    rw [List.length_take]
    exact Nat.min_eq_left hstart
  have hl : text = text.take start ++ text.drop start :=
    (List.take_append_drop start text).symm
  have htake : text.take stop =
      (text.take start ++ text.drop start).take stop :=
    congrArg (fun x => x.take stop) hl
  have htake1 : (text.take start).take stop = text.take start := by
    apply List.take_of_length_le
    rw [l1len]
    exact hst
  calc text.take stop =
      (text.take start ++ text.drop start).take stop := htake
    _ = (text.take start).take stop ++
        (text.drop start).take (stop - (text.take start).length) :=
        take_append_eq stop (text.take start) (text.drop start)
    _ = text.take start ++ (text.drop start).take (stop - start) := by
        rw [htake1, l1len]

/-- `slice` refuses exactly the cuts that would break a character. -/
theorem slice_some_iff (text got : Bytes) (start stop : Nat) (valid : Valid text) :
    slice text start stop = some got ↔
      start ≤ stop ∧ stop ≤ text.length ∧ got = cut text start stop ∧
        Valid (text.take start) ∧ Valid (text.take stop) := by
  let cond : Bool :=
    (((decide (start ≤ stop) && decide (stop ≤ text.length)) &&
      boundary text start) && boundary text stop)
  have hslice : slice text start stop =
      if cond then some (cut text start stop) else none := rfl
  have hcond : cond = true ↔
      start ≤ stop ∧ stop ≤ text.length ∧
        Valid (text.take start) ∧ Valid (text.take stop) := by
    constructor
    · intro h
      dsimp only [cond] at h
      rw [and4_true] at h
      rcases h with ⟨⟨⟨hst, hstop_le⟩, hbstart⟩, hbstop⟩
      have hs : start ≤ stop := of_decide_eq_true hst
      have hle : stop ≤ text.length := of_decide_eq_true hstop_le
      have hstart_le : start ≤ text.length := Nat.le_trans hs hle
      exact ⟨hs, hle,
        (boundary_iff_take text valid start hstart_le).mp hbstart,
        (boundary_iff_take text valid stop hle).mp hbstop⟩
    · rintro ⟨hs, hle, vstart, vstop⟩
      have hstart_le : start ≤ text.length := Nat.le_trans hs hle
      dsimp only [cond]
      rw [and4_true]
      exact ⟨⟨⟨decide_eq_true_iff.mpr hs, decide_eq_true_iff.mpr hle⟩,
        (boundary_iff_take text valid start hstart_le).mpr vstart⟩,
        (boundary_iff_take text valid stop hle).mpr vstop⟩
  rw [hslice]
  by_cases hc : cond = true
  · rw [ite_eq_left hc]
    constructor
    · intro h
      have hgot : cut text start stop = got := Option.some.inj h
      rcases hcond.mp hc with ⟨hs, hle, vs, vt⟩
      exact ⟨hs, hle, hgot.symm, vs, vt⟩
    · rintro ⟨hs, hle, hgot, vs, vt⟩
      have hp := hcond.mpr ⟨hs, hle, vs, vt⟩
      have hgot' : cut text start stop = got := hgot.symm
      rw [hgot']
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · rintro ⟨hs, hle, _, vs, vt⟩
      exact absurd (hcond.mpr ⟨hs, hle, vs, vt⟩) hc

theorem slice_valid (text got : Bytes) (start stop : Nat) (valid : Valid text)
    (cuts : slice text start stop = some got) : Valid got := by
  rcases (slice_some_iff text got start stop valid).mp cuts with
    ⟨hst, hle, hgot, vstart, vstop⟩
  have hstart_le : start ≤ text.length := Nat.le_trans hst hle
  have htake := take_cut text start stop hstart_le hst
  have vappend : Valid (text.take start ++ cut text start stop) := by
    rw [← htake]
    exact vstop
  have vcut : Valid (cut text start stop) :=
    valid_suffix (text.take start) (cut text start stop) vstart vappend
  rw [hgot]
  exact vcut

private theorem take_prefix (a b : Bytes) : (a ++ b).take a.length = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change (x :: (xs ++ b)).take (xs.length + 1) = x :: xs
      rw [List.take_succ_cons]
      exact congrArg (List.cons x) ih

private theorem drop_prefix (a b : Bytes) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change (x :: (xs ++ b)).drop (xs.length + 1) = b
      rw [List.drop_succ_cons]
      exact ih

private theorem cut_take_end (text : Bytes) (start : Nat) (h : start ≤ text.length) :
    cut text start text.length = text.drop start := by
  unfold cut
  apply List.take_of_length_le
  rw [List.length_drop]
  exact Nat.le_refl _

private theorem cut_zero (text : Bytes) (stop : Nat) :
    cut text 0 stop = text.take stop := by
  unfold cut
  rw [List.drop_zero, Nat.sub_zero]

theorem stripPrefix_iff (text pre got : Bytes) (valid : Valid text) (valid' : Valid pre) :
    stripPrefix text pre = some got ↔ text = pre ++ got := by
  unfold stripPrefix
  by_cases hsw : startsWith text pre = true
  · rw [ite_eq_left hsw]
    rcases (startsWith_iff text pre).mp hsw with ⟨rest, htext⟩
    have hlenpre : pre.length ≤ text.length := by
      rw [htext]
      have hL : (pre ++ rest).length = pre.length + rest.length := List.length_append
      rw [hL]
      exact Nat.le_add_right _ _
    constructor
    · intro hs
      rcases (slice_some_iff text got pre.length text.length valid).mp hs with
        ⟨_, _, hgot, _, _⟩
      have hcut : cut text pre.length text.length = rest := by
        rw [cut_take_end text pre.length hlenpre]
        rw [htext]
        exact drop_prefix pre rest
      rw [hgot, hcut, htext]
    · intro htextgot
      apply (slice_some_iff text got pre.length text.length valid).mpr
      refine ⟨hlenpre, Nat.le_refl _, ?_, ?_, ?_⟩
      · have hcut : cut text pre.length text.length = got := by
          rw [cut_take_end text pre.length hlenpre]
          rw [htextgot]
          exact drop_prefix pre got
        exact hcut.symm
      · have htake : text.take pre.length = pre := by
          rw [htextgot]
          exact take_prefix pre got
        rw [htake]
        exact valid'
      · rw [List.take_length]
        exact valid
  · have hnf : ¬ startsWith text pre = true := hsw
    rw [ite_eq_right hnf]
    constructor
    · intro h
      cases h
    · intro htextgot
      have hsw' : startsWith text pre = true :=
        (startsWith_iff text pre).mpr ⟨got, htextgot⟩
      exact absurd hsw' hnf

theorem stripSuffix_iff (text post got : Bytes) (valid : Valid text) (valid' : Valid post) :
    stripSuffix text post = some got ↔ text = got ++ post := by
  unfold stripSuffix
  by_cases hew : endsWith text post = true
  · rw [ite_eq_left hew]
    rcases (endsWith_iff text post).mp hew with ⟨rest, htext⟩
    have hstop_le : text.length - post.length ≤ text.length := by
      rw [htext, List.length_append, Nat.add_sub_cancel]
      exact Nat.le_add_right _ _
    constructor
    · intro hs
      rcases (slice_some_iff text got 0 (text.length - post.length) valid).mp hs with
        ⟨_, _, hgot, _, _⟩
      have hstop : text.length - post.length = rest.length := by
        rw [htext, List.length_append, Nat.add_sub_cancel]
      have hcut : cut text 0 (text.length - post.length) = rest := by
        rw [cut_zero, hstop]
        rw [htext]
        exact take_prefix rest post
      rw [hgot, hcut, htext]
    · intro htextgot
      have hstop : text.length - post.length = got.length := by
        rw [htextgot, List.length_append, Nat.add_sub_cancel]
      apply (slice_some_iff text got 0 (text.length - post.length) valid).mpr
      refine ⟨Nat.zero_le _, hstop_le, ?_, ?_, ?_⟩
      · have hcut : cut text 0 (text.length - post.length) = got := by
          rw [cut_zero, hstop]
          rw [htextgot]
          exact take_prefix got post
        exact hcut.symm
      · rw [List.take_zero]
        exact valid_nil
      · rw [hstop, htextgot]
        have htake : (got ++ post).take got.length = got := take_prefix got post
        rw [htake]
        by_cases hnil : post = []
        · subst hnil
          rw [List.append_nil] at htextgot
          rw [← htextgot]
          exact valid
        · have htxt' : Valid (got ++ post ++ []) := by
            rw [List.append_nil]
            rw [← htextgot]
            exact valid
          exact (valid_around got post [] htxt' valid' hnil).1
  · have hnf : ¬ endsWith text post = true := hew
    rw [ite_eq_right hnf]
    constructor
    · intro h
      cases h
    · intro htextgot
      have hew' : endsWith text post = true :=
        (endsWith_iff text post).mpr ⟨got, htextgot⟩
      exact absurd hew' hnf

private theorem mem_range_from (s n x : Nat) :
    x ∈ List.range' s n ↔ s ≤ x ∧ x < s + n := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Nat.one_mul]
    constructor
    · exact Nat.le_add_right s i
    · exact Nat.add_lt_add_left hi s
  · rintro ⟨hs, hlt⟩
    refine ⟨x - s, ?_, ?_⟩
    · have hsub : x - s < s + n - s := Nat.sub_lt_sub_right hs hlt
      rw [Nat.add_sub_cancel_left] at hsub
      exact hsub
    · rw [Nat.one_mul]
      exact (Nat.add_sub_of_le hs).symm

private theorem mem_range_to (s stop x : Nat) :
    x ∈ List.range' s (stop - s) ↔ s ≤ x ∧ x < stop := by
  rw [mem_range_from]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hs : s ≤ stop := by
      by_cases h : s ≤ stop
      · exact h
      · have hlt : stop < s := Nat.lt_of_not_le h
        have hzero : stop - s = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
        rw [hzero, Nat.add_zero] at h2
        exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl s)
    rwa [Nat.add_sub_of_le hs] at h2
  · rintro ⟨h1, h2⟩
    have hs : s ≤ stop := Nat.le_trans h1 (Nat.le_of_lt h2)
    exact ⟨h1, by rwa [Nat.add_sub_of_le hs]⟩

private theorem locate_some_iff (text needle : Bytes) (from_ k : Nat)
    (hne : needle.length ≠ 0) :
    locate text needle from_ (stopOf text needle) needle.length = some k ↔
      from_ ≤ k ∧ k < stopOf text needle ∧ At text needle k ∧
        ∀ j, from_ ≤ j → j < k → ¬ At text needle j := by
  unfold locate
  rw [ite_eq_right hne]
  let p : Nat → Bool := fun i => matchesAt text needle i needle.length
  have hrange := find_range' p from_ (stopOf text needle - from_) k
  constructor
  · intro h
    rcases hrange.mp h with ⟨hfrom, hkadd, hpk, hearly⟩
    have hklts : k < stopOf text needle := by
      have hle : from_ ≤ stopOf text needle := by
        by_cases hh : from_ ≤ stopOf text needle
        · exact hh
        · have hlt : stopOf text needle < from_ := Nat.lt_of_not_le hh
          have hzero : stopOf text needle - from_ = 0 :=
            Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
          rw [hzero, Nat.add_zero] at hkadd
          exact absurd (Nat.lt_of_le_of_lt hfrom hkadd) (Nat.lt_irrefl from_)
      rwa [Nat.add_sub_of_le hle] at hkadd
    have fitsk := of_lt_stopOf text needle k hklts
    refine ⟨hfrom, hklts, (matchesAt_iff text needle k fitsk).mp hpk, ?_⟩
    intro j hj_from hj_k atj
    have hjlt : j < stopOf text needle := Nat.lt_trans hj_k hklts
    have fitsj := of_lt_stopOf text needle j hjlt
    have hpj : p j = true := (matchesAt_iff text needle j fitsj).mpr atj
    have hfalse : p j = false := hearly j hj_from hj_k
    rw [hpj] at hfalse
    exact Bool.noConfusion hfalse
  · rintro ⟨hfrom, hklts, atk, noearlier⟩
    have hle : from_ ≤ stopOf text needle := Nat.le_trans hfrom (Nat.le_of_lt hklts)
    have hkadd : k < from_ + (stopOf text needle - from_) := by
      rwa [Nat.add_sub_of_le hle]
    have fitsk := of_lt_stopOf text needle k hklts
    have hpk : p k = true := (matchesAt_iff text needle k fitsk).mpr atk
    have hearly : ∀ j, from_ ≤ j → j < k → p j = false := by
      intro j hjfrom hjk
      cases hb : p j with
      | false => rfl
      | true =>
        have hjlt : j < stopOf text needle := Nat.lt_trans hjk hklts
        have fitsj := of_lt_stopOf text needle j hjlt
        have atj := (matchesAt_iff text needle j fitsj).mp hb
        exact absurd atj (noearlier j hjfrom hjk)
    exact hrange.mpr ⟨hfrom, hkadd, hpk, hearly⟩

private theorem locate_none_iff (text needle : Bytes) (from_ : Nat)
    (hne : needle.length ≠ 0) :
    locate text needle from_ (stopOf text needle) needle.length = none ↔
      ∀ i, from_ ≤ i → i < stopOf text needle → ¬ At text needle i := by
  unfold locate
  rw [ite_eq_right hne]
  rw [List.find?_eq_none]
  constructor
  · intro h i hfrom hilt
    intro ati
    have fitsi := of_lt_stopOf text needle i hilt
    have hmem : i ∈ List.range' from_ (stopOf text needle - from_) :=
      (mem_range_to from_ (stopOf text needle) i).mpr ⟨hfrom, hilt⟩
    have hpi : matchesAt text needle i needle.length = true :=
      (matchesAt_iff text needle i fitsi).mpr ati
    exact h i hmem hpi
  · intro h x hmem hpx
    have hfrom_i := (mem_range_to from_ (stopOf text needle) x).mp hmem
    have fitsx := of_lt_stopOf text needle x hfrom_i.2
    have atx := (matchesAt_iff text needle x fitsx).mp hpx
    exact h x hfrom_i.1 hfrom_i.2 atx

private theorem splitFrom_zero (text separator : Bytes) (start : Nat) :
    splitFrom text separator 0 start = [cut text start text.length] := rfl

private theorem splitFrom_succ (text separator : Bytes) (fuel start : Nat) :
    splitFrom text separator (fuel + 1) start =
      match locate text separator start (stopOf text separator) separator.length with
      | some at_ => cut text start at_ ::
          splitFrom text separator fuel (at_ + separator.length)
      | none => [cut text start text.length] := rfl

private theorem splitFrom_nonempty (text separator : Bytes) :
    ∀ fuel start, splitFrom text separator fuel start ≠ []
  | 0, start => by
      rw [splitFrom_zero]
      exact List.cons_ne_nil _ _
  | fuel + 1, start => by
      rw [splitFrom_succ]
      cases locate text separator start (stopOf text separator) separator.length with
      | some at_ => exact List.cons_ne_nil _ _
      | none => exact List.cons_ne_nil _ _

theorem split_nonempty (text separator : Bytes) (some_ : separator ≠ []) :
    split text separator ≠ [] := by
  unfold split
  have hlen : separator.length ≠ 0 := by
    intro h
    exact some_ (List.eq_nil_of_length_eq_zero h)
  rw [ite_eq_right hlen]
  exact splitFrom_nonempty text separator text.length 0

private theorem take_add_drop (l : List Nat) (n m : Nat) :
    l.take (n + m) = l.take n ++ (l.drop n).take m := by
  induction n generalizing l with
  | zero =>
      rw [Nat.zero_add, List.take_zero, List.drop_zero, List.nil_append]
  | succ n ih =>
      cases l with
      | nil => simp only [List.take_nil, List.drop_nil, List.nil_append]
      | cons x xs =>
          have h1 : n + 1 + m = (n + m) + 1 := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [h1, List.take_succ_cons, List.take_succ_cons,
            List.drop_succ_cons, List.cons_append]
          exact congrArg (List.cons x) (ih xs)

private theorem sub_add_sub_eq (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    c - a = (b - a) + (c - b) := by
  have h1 : c - a = ((c - b) + b) - a := by
    rw [Nat.sub_add_cancel hbc]
  have h2 : ((c - b) + b) - a = (c - b) + (b - a) :=
    Nat.add_sub_assoc hab (c - b)
  rw [h1, h2, Nat.add_comm]

private theorem cut_append_cut (text : Bytes) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) :
    cut text a b ++ cut text b c = cut text a c := by
  unfold cut
  have hdrop : (text.drop a).drop (b - a) = text.drop b := by
    rw [drop_drop_eq, Nat.add_sub_of_le hab]
  rw [← hdrop]
  rw [sub_add_sub_eq a b c hab hbc]
  exact (take_add_drop (text.drop a) (b - a) (c - b)).symm

private theorem join_nil (sep : Bytes) : join [] sep = [] := rfl

private theorem join_single (a : Bytes) (sep : Bytes) :
    join [a] sep = a := by
  unfold join
  rw [List.intersperse_singleton, List.flatten_singleton]

private theorem join_cons_cons (a b : Bytes) (rest : List Bytes) (sep : Bytes) :
    join (a :: b :: rest) sep =
      a ++ (sep ++ join (b :: rest) sep) := by
  unfold join
  change (a :: sep :: (b :: rest).intersperse sep).flatten = _
  rw [List.flatten_cons, List.flatten_cons]

private theorem cut_at_eq_sep (text sep : Bytes) (at_ : Nat) (found : At text sep at_) :
    cut text at_ (at_ + sep.length) = sep := by
  rcases found with ⟨a, b, htext, ha⟩
  unfold cut
  rw [htext, List.append_assoc, ← ha]
  rw [drop_prefix, Nat.add_sub_cancel_left, take_prefix]

private theorem splitFrom_join (text sep : Bytes) (hsep : sep ≠ []) :
    ∀ fuel start, start ≤ text.length → text.length - start ≤ fuel →
      join (splitFrom text sep fuel start) sep = cut text start text.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro start _ _
      rw [splitFrom_zero, join_single]
  | succ fuel ih =>
      intro start hle hfuel
      have hne : sep.length ≠ 0 := by
        intro h
        exact hsep (List.eq_nil_of_length_eq_zero h)
      rw [splitFrom_succ]
      cases hloc : locate text sep start (stopOf text sep) sep.length with
      | none => rw [join_single]
      | some at_ =>
          have hspec := (locate_some_iff text sep start at_ hne).mp hloc
          rcases hspec with ⟨hstart_at, _, hat, _⟩
          have hfits := fits_of_At text sep at_ hat
          have hrest_nonempty := splitFrom_nonempty text sep fuel (at_ + sep.length)
          have hrest_cases : ∃ b bs, splitFrom text sep fuel (at_ + sep.length) = b :: bs := by
            cases hrest : splitFrom text sep fuel (at_ + sep.length) with
            | nil => exact absurd hrest hrest_nonempty
            | cons b bs => exact ⟨b, bs, rfl⟩
          rcases hrest_cases with ⟨b, bs, hrest_eq⟩
          dsimp only
          rw [hrest_eq, join_cons_cons]
          have hle' : at_ + sep.length ≤ text.length := hfits
          have hstart'_le : start + 1 ≤ at_ + sep.length := by
            have hposlen : 0 < sep.length := Nat.pos_of_ne_zero hne
            have h1 : 1 ≤ sep.length := Nat.succ_le_of_lt hposlen
            have h2 : at_ + 1 ≤ at_ + sep.length := Nat.add_le_add_left h1 at_
            have h3 : start < at_ + 1 := Nat.lt_of_le_of_lt hstart_at (Nat.lt_succ_self at_)
            exact Nat.le_trans (Nat.succ_le_of_lt h3) h2
          have hfuel' : text.length - (at_ + sep.length) ≤ fuel := by
            have hsub1 : text.length - (at_ + sep.length) ≤ text.length - (start + 1) :=
              Nat.sub_le_sub_left hstart'_le text.length
            have hstart_lt_len : start < text.length := by
              have hposlen : 0 < sep.length := Nat.pos_of_ne_zero hne
              have h1 : 1 ≤ sep.length := Nat.succ_le_of_lt hposlen
              have h2 : at_ + 1 ≤ at_ + sep.length := Nat.add_le_add_left h1 at_
              have h3 : at_ < at_ + sep.length :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self at_) h2
              exact Nat.lt_of_le_of_lt hstart_at (Nat.lt_of_lt_of_le h3 hfits)
            have hpos1 : 1 ≤ text.length - start := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hstart_lt_len)
            have h2 : (text.length - (start + 1)) + 1 = text.length - start := by
              rw [← Nat.sub_sub]
              exact Nat.sub_add_cancel hpos1
            have h3 : text.length - (start + 1) ≤ fuel := by
              rw [← h2] at hfuel
              exact Nat.le_of_succ_le_succ hfuel
            exact Nat.le_trans hsub1 h3
          rw [← hrest_eq]
          rw [ih (at_ + sep.length) hle' hfuel']
          have hcut_at := cut_at_eq_sep text sep at_ hat
          have hsplit1 := cut_append_cut text start at_ (at_ + sep.length)
            hstart_at (Nat.le_add_right at_ sep.length)
          rw [hcut_at] at hsplit1
          have hsplit2 := cut_append_cut text start (at_ + sep.length) text.length
            (Nat.le_trans hstart_at (Nat.le_add_right at_ sep.length)) hle'
          rw [← List.append_assoc, hsplit1, hsplit2]

/-- Nothing is lost: joining the parts gives the text back. -/
theorem join_split (text separator : Bytes) (some_ : separator ≠ []) :
    join (split text separator) separator = text := by
  unfold split
  have hlen : separator.length ≠ 0 := by
    intro h
    exact some_ (List.eq_nil_of_length_eq_zero h)
  rw [ite_eq_right hlen]
  have h := splitFrom_join text separator some_ text.length 0
    (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Nat.le_refl _)
  have hcut : cut text 0 text.length = text := by
    unfold cut
    rw [List.drop_zero, Nat.sub_zero, List.take_length]
  rw [h, hcut]

private theorem cut_append_drop (text : Bytes) (a b : Nat)
    (hab : a ≤ b) (hbl : b ≤ text.length) :
    cut text a b ++ text.drop b = text.drop a := by
  unfold cut
  have h := List.take_append_drop (b - a) (text.drop a)
  rw [drop_drop_eq, Nat.add_sub_of_le hab] at h
  exact h

private theorem At_of_At_cut (text sep part : Bytes) (j a b : Nat)
    (hab : a ≤ b) (hbl : b ≤ text.length)
    (hpart : part = cut text a b) (found : At part sep j) :
    At text sep (a + j) := by
  rcases found with ⟨u, v, hp, hu⟩
  have hpart' : cut text a b = u ++ sep ++ v := hpart.symm.trans hp
  have hdrop : cut text a b ++ text.drop b = text.drop a :=
    cut_append_drop text a b hab hbl
  let v' := v ++ text.drop b
  refine ⟨text.take a ++ u, v', ?_, ?_⟩
  · have hsplit : text = text.take a ++ (cut text a b ++ text.drop b) := by
      rw [hdrop, List.take_append_drop]
    have heq : text = text.take a ++ (u ++ sep ++ (v ++ text.drop b)) := by
      calc text = text.take a ++ (cut text a b ++ text.drop b) := hsplit
        _ = text.take a ++ ((u ++ sep ++ v) ++ text.drop b) := by rw [hpart']
        _ = text.take a ++ (u ++ sep ++ (v ++ text.drop b)) := by
              simp only [List.append_assoc]
    simpa only [v', List.append_assoc] using heq
  · have hlen_take : (text.take a).length = a := by
      rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_trans hab hbl)
    rw [List.length_append, hlen_take, hu]

private theorem find_nil_none (sep : Bytes) (hsep : sep ≠ []) :
    find [] sep = none := by
  apply (find_none_iff [] sep).mpr
  intro i ati
  have hfits := fits_of_At [] sep i ati
  have hlenpos : 0 < sep.length := by
    cases h : sep.length with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero h) hsep
    | succ k => exact Nat.succ_pos k
  have hpos : 0 < i + sep.length :=
    Nat.lt_of_lt_of_le hlenpos (Nat.le_add_left sep.length i)
  exact absurd hfits (Nat.not_le_of_gt hpos)

private theorem sub_fuel_step (n start at_ slen fuel : Nat)
    (hs : start ≤ at_) (hsl : 0 < slen) (hfit : at_ + slen ≤ n)
    (hf : n - start ≤ fuel + 1) :
    n - (at_ + slen) ≤ fuel := by
  have h2 : start + 1 ≤ at_ + slen := by
    have h1 : 1 ≤ slen := Nat.succ_le_of_lt hsl
    have ha : at_ + 1 ≤ at_ + slen := Nat.add_le_add_left h1 at_
    have hb : start < at_ + 1 := Nat.lt_of_le_of_lt hs (Nat.lt_succ_self at_)
    exact Nat.le_trans (Nat.succ_le_of_lt hb) ha
  have hsub1 : n - (at_ + slen) ≤ n - (start + 1) :=
    Nat.sub_le_sub_left h2 n
  have hstart_lt : start < n :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hs (Nat.lt_of_lt_of_le (Nat.lt_succ_self at_)
      (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hsl) at_) (Nat.le_refl _)))) hfit
  have hpos1 : 1 ≤ n - start := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hstart_lt)
  have h3 : (n - (start + 1)) + 1 = n - start := by
    rw [← Nat.sub_sub]
    exact Nat.sub_add_cancel hpos1
  have h4 : n - (start + 1) ≤ fuel := by
    rw [← h3] at hf
    exact Nat.le_of_succ_le_succ hf
  exact Nat.le_trans hsub1 h4

private theorem splitFrom_clean (text sep : Bytes) (hsep : sep ≠ []) :
    ∀ fuel start, start ≤ text.length → text.length - start ≤ fuel →
      ∀ part ∈ splitFrom text sep fuel start, find part sep = none := by
  have hne : sep.length ≤ 0 → False := by
    intro h
    have hz : sep.length = 0 := Nat.eq_zero_of_le_zero h
    exact hsep (List.eq_nil_of_length_eq_zero hz)
  have hlenpos : 0 < sep.length := by
    cases h : sep.length with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero h) hsep
    | succ k => exact Nat.succ_pos k
  have hne0 : sep.length ≠ 0 := Nat.pos_iff_ne_zero.mp hlenpos
  intro fuel
  induction fuel with
  | zero =>
      intro start hle hfuel part hmem
      rw [splitFrom_zero] at hmem
      have hpart : part = cut text start text.length := by
        simp only [List.mem_singleton] at hmem
        exact hmem
      have hstart_eq : start = text.length := by
        have hz : text.length - start = 0 := Nat.le_zero.mp hfuel
        by_cases heq : start = text.length
        · exact heq
        · have hlt : start < text.length := by
            by_cases hh : start < text.length
            · exact hh
            · have hge : text.length ≤ start := Nat.le_of_not_gt hh
              exact absurd (Nat.le_antisymm hle hge) heq
          have hpos : 0 < text.length - start := Nat.sub_pos_of_lt hlt
          exact absurd hz (Nat.ne_of_gt hpos)
      have hpartnil : part = [] := by
        rw [hpart, hstart_eq]
        unfold cut
        rw [Nat.sub_self, List.take_zero]
      rw [hpartnil]
      exact find_nil_none sep hsep
  | succ fuel ih =>
      intro start hle hfuel part hmem
      rw [splitFrom_succ] at hmem
      cases hloc : locate text sep start (stopOf text sep) sep.length with
      | none =>
          rw [hloc] at hmem
          change part ∈ [cut text start text.length] at hmem
          simp only [List.mem_singleton] at hmem
          have hpart : part = cut text start text.length := hmem
          apply (find_none_iff part sep).mpr
          intro i ati
          have hfits := fits_of_At part sep i ati
          have hcutdrop : cut text start text.length = text.drop start :=
            cut_take_end text start hle
          have hpart' : part = text.drop start := hpart.trans hcutdrop
          have hat := At_of_At_cut text sep part i start text.length
            hle (Nat.le_refl _) hpart ati
          have hFitsStart := fits_of_At text sep (start + i) hat
          have hklt : start + i < stopOf text sep := by
            unfold stopOf
            rw [Nat.lt_sub_iff_add_lt]
            exact (Nat.lt_succ_iff).mpr hFitsStart
          have hnone := (locate_none_iff text sep start hne0).mp hloc (start + i) (Nat.le_add_right start i) hklt
          exact hnone hat
      | some at_ =>
          rw [hloc] at hmem
          change part ∈ (cut text start at_ ::
            splitFrom text sep fuel (at_ + sep.length)) at hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with hpart | hrest
          · subst hpart
            have hspec := (locate_some_iff text sep start at_ hne0).mp hloc
            rcases hspec with ⟨hstart_at, hat_lt, hat, noearlier⟩
            apply (find_none_iff (cut text start at_) sep).mpr
            intro i ati
            have hfits_part := fits_of_At (cut text start at_) sep i ati
            have hcutlen : (cut text start at_).length = at_ - start := by
              unfold cut
              rw [List.length_take]
              have hlelen : at_ - start ≤ (text.drop start).length := by
                rw [List.length_drop]
                have hat_le : at_ ≤ text.length :=
                  Nat.le_trans (Nat.le_add_right at_ sep.length)
                    (fits_of_At text sep at_ hat)
                exact Nat.sub_le_sub_right hat_le start
              exact Nat.min_eq_left hlelen
            have hj_le : i + sep.length ≤ at_ - start := by
              rw [← hcutlen]
              exact hfits_part
            have hat_le : at_ ≤ text.length :=
              Nat.le_trans (Nat.le_add_right at_ sep.length) (fits_of_At text sep at_ hat)
            have hat_i := At_of_At_cut text sep (cut text start at_) i start at_
              hstart_at hat_le rfl ati
            have hklt : start + i < at_ := by
              have hsum : start + i + sep.length ≤ at_ := by
                have h1 : start + (i + sep.length) ≤ start + (at_ - start) :=
                  Nat.add_le_add_left hj_le start
                have h2 : start + (at_ - start) = at_ := Nat.add_sub_of_le hstart_at
                rw [h2] at h1
                rw [Nat.add_assoc]
                exact h1
              have hposlt : start + i < start + i + sep.length :=
                Nat.lt_add_of_pos_right hlenpos
              exact Nat.lt_of_lt_of_le hposlt hsum
            exact noearlier (start + i) (Nat.le_add_right start i) hklt hat_i
          · have hspec := (locate_some_iff text sep start at_ hne0).mp hloc
            rcases hspec with ⟨hstart_at, hat_lt, hat, _⟩
            have hfits := fits_of_At text sep at_ hat
            have hstart'_le : at_ + sep.length ≤ text.length := hfits
            have hfuel' : text.length - (at_ + sep.length) ≤ fuel :=
              sub_fuel_step text.length start at_ sep.length fuel
                hstart_at hlenpos hfits hfuel
            exact ih (at_ + sep.length) hstart'_le hfuel' part hrest

theorem split_parts_clean (text separator part : Bytes) (some_ : separator ≠ [])
    (found : part ∈ split text separator) : find part separator = none := by
  unfold split at found
  have hne : separator.length ≠ 0 := by
    intro h
    exact some_ (List.eq_nil_of_length_eq_zero h)
  rw [ite_eq_right hne] at found
  exact splitFrom_clean text separator some_ text.length 0 (Nat.zero_le _)
    (by rw [Nat.sub_zero]; exact Nat.le_refl _) part found

private theorem cut_decomp_At (text sep : Bytes) (start at_ : Nat)
    (hstart : start ≤ at_) (hat : At text sep at_) :
    cut text start text.length =
      cut text start at_ ++ sep ++ cut text (at_ + sep.length) text.length := by
  have hfits := fits_of_At text sep at_ hat
  have hmid1 := cut_append_cut text start at_ (at_ + sep.length)
    hstart (Nat.le_add_right at_ sep.length)
  have hcutat := cut_at_eq_sep text sep at_ hat
  rw [hcutat] at hmid1
  have hmid2 := cut_append_cut text start (at_ + sep.length) text.length
    (Nat.le_trans hstart (Nat.le_add_right at_ sep.length)) hfits
  rw [← hmid2, ← hmid1]

private theorem encodeAll_cons (c : Nat) (cs : List Nat) :
    encodeAll (c :: cs) = encode c ++ encodeAll cs := by
  simp only [encodeAll, List.flatMap_cons]

private theorem encodeAll_nil : encodeAll ([] : List Nat) = [] := by
  simp only [encodeAll, List.flatMap_nil]

private theorem length_encodeAll_ge (cs : List Nat) :
    cs.length ≤ (encodeAll cs).length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
      rw [List.length_cons, encodeAll_cons, List.length_append]
      have hpos : 0 < (encode c).length := by
        cases h : encode c with
        | nil => exact absurd h (encode_nonempty c)
        | cons b bs => exact Nat.succ_pos _
      have h1 : 1 ≤ (encode c).length := Nat.succ_le_of_lt hpos
      have hsum := Nat.add_le_add h1 ih
      rw [Nat.add_comm cs.length 1]
      exact hsum

private theorem charsFrom_zero (text : Bytes) (start : Nat) :
    charsFrom text 0 start = [] := rfl

private theorem charsFrom_succ (text : Bytes) (fuel start : Nat) :
    charsFrom text (fuel + 1) start =
      if start < text.length then
        let stop := start + width (byteAt text start)
        cut text start stop :: charsFrom text fuel stop
      else [] := rfl

private theorem charsFrom_encodeAll : (cs : List Nat) → (∀ c ∈ cs, Scalar c) →
    ∀ (pre : Bytes) (fuel : Nat), cs.length ≤ fuel →
      charsFrom (pre ++ encodeAll cs) fuel pre.length = cs.map encode
  | [], _, pre, fuel, _ => by
      cases fuel with
      | zero => rfl
      | succ f =>
          have hnil : encodeAll ([] : List Nat) = [] := encodeAll_nil
          rw [hnil, List.append_nil, charsFrom_succ]
          have hnot : ¬ pre.length < pre.length := Nat.lt_irrefl _
          rw [ite_eq_right hnot]
          rfl
  | c :: cs, vcs, pre, fuel, hfuel => by
      cases fuel with
      | zero =>
          simp only [List.length_cons] at hfuel
          exact absurd hfuel (Nat.not_succ_le_zero cs.length)
      | succ f =>
          have hvc : Scalar c := vcs c (by simp)
          have htail : ∀ x ∈ cs, Scalar x := fun x hx => vcs x (by simp [hx])
          have hfuel' : cs.length ≤ f := by
            simp only [List.length_cons] at hfuel
            exact Nat.le_of_succ_le_succ hfuel
          have hcons : encodeAll (c :: cs) = encode c ++ encodeAll cs :=
            encodeAll_cons c cs
          rw [hcons]
          obtain ⟨b0, rc, hce⟩ : ∃ b0 rc, encode c = b0 :: rc := by
            cases h : encode c with
            | nil => exact absurd h (encode_nonempty c)
            | cons b rest => exact ⟨b, rest, rfl⟩
          have hget : byteAt (pre ++ (encode c ++ encodeAll cs)) pre.length = b0 := by
            rw [byteAt_append pre (encode c ++ encodeAll cs) pre.length]
            rw [ite_eq_right (Nat.lt_irrefl pre.length), Nat.sub_self]
            rw [hce]
            rfl
          have hposrest : 0 < (encode c ++ encodeAll cs).length := by
            have hposc : 0 < (encode c).length := by
              rw [hce]
              exact Nat.succ_pos _
            have hrestle : (encode c).length ≤ (encode c ++ encodeAll cs).length := by
              rw [List.length_append]
              exact Nat.le_add_right _ _
            exact Nat.lt_of_lt_of_le hposc hrestle
          have hstartlt : pre.length < (pre ++ (encode c ++ encodeAll cs)).length := by
            rw [List.length_append]
            exact Nat.lt_add_of_pos_right hposrest
          have hwidth : width (byteAt (pre ++ (encode c ++ encodeAll cs)) pre.length) =
              (encode c).length := by
            rw [hget]
            exact encode_width c b0 rc hvc hce
          rw [charsFrom_succ, ite_eq_left hstartlt]
          dsimp only
          have hcut : cut (pre ++ (encode c ++ encodeAll cs)) pre.length
              (pre.length + width (byteAt (pre ++ (encode c ++ encodeAll cs)) pre.length)) =
              encode c := by
            unfold cut
            rw [drop_prefix]
            rw [Nat.add_sub_cancel_left, hwidth]
            exact take_prefix (encode c) (encodeAll cs)
          have hstartEq : pre.length +
              width (byteAt (pre ++ (encode c ++ encodeAll cs)) pre.length) =
              (pre ++ encode c).length := by
            rw [hwidth, List.length_append]
          have htextEq : pre ++ (encode c ++ encodeAll cs) =
              (pre ++ encode c) ++ encodeAll cs := (List.append_assoc _ _ _).symm
          rw [hcut]
          congr 1
          rw [hstartEq, htextEq]
          exact charsFrom_encodeAll cs htail (pre ++ encode c) f hfuel'

private theorem splitFrom_valid (text sep : Bytes) (hsep : sep ≠ [])
    (vtext : Valid text) (vsep : Valid sep) :
    ∀ fuel start, start ≤ text.length → text.length - start ≤ fuel →
      Valid (cut text start text.length) →
      ∀ part ∈ splitFrom text sep fuel start, Valid part := by
  have hne : sep.length ≠ 0 := by
    intro h
    exact hsep (List.eq_nil_of_length_eq_zero h)
  intro fuel
  induction fuel with
  | zero =>
      intro start hle hfuel vcut part hmem
      rw [splitFrom_zero] at hmem
      simp only [List.mem_singleton] at hmem
      rw [hmem]
      exact vcut
  | succ fuel ih =>
      intro start hle hfuel vcut part hmem
      rw [splitFrom_succ] at hmem
      cases hloc : locate text sep start (stopOf text sep) sep.length with
      | none =>
          rw [hloc] at hmem
          change part ∈ [cut text start text.length] at hmem
          simp only [List.mem_singleton] at hmem
          rw [hmem]
          exact vcut
      | some at_ =>
          rw [hloc] at hmem
          change part ∈ (cut text start at_ ::
            splitFrom text sep fuel (at_ + sep.length)) at hmem
          simp only [List.mem_cons] at hmem
          have hspec := (locate_some_iff text sep start at_ hne).mp hloc
          rcases hspec with ⟨hstart_at, hat_lt, hat, _⟩
          have hfits := fits_of_At text sep at_ hat
          have hdecomp := cut_decomp_At text sep start at_ hstart_at hat
          have vparts : Valid (cut text start at_) ∧
              Valid (cut text (at_ + sep.length) text.length) := by
            have vfull : Valid (cut text start at_ ++ sep ++
                cut text (at_ + sep.length) text.length) := by
              rw [← hdecomp]
              exact vcut
            exact valid_around (cut text start at_) sep
              (cut text (at_ + sep.length) text.length) vfull vsep hsep
          rcases hmem with hpart | hrest
          · rw [hpart]
            exact vparts.1
          · have hle' : at_ + sep.length ≤ text.length := hfits
            have hposlen : 0 < sep.length := Nat.pos_of_ne_zero hne
            have hfuel' : text.length - (at_ + sep.length) ≤ fuel :=
              sub_fuel_step text.length start at_ sep.length fuel
                hstart_at hposlen hfits hfuel
            exact ih (at_ + sep.length) hle' hfuel' vparts.2 part hrest

theorem split_valid (text separator part : Bytes) (valid : Valid text) (valid' : Valid separator)
    (found : part ∈ split text separator) : Valid part := by
  unfold split at found
  by_cases hlen : separator.length = 0
  · rw [ite_eq_left hlen] at found
    obtain ⟨cs, vcs, rfl⟩ := valid
    have hparts := charsFrom_encodeAll cs vcs [] (encodeAll cs).length
      (length_encodeAll_ge cs)
    rw [show ([] : Bytes) ++ encodeAll cs = encodeAll cs by rfl] at hparts
    have hparts2 : charsFrom (encodeAll cs) (encodeAll cs).length 0 = cs.map encode := by
      simpa only [List.length_nil] using hparts
    rw [hparts2] at found
    rcases List.mem_map.mp found with ⟨c, hc, rfl⟩
    refine ⟨[c], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact vcs c hc
    · simp only [encodeAll, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · rw [ite_eq_right hlen] at found
    have hsep : separator ≠ [] := by
      intro hnil
      exact hlen (by rw [hnil]; rfl)
    have hcut : cut text 0 text.length = text := by
      unfold cut
      rw [List.drop_zero, Nat.sub_zero, List.take_length]
    exact splitFrom_valid text separator hsep valid valid' text.length 0 (Nat.zero_le _)
      (by rw [Nat.sub_zero]; exact Nat.le_refl _)
      (by rw [hcut]; exact valid) part found

theorem split_chars (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    split (encodeAll cs) [] = cs.map encode := by
  unfold split
  have hlen : ([] : Bytes).length = 0 := rfl
  rw [ite_eq_left hlen]
  have h := charsFrom_encodeAll cs valid [] (encodeAll cs).length (length_encodeAll_ge cs)
  simpa only [List.nil_append, List.length_nil] using h

private theorem cut_length (text : Bytes) (a b : Nat)
    (hab : a ≤ b) (hbl : b ≤ text.length) :
    (cut text a b).length = b - a := by
  unfold cut
  rw [List.length_take, List.length_drop]
  apply Nat.min_eq_left
  exact Nat.sub_le_sub_right hbl a

private theorem hitsFrom_zero (text needle : Bytes) (start : Nat) :
    hitsFrom text needle 0 start = 0 := rfl

private theorem hitsFrom_succ (text needle : Bytes) (fuel start : Nat) :
    hitsFrom text needle (fuel + 1) start =
      match locate text needle start (stopOf text needle) needle.length with
      | some at_ => 1 + hitsFrom text needle fuel (at_ + needle.length)
      | none => 0 := rfl

private theorem replaceFrom_zero (text needle replacement : Bytes) (start : Nat) :
    replaceFrom text needle replacement 0 start = cut text start text.length := rfl

private theorem replaceFrom_succ (text needle replacement : Bytes) (fuel start : Nat) :
    replaceFrom text needle replacement (fuel + 1) start =
      match locate text needle start (stopOf text needle) needle.length with
      | some at_ => cut text start at_ ++ replacement ++
          replaceFrom text needle replacement fuel (at_ + needle.length)
      | none => cut text start text.length := rfl

private theorem add_right_cancel_eq {a b c : Nat} (h : a + c = b + c) : a = b :=
  Nat.add_right_cancel h

private theorem eq_sub_add_of_add_eq {x H S R : Nat} (hle : H ≤ S)
    (hid : x + H = S + R) : x = S - H + R := by
  have h1 : (S - H + R) + H = S + R := by
    rw [Nat.add_assoc, Nat.add_comm R H, ← Nat.add_assoc]
    rw [Nat.sub_add_cancel hle]
  have h2 : x + H = (S - H + R) + H := by rw [hid, h1]
  exact Nat.add_right_cancel h2

private theorem replaceFrom_spec (text sep repl : Bytes) (hsep : sep ≠ []) :
    ∀ fuel start, start ≤ text.length → text.length - start ≤ fuel →
      (splitFrom text sep fuel start).length =
          hitsFrom text sep fuel start + 1 ∧
      replaceFrom text sep repl fuel start =
          join (splitFrom text sep fuel start) repl ∧
      (replaceFrom text sep repl fuel start).length +
          hitsFrom text sep fuel start * sep.length =
        (text.length - start) + hitsFrom text sep fuel start * repl.length ∧
      hitsFrom text sep fuel start * sep.length ≤ text.length - start := by
  have hne : sep.length ≠ 0 := by
    intro h
    exact hsep (List.eq_nil_of_length_eq_zero h)
  intro fuel
  induction fuel with
  | zero =>
      intro start hle _
      rw [splitFrom_zero, hitsFrom_zero, replaceFrom_zero, join_single]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · rw [cut_length text start text.length hle (Nat.le_refl _)]
        simp only [Nat.zero_mul, Nat.add_zero]
      · simp only [Nat.zero_mul]
        exact Nat.zero_le _
  | succ fuel ih =>
      intro start hle hfuel
      rw [splitFrom_succ, hitsFrom_succ, replaceFrom_succ]
      cases hloc : locate text sep start (stopOf text sep) sep.length with
      | none =>
          dsimp only
          rw [join_single]
          refine ⟨rfl, rfl, ?_, ?_⟩
          · rw [cut_length text start text.length hle (Nat.le_refl _)]
            simp only [Nat.zero_mul, Nat.add_zero]
          · simp only [Nat.zero_mul]
            exact Nat.zero_le _
      | some at_ =>
          dsimp only
          have hspec := (locate_some_iff text sep start at_ hne).mp hloc
          rcases hspec with ⟨hstart_at, hat_lt, hat, _⟩
          have hfits := fits_of_At text sep at_ hat
          have hposlen : 0 < sep.length := Nat.pos_of_ne_zero hne
          have hle' : at_ + sep.length ≤ text.length := hfits
          have hfuel' : text.length - (at_ + sep.length) ≤ fuel :=
            sub_fuel_step text.length start at_ sep.length fuel
              hstart_at hposlen hfits hfuel
          have hrec := ih (at_ + sep.length) hle' hfuel'
          rcases hrec with ⟨hrec_len, hrec_join, hrec_add, hrec_le⟩
          have hrest_nonempty := splitFrom_nonempty text sep fuel (at_ + sep.length)
          have hrest_cases : ∃ b bs, splitFrom text sep fuel (at_ + sep.length) = b :: bs := by
            cases hrest : splitFrom text sep fuel (at_ + sep.length) with
            | nil => exact absurd hrest hrest_nonempty
            | cons b bs => exact ⟨b, bs, rfl⟩
          rcases hrest_cases with ⟨b, bs, hrest_eq⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · have hlen_cons : (cut text start at_ ::
                splitFrom text sep fuel (at_ + sep.length)).length =
                (splitFrom text sep fuel (at_ + sep.length)).length + 1 := rfl
            rw [hlen_cons, hrec_len]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · rw [hrest_eq] at hrec_join
            rw [hrest_eq, join_cons_cons, ← hrec_join]
            exact List.append_assoc _ _ _
          · have hpart_len : (cut text start at_).length = at_ - start :=
              cut_length text start at_ hstart_at
                (Nat.le_trans (Nat.le_add_right at_ sep.length) hfits)
            have hLHSlen : (cut text start at_ ++ repl ++
                replaceFrom text sep repl fuel (at_ + sep.length)).length =
                (cut text start at_).length + repl.length +
                  (replaceFrom text sep repl fuel (at_ + sep.length)).length := by
              rw [List.length_append, List.length_append]
            rw [hLHSlen, hpart_len]
            rw [Nat.add_mul 1 (hitsFrom text sep fuel (at_ + sep.length)) sep.length,
              Nat.one_mul]
            rw [Nat.add_mul 1 (hitsFrom text sep fuel (at_ + sep.length)) repl.length,
              Nat.one_mul]
            have hS1 : text.length - start =
                (at_ - start) + (text.length - at_) :=
              sub_add_sub_eq start at_ text.length hstart_at
                (Nat.le_trans (Nat.le_add_right at_ sep.length) hfits)
            have hS2 : text.length - at_ =
                sep.length + (text.length - (at_ + sep.length)) := by
              have h := sub_add_sub_eq at_ (at_ + sep.length) text.length
                (Nat.le_add_right at_ sep.length) hfits
              rwa [Nat.add_sub_cancel_left] at h
            have hrearr : at_ - start + repl.length +
                  (replaceFrom text sep repl fuel (at_ + sep.length)).length +
                  (sep.length + hitsFrom text sep fuel (at_ + sep.length) * sep.length) =
                at_ - start + repl.length +
                  ((replaceFrom text sep repl fuel (at_ + sep.length)).length +
                    hitsFrom text sep fuel (at_ + sep.length) * sep.length) +
                  sep.length := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            rw [hrearr, hrec_add]
            rw [hS1, hS2, Nat.add_assoc]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · rw [Nat.add_mul 1 (hitsFrom text sep fuel (at_ + sep.length)) sep.length,
              Nat.one_mul]
            have hS1 : text.length - start =
                (at_ - start) + (text.length - at_) :=
              sub_add_sub_eq start at_ text.length hstart_at
                (Nat.le_trans (Nat.le_add_right at_ sep.length) hfits)
            have hS2 : text.length - at_ =
                sep.length + (text.length - (at_ + sep.length)) := by
              have h := sub_add_sub_eq at_ (at_ + sep.length) text.length
                (Nat.le_add_right at_ sep.length) hfits
              rwa [Nat.add_sub_cancel_left] at h
            have hle1 : sep.length + hitsFrom text sep fuel (at_ + sep.length) *
                sep.length ≤ sep.length + (text.length - (at_ + sep.length)) :=
              Nat.add_le_add_left hrec_le sep.length
            rw [hS1, hS2]
            exact Nat.le_trans hle1
              (Nat.le_add_left (sep.length + (text.length - (at_ + sep.length)))
                (at_ - start))

theorem replace_eq_join (text needle replacement : Bytes) (some_ : needle ≠ []) :
    replace text needle replacement = join (split text needle) replacement := by
  have hne : needle.length ≠ 0 := by
    intro h
    exact some_ (List.eq_nil_of_length_eq_zero h)
  unfold replace
  by_cases hboth : (decide (needle.length = 0) && decide (replacement.length = 0)) = true
  · rw [ite_eq_left hboth]
    rw [Bool.and_eq_true] at hboth
    exact absurd (of_decide_eq_true hboth.1) hne
  · rw [ite_eq_right hboth]
    by_cases hzero : needle.length = 0
    · exact absurd hzero hne
    · rw [ite_eq_right hzero]
      dsimp only
      have hsplit : split text needle = splitFrom text needle text.length 0 := by
        unfold split
        rw [ite_eq_right hne]
      rw [hsplit]
      by_cases hsz : text.length - hitsFrom text needle text.length 0 * needle.length +
          hitsFrom text needle text.length 0 * replacement.length = 0
      · rw [ite_eq_left hsz]
        have hspec := replaceFrom_spec text needle replacement some_ text.length 0
          (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        rcases hspec with ⟨_, hjoin, hadd, hle⟩
        rw [Nat.sub_zero] at hadd
        have hle' : hitsFrom text needle text.length 0 * needle.length ≤ text.length := by
          simpa only [Nat.sub_zero] using hle
        have hzp := Nat.add_eq_zero_iff.mp hsz
        have hR : hitsFrom text needle text.length 0 * replacement.length = 0 := hzp.2
        have hTle : text.length ≤ hitsFrom text needle text.length 0 * needle.length :=
          Nat.sub_eq_zero_iff_le.mp hzp.1
        have hN_eq : hitsFrom text needle text.length 0 * needle.length = text.length :=
          Nat.le_antisymm hle' hTle
        have hsum : (replaceFrom text needle replacement text.length 0).length +
            hitsFrom text needle text.length 0 * needle.length = text.length := by
          rw [hadd, hR, Nat.add_zero]
        have hsum0 : (replaceFrom text needle replacement text.length 0).length +
            hitsFrom text needle text.length 0 * needle.length =
            0 + hitsFrom text needle text.length 0 * needle.length := by
          rw [Nat.zero_add]
          exact hsum.trans hN_eq.symm
        have hx0 : (replaceFrom text needle replacement text.length 0).length = 0 :=
          Nat.add_right_cancel hsum0
        have hx_nil : replaceFrom text needle replacement text.length 0 = [] :=
          List.eq_nil_of_length_eq_zero hx0
        rw [← hjoin, hx_nil]
      · rw [ite_eq_right hsz]
        have hspec := replaceFrom_spec text needle replacement some_ text.length 0
          (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        exact hspec.2.1

/-- The size computed before the copy is the size of the result. -/
theorem replace_size (text needle replacement : Bytes) (some_ : needle ≠ []) :
    (replace text needle replacement).length =
      text.length - hitsFrom text needle text.length 0 * needle.length +
        hitsFrom text needle text.length 0 * replacement.length := by
  have hne : needle.length ≠ 0 := by
    intro h
    exact some_ (List.eq_nil_of_length_eq_zero h)
  unfold replace
  by_cases hboth : (decide (needle.length = 0) && decide (replacement.length = 0)) = true
  · rw [ite_eq_left hboth]
    rw [Bool.and_eq_true] at hboth
    exact absurd (of_decide_eq_true hboth.1) hne
  · rw [ite_eq_right hboth]
    by_cases hzero : needle.length = 0
    · exact absurd hzero hne
    · rw [ite_eq_right hzero]
      dsimp only
      by_cases hsz : text.length - hitsFrom text needle text.length 0 * needle.length +
          hitsFrom text needle text.length 0 * replacement.length = 0
      · rw [ite_eq_left hsz]
        rw [hsz]
        rfl
      · rw [ite_eq_right hsz]
        have hspec := replaceFrom_spec text needle replacement some_ text.length 0
          (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        rcases hspec with ⟨_, _, hadd, hle⟩
        rw [Nat.sub_zero] at hadd
        exact eq_sub_add_of_add_eq hle hadd

private theorem valid_flatMap (xs : List Bytes) (f : Bytes → Bytes)
    (all : ∀ p ∈ xs, Valid (f p)) : Valid (xs.flatMap f) := by
  induction xs with
  | nil =>
      simp only [List.flatMap_nil]
      exact valid_nil
  | cons p rest ih =>
      rw [List.flatMap_cons]
      exact valid_append (f p) (rest.flatMap f)
        (all p (by simp)) (ih (fun q hq => all q (by simp [hq])))

private theorem valid_join (items : List Bytes) (sep : Bytes)
    (vs : Valid sep) (all : ∀ p ∈ items, Valid p) : Valid (join items sep) := by
  induction items with
  | nil =>
      rw [join_nil]
      exact valid_nil
  | cons p rest ih =>
      cases rest with
      | nil =>
          rw [join_single]
          exact all p (by simp)
      | cons q qs =>
          rw [join_cons_cons]
          have vp := all p (by simp)
          have vrest := ih (fun x hx => all x (by simp [hx]))
          exact valid_append p (sep ++ join (q :: qs) sep) vp
            (valid_append sep (join (q :: qs) sep) vs vrest)

theorem replace_valid (text needle replacement : Bytes) (valid : Valid text)
    (valid' : Valid needle) (valid'' : Valid replacement) :
    Valid (replace text needle replacement) := by
  unfold replace
  by_cases hboth : (decide (needle.length = 0) && decide (replacement.length = 0)) = true
  · rw [ite_eq_left hboth]
    exact valid
  · rw [ite_eq_right hboth]
    by_cases hzero : needle.length = 0
    · rw [ite_eq_left hzero]
      have hparts_valid : ∀ part ∈ charsFrom text text.length 0,
          Valid (part ++ replacement) := by
        intro part hp
        have hsplitEq : split text [] = charsFrom text text.length 0 := by
          unfold split
          have hlen0 : ([] : Bytes).length = 0 := rfl
          rw [ite_eq_left hlen0]
        have hfound : part ∈ split text [] := by rw [hsplitEq]; exact hp
        have vpart := split_valid text [] part valid valid_nil hfound
        exact valid_append part replacement vpart valid''
      exact valid_append replacement _ valid''
        (valid_flatMap _ _ hparts_valid)
    · rw [ite_eq_right hzero]
      dsimp only
      by_cases hsz : text.length - hitsFrom text needle text.length 0 * needle.length +
          hitsFrom text needle text.length 0 * replacement.length = 0
      · rw [ite_eq_left hsz]
        exact valid_nil
      · rw [ite_eq_right hsz]
        have hsome : needle ≠ [] := fun h => hzero (by rw [h]; rfl)
        have hspec := replaceFrom_spec text needle replacement hsome text.length 0
          (Nat.zero_le _) (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        rw [hspec.2.1]
        have hsplit : split text needle = splitFrom text needle text.length 0 := by
          unfold split
          rw [ite_eq_right hzero]
        rw [← hsplit]
        exact valid_join (split text needle) replacement valid'' (fun part hp =>
          split_valid text needle part valid valid' hp)

private theorem encodeAll_append (a b : List Nat) :
    encodeAll (a ++ b) = encodeAll a ++ encodeAll b := by
  simp only [encodeAll, List.flatMap_append]

private theorem encodeAll_single (c : Nat) : encodeAll [c] = encode c := by
  simp only [encodeAll, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem encodeAll_snoc (xs : List Nat) (c : Nat) :
    encodeAll (xs ++ [c]) = encodeAll xs ++ encode c := by
  rw [encodeAll_append, encodeAll_single]

private theorem byteAt_append_left (a b : Bytes) (i : Nat) (h : i < a.length) :
    byteAt (a ++ b) i = byteAt a i := by
  rw [byteAt_append a b i, ite_eq_left h]

private theorem byteAt_cons_zero_rfl (x : Nat) (xs : List Nat) :
    byteAt (x :: xs) 0 = x := rfl

private theorem byteAt_cons_succ_rfl (x : Nat) (xs : List Nat) (i : Nat) :
    byteAt (x :: xs) (i + 1) = byteAt xs i := rfl

private theorem byteAt_mem (xs : List Nat) : ∀ i, i < xs.length → byteAt xs i ∈ xs
  | 0, h => by
      cases xs with
      | nil => exact absurd h (Nat.not_lt_zero 0)
      | cons x rest => exact List.mem_cons.mpr (Or.inl rfl)
  | i + 1, h => by
      cases xs with
      | nil => exact absurd h (Nat.not_lt_zero (i + 1))
      | cons x rest =>
          simp only [List.length_cons] at h
          have hmem := byteAt_mem rest i (Nat.lt_of_succ_lt_succ h)
          rw [byteAt_cons_succ_rfl]
          exact List.mem_cons_of_mem x hmem

private theorem leadBefore_zero (text : Bytes) : leadBefore text 0 = 0 := rfl

private theorem leadBefore_succ (text : Bytes) (m : Nat) :
    leadBefore text (m + 1) =
      if continuation (byteAt text (m + 1)) then leadBefore text m else m + 1 := rfl

private theorem leadBefore_noncont (text : Bytes) (n : Nat)
    (h : continuation (byteAt text n) = false) :
    leadBefore text n = n := by
  cases n with
  | zero => rfl
  | succ m =>
      rw [leadBefore_succ, h]
      simp

private theorem leadBefore_add_cont (text : Bytes) (at_ k : Nat)
    (hlead : continuation (byteAt text at_) = false)
    (hcont : ∀ j, 1 ≤ j → j ≤ k → continuation (byteAt text (at_ + j)) = true) :
    leadBefore text (at_ + k) = at_ := by
  induction k with
  | zero =>
      rw [Nat.add_zero]
      exact leadBefore_noncont text at_ hlead
  | succ k ih =>
      have hk : at_ + (k + 1) = (at_ + k) + 1 := (Nat.add_assoc at_ k 1).symm
      have hc : continuation (byteAt text ((at_ + k) + 1)) = true := by
        have h := hcont (k + 1) (Nat.succ_pos k) (Nat.le_refl (k + 1))
        rwa [hk] at h
      rw [hk, leadBefore_succ, ite_eq_left hc]
      exact ih (fun j hj1 hjk => hcont j hj1 (Nat.le_trans hjk (Nat.le_succ k)))

private theorem encoded_char (pre suffix : Bytes) (c : Nat) (vc : Scalar c) :
    pre.length < (pre ++ (encode c ++ suffix)).length ∧
    width (byteAt (pre ++ (encode c ++ suffix)) pre.length) =
      (encode c).length ∧
    scalar ((pre ++ (encode c ++ suffix)).drop pre.length)
      (width (byteAt (pre ++ (encode c ++ suffix)) pre.length)) = c ∧
    cut (pre ++ (encode c ++ suffix)) pre.length
      (pre.length + (encode c).length) = encode c ∧
    leadBefore (pre ++ (encode c ++ suffix))
      (pre.length + (encode c).length - 1) = pre.length := by
  obtain ⟨b0, rest, hce⟩ : ∃ b0 rest, encode c = b0 :: rest := by
    cases h : encode c with
    | nil => exact absurd h (encode_nonempty c)
    | cons b0 rest => exact ⟨b0, rest, rfl⟩
  have hg0 : byteAt (encode c ++ suffix) 0 = b0 := by
    rw [hce]
    rfl
  have hget : byteAt (pre ++ (encode c ++ suffix)) pre.length = b0 := by
    rw [byteAt_append pre (encode c ++ suffix) pre.length,
      ite_eq_right (Nat.lt_irrefl pre.length), Nat.sub_self, hg0]
  have hwidth : width (byteAt (pre ++ (encode c ++ suffix)) pre.length) =
      (encode c).length := by
    rw [hget]
    exact encode_width c b0 rest vc hce
  have hscalar : scalar ((pre ++ (encode c ++ suffix)).drop pre.length)
      (width (byteAt (pre ++ (encode c ++ suffix)) pre.length)) = c := by
    rw [drop_prefix pre (encode c ++ suffix), hwidth]
    exact scalar_encode c suffix vc
  have hcut : cut (pre ++ (encode c ++ suffix)) pre.length
      (pre.length + (encode c).length) = encode c := by
    unfold cut
    rw [drop_prefix pre (encode c ++ suffix), Nat.add_sub_cancel_left, take_prefix]
  have hposEnc : 0 < (encode c).length := by
    rw [hce]
    exact Nat.succ_pos rest.length
  have hposRest : 0 < (encode c ++ suffix).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le hposEnc (Nat.le_add_right (encode c).length suffix.length)
  have hlt : pre.length < (pre ++ (encode c ++ suffix)).length := by
    rw [List.length_append]
    exact Nat.lt_add_of_pos_right hposRest
  have hstop1 : pre.length + (encode c).length - 1 = pre.length + rest.length := by
    rw [hce]
    change pre.length + (rest.length + 1) - 1 = pre.length + rest.length
    rw [← Nat.add_assoc, Nat.add_sub_cancel]
  have hlead0 : continuation (byteAt (pre ++ (encode c ++ suffix)) pre.length) = false := by
    rw [hget]
    exact (encode_lead c b0 rest vc hce).1
  have hcont : ∀ j, 1 ≤ j → j ≤ rest.length →
      continuation (byteAt (pre ++ (encode c ++ suffix)) (pre.length + j)) = true := by
    intro j hj1 hjle
    have hjlt : j < (encode c).length := by
      rw [hce]
      change j < rest.length + 1
      exact Nat.lt_succ_of_le hjle
    have hget_j : byteAt (pre ++ (encode c ++ suffix)) (pre.length + j) =
        byteAt (encode c) j := by
      rw [byteAt_append pre (encode c ++ suffix) (pre.length + j)]
      have hnot : ¬ pre.length + j < pre.length :=
        Nat.not_lt.mpr (Nat.le_add_right pre.length j)
      rw [ite_eq_right hnot, Nat.add_sub_cancel_left,
        byteAt_append_left (encode c) suffix j hjlt]
    rw [hget_j, hce]
    cases j with
    | zero => simp at hj1
    | succ m =>
        rw [byteAt_cons_succ_rfl]
        exact (encode_lead c b0 rest vc hce).2 (byteAt rest m)
          (byteAt_mem rest m (Nat.lt_of_succ_le hjle))
  have hlead : leadBefore (pre ++ (encode c ++ suffix))
      (pre.length + (encode c).length - 1) = pre.length := by
    rw [hstop1]
    exact leadBefore_add_cont (pre ++ (encode c ++ suffix)) pre.length rest.length hlead0 hcont
  exact ⟨hlt, hwidth, hscalar, hcut, hlead⟩

private theorem trimLeftFrom_zero (text : Bytes) (at_ : Nat) :
    trimLeftFrom text 0 at_ = at_ := rfl

private theorem trimLeftFrom_succ (text : Bytes) (fuel at_ : Nat) :
    trimLeftFrom text (fuel + 1) at_ =
      if at_ < text.length then
        let w := width (byteAt text at_)
        if isSpace (scalar (text.drop at_) w) then
          trimLeftFrom text fuel (at_ + w)
        else at_
      else at_ := rfl

private theorem trimLeftFrom_encodeAll (cs : List Nat) (vcs : ∀ c ∈ cs, Scalar c) :
    ∀ (pre : Bytes) (fuel : Nat), cs.length ≤ fuel →
      trimLeftFrom (pre ++ encodeAll cs) fuel pre.length =
        pre.length + (encodeAll (cs.takeWhile isSpace)).length := by
  induction cs with
  | nil =>
      intro pre fuel hfuel
      rw [encodeAll_nil, List.append_nil]
      cases fuel with
      | zero =>
          rw [trimLeftFrom_zero]
          simp only [List.takeWhile_nil, encodeAll_nil, List.length_nil, Nat.add_zero]
      | succ f =>
          rw [trimLeftFrom_succ, ite_eq_right (Nat.lt_irrefl pre.length)]
          simp only [List.takeWhile_nil, encodeAll_nil, List.length_nil, Nat.add_zero]
  | cons c cs ih =>
      intro pre fuel hfuel
      have hvc : Scalar c := vcs c (by simp)
      have htail : ∀ x ∈ cs, Scalar x := fun x hx => vcs x (by simp [hx])
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_succ_le_zero cs.length)
      | succ f =>
          have hfuel' : cs.length ≤ f := Nat.le_of_succ_le_succ hfuel
          rw [encodeAll_cons]
          rcases encoded_char pre (encodeAll cs) c hvc with
            ⟨hlt, hwidth, hscalar, hcut, hlead⟩
          rw [trimLeftFrom_succ, ite_eq_left hlt]
          dsimp only
          rw [hscalar]
          by_cases hsp : isSpace c = true
          · rw [ite_eq_left hsp, hwidth]
            have hnext : pre.length + (encode c).length = (pre ++ encode c).length := by
              rw [List.length_append]
            rw [hnext]
            have happ : pre ++ (encode c ++ encodeAll cs) =
                (pre ++ encode c) ++ encodeAll cs :=
              (List.append_assoc pre (encode c) (encodeAll cs)).symm
            rw [happ]
            rw [ih htail (pre ++ encode c) f hfuel']
            rw [List.takeWhile_cons_of_pos hsp]
            rw [encodeAll_cons, List.length_append, List.length_append]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          · rw [ite_eq_right hsp, List.takeWhile_cons_of_neg hsp]
            simp only [encodeAll_nil, List.length_nil, Nat.add_zero]

private theorem trimLeft_encodeAll (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    trimLeft (encodeAll cs) = (encodeAll (cs.takeWhile isSpace)).length := by
  unfold trimLeft
  have h := trimLeftFrom_encodeAll cs valid [] (encodeAll cs).length
    (length_encodeAll_ge cs)
  simpa only [List.length_nil, List.nil_append, Nat.zero_add] using h

private theorem cut_encoded_prefix (a b : Bytes) :
    cut (a ++ b) a.length (a ++ b).length = b := by
  unfold cut
  rw [drop_prefix a b, List.length_append, Nat.add_sub_cancel_left, List.take_length]

theorem trimStart_chars (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    trimStart (encodeAll cs) = encodeAll (cs.dropWhile isSpace) := by
  unfold trimStart
  rw [trimLeft_encodeAll cs valid]
  have htext : encodeAll cs =
      encodeAll (cs.takeWhile isSpace) ++ encodeAll (cs.dropWhile isSpace) := by
    calc encodeAll cs
        = encodeAll (cs.takeWhile isSpace ++ cs.dropWhile isSpace) := by
            rw [List.takeWhile_append_dropWhile]
      _ = encodeAll (cs.takeWhile isSpace) ++ encodeAll (cs.dropWhile isSpace) :=
          encodeAll_append _ _
  rw [htext]
  exact cut_encoded_prefix _ _

private theorem trimRightFrom_zero (text : Bytes) (start stop : Nat) :
    trimRightFrom text start 0 stop = stop := rfl

private theorem trimRightFrom_succ (text : Bytes) (start fuel stop : Nat) :
    trimRightFrom text start (fuel + 1) stop =
      if start < stop then
        let at_ := leadBefore text (stop - 1)
        if isSpace (scalar (text.drop at_) (stop - at_)) then
          trimRightFrom text start fuel at_
        else stop
      else stop := rfl

private theorem trimRightFrom_encodeAll_aux (r : List Nat)
    (vr : ∀ c ∈ r, Scalar c) :
    ∀ (pre suffix : Bytes) (fuel : Nat), r.length ≤ fuel →
      trimRightFrom (pre ++ (encodeAll r.reverse ++ suffix)) pre.length fuel
          (pre ++ encodeAll r.reverse).length =
        pre.length + (encodeAll (r.dropWhile isSpace).reverse).length := by
  induction r with
  | nil =>
      intro pre suffix fuel hfuel
      have hstop : (pre ++ encodeAll ([] : List Nat).reverse).length = pre.length := by
        simp only [List.reverse_nil, encodeAll_nil, List.append_nil, List.length_nil]
      cases fuel with
      | zero =>
          rw [trimRightFrom_zero, hstop]
          simp only [List.dropWhile_nil, List.reverse_nil, encodeAll_nil,
            List.length_nil, Nat.add_zero]
      | succ f =>
          rw [trimRightFrom_succ, hstop, ite_eq_right (Nat.lt_irrefl pre.length)]
          simp only [List.dropWhile_nil, List.reverse_nil, encodeAll_nil,
            List.length_nil, Nat.add_zero]
  | cons c r' ih =>
      intro pre suffix fuel hfuel
      have hvc : Scalar c := vr c (by simp)
      have vtail : ∀ x ∈ r', Scalar x := fun x hx => vr x (by simp [hx])
      cases fuel with
      | zero => exact absurd hfuel (Nat.not_succ_le_zero r'.length)
      | succ f =>
          have hfuel' : r'.length ≤ f := Nat.le_of_succ_le_succ hfuel
          let P := pre ++ encodeAll r'.reverse
          have hrewrite : pre ++ (encodeAll (c :: r').reverse ++ suffix) =
              P ++ (encode c ++ suffix) := by
            dsimp only [P]
            rw [List.reverse_cons, encodeAll_snoc]
            rw [List.append_assoc (encodeAll r'.reverse) (encode c) suffix]
            rw [← List.append_assoc pre (encodeAll r'.reverse) (encode c ++ suffix)]
          have hstop : (pre ++ encodeAll (c :: r').reverse).length =
              P.length + (encode c).length := by
            dsimp only [P]
            rw [List.reverse_cons, encodeAll_snoc]
            simp only [List.length_append]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          have hpos : 0 < (encode c).length := by
            cases h : encode c with
            | nil => exact absurd h (encode_nonempty c)
            | cons b rest => simp
          have hPge : pre.length ≤ P.length := by
            dsimp only [P]
            rw [List.length_append]
            exact Nat.le_add_right pre.length _
          have hlt : pre.length < P.length + (encode c).length :=
            Nat.lt_of_le_of_lt hPge (Nat.lt_add_of_pos_right hpos)
          rcases encoded_char P suffix c hvc with
            ⟨hclt, hcwidth, hcscalar, hccut, hclead⟩
          have hscalar_len : scalar ((P ++ (encode c ++ suffix)).drop P.length)
              (encode c).length = c := by
            rw [← hcwidth]
            exact hcscalar
          rw [hrewrite, hstop, trimRightFrom_succ, ite_eq_left hlt]
          dsimp only
          rw [hclead, Nat.add_sub_cancel_left, hscalar_len]
          by_cases hsp : isSpace c = true
          · rw [ite_eq_left hsp]
            have hassoc : P ++ (encode c ++ suffix) =
                pre ++ (encodeAll r'.reverse ++ (encode c ++ suffix)) :=
              List.append_assoc pre (encodeAll r'.reverse) (encode c ++ suffix)
            rw [hassoc]
            rw [ih vtail pre (encode c ++ suffix) f hfuel']
            rw [List.dropWhile_cons_of_pos hsp]
          · rw [ite_eq_right hsp, List.dropWhile_cons_of_neg hsp,
              List.reverse_cons, encodeAll_snoc]
            dsimp only [P]
            simp only [List.length_append]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem trimRight_encodeAll (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    trimRight (encodeAll cs) 0 =
      (encodeAll ((cs.reverse.dropWhile isSpace).reverse)).length := by
  unfold trimRight
  have vrev : ∀ c ∈ cs.reverse, Scalar c := by
    intro c hc
    exact valid c (List.mem_reverse.mp hc)
  have hlen : cs.reverse.length ≤ (encodeAll cs).length := by
    rw [List.length_reverse]
    exact length_encodeAll_ge cs
  have h := trimRightFrom_encodeAll_aux cs.reverse vrev [] [] (encodeAll cs).length hlen
  simpa only [List.reverse_reverse, List.nil_append, List.append_nil,
    List.length_nil, Nat.zero_add] using h

theorem trimEnd_chars (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    trimEnd (encodeAll cs) = encodeAll ((cs.reverse.dropWhile isSpace).reverse) := by
  let r := cs.reverse
  let p := r.takeWhile isSpace
  let q := r.dropWhile isSpace
  have hpq : p ++ q = r := List.takeWhile_append_dropWhile
  have hcs : cs = q.reverse ++ p.reverse := by
    have hrev := congrArg List.reverse hpq
    dsimp only [r] at hrev
    rw [List.reverse_append, List.reverse_reverse] at hrev
    exact hrev.symm
  have htext : encodeAll cs = encodeAll q.reverse ++ encodeAll p.reverse := by
    rw [hcs, encodeAll_append]
  unfold trimEnd
  rw [trimRight_encodeAll cs valid, cut_zero]
  rw [htext]
  exact take_prefix (encodeAll q.reverse) (encodeAll p.reverse)

private theorem cut_encoded_middle (pre d rest : Bytes) :
    cut (pre ++ (d ++ rest)) pre.length (pre.length + d.length) = d := by
  unfold cut
  rw [drop_prefix pre (d ++ rest), Nat.add_sub_cancel_left, take_prefix]

theorem trim_chars (cs : List Nat) (valid : ∀ c ∈ cs, Scalar c) :
    trim (encodeAll cs) =
      encodeAll (((cs.dropWhile isSpace).reverse.dropWhile isSpace).reverse) := by
  let tk := cs.takeWhile isSpace
  let dp := cs.dropWhile isSpace
  have hcs_split : cs = tk ++ dp := (List.takeWhile_append_dropWhile).symm
  have hsplit : encodeAll cs = encodeAll tk ++ encodeAll dp := by
    rw [hcs_split, encodeAll_append]
  have hlen_split : tk.length + dp.length = cs.length := by
    have h := congrArg List.length (List.takeWhile_append_dropWhile (p := isSpace) (l := cs))
    rw [List.length_append] at h
    simpa only [tk, dp] using h
  have hleft : trimLeft (encodeAll cs) = (encodeAll tk).length := by
    dsimp only [tk]
    exact trimLeft_encodeAll cs valid
  have hmem_cs : ∀ c ∈ dp, c ∈ cs := by
    intro c hc
    have htk : tk ++ dp = cs := List.takeWhile_append_dropWhile
    rw [← htk]
    exact List.mem_append.mpr (Or.inr hc)
  have vrev : ∀ c ∈ dp.reverse, Scalar c := by
    intro c hc
    exact valid c (hmem_cs c (List.mem_reverse.mp hc))
  have hdp_le : dp.length ≤ (encodeAll cs).length := by
    have h1 : dp.length ≤ cs.length := by
      rw [← hlen_split]
      exact Nat.le_add_left dp.length tk.length
    exact Nat.le_trans h1 (length_encodeAll_ge cs)
  have hfuel : dp.reverse.length ≤ (encodeAll cs).length := by
    rw [List.length_reverse]
    exact hdp_le
  have hrr := trimRightFrom_encodeAll_aux dp.reverse vrev (encodeAll tk) []
    (encodeAll cs).length hfuel
  rw [List.reverse_reverse, List.append_nil] at hrr
  have hjoin : encodeAll tk ++ encodeAll dp = encodeAll cs := hsplit.symm
  rw [hjoin] at hrr
  let r2 := dp.reverse
  let p2 := r2.takeWhile isSpace
  let q2 := r2.dropWhile isSpace
  have hpq2 : p2 ++ q2 = r2 := List.takeWhile_append_dropWhile
  have hdp : dp = q2.reverse ++ p2.reverse := by
    have hrev := congrArg List.reverse hpq2
    dsimp only [r2] at hrev
    rw [List.reverse_append, List.reverse_reverse] at hrev
    exact hrev.symm
  have hdp_enc : encodeAll dp = encodeAll q2.reverse ++ encodeAll p2.reverse := by
    rw [hdp, encodeAll_append]
  unfold trim trimRight
  dsimp only
  rw [hleft, hrr, hsplit, hdp_enc]
  exact cut_encoded_middle (encodeAll tk) (encodeAll q2.reverse) (encodeAll p2.reverse)

end Formal.Proofs.Text
