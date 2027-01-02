import Formal.Spec.Tree

namespace Formal.Proofs.Tree

open Formal.Tree
open Formal.Layout (listAt?)

private theorem listAt?_cons_zero {α : Type} {x : α} {xs : List α} :
    listAt? (x :: xs) 0 = some x := rfl

private theorem listAt?_cons_succ {α : Type} {x : α} {xs : List α} {i : Nat} :
    listAt? (x :: xs) (i + 1) = listAt? xs i := rfl

private theorem listAt?_append {α : Type} : (a : List α) → ∀ (b : List α) (i : Nat),
      listAt? (a ++ b) i =
        if i < a.length then listAt? a i else listAt? b (i - a.length)
  | [], b, i => by
      change listAt? b i =
        if i < 0 then listAt? ([] : List α) i else listAt? b (i - 0)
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
            change listAt? (xs ++ b) j = listAt? xs j
            rw [listAt?_append xs b j, ite_eq_left hj]
          · have hnot : ¬ j + 1 < (x :: xs).length := by
              intro h
              simp only [List.length_cons] at h
              exact hj (Nat.lt_of_succ_lt_succ h)
            rw [ite_eq_right hnot]
            change listAt? (xs ++ b) j =
              listAt? b (j + 1 - (x :: xs).length)
            rw [listAt?_append xs b j, ite_eq_right hj]
            rw [List.length_cons, Nat.succ_sub_succ_eq_sub]

private theorem listAt?_eq_head?_drop {α : Type} (xs : List α) (i : Nat) :
    listAt? xs i = (xs.drop i).head? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j

private theorem listAt?_eq_none_of_length_le {α : Type} {xs : List α} {i : Nat}
    (h : xs.length ≤ i) : listAt? xs i = none := by
  rw [listAt?_eq_head?_drop]
  have hdrop : xs.drop i = [] := List.drop_of_length_le h
  rw [hdrop]
  rfl

private theorem listAt?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : listAt? xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil =>
      cases i with
      | zero => cases h
      | succ j => cases h
  | cons y rest ih =>
      cases i with
      | zero => exact Nat.succ_pos rest.length
      | succ j => exact Nat.succ_lt_succ (ih h)

private theorem listAt?_some_of_lt {α : Type} {xs : List α} {i : Nat}
    (h : i < xs.length) : ∃ x, listAt? xs i = some x := by
  induction xs generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons y rest ih =>
      cases i with
      | zero => exact ⟨y, rfl⟩
      | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ h
          rcases ih hj with ⟨x, hx⟩
          exact ⟨x, hx⟩

private theorem listAt?_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : listAt? xs i = some x) : x ∈ xs := by
  rw [listAt?_eq_head?_drop] at h
  rcases List.head?_eq_some_iff.mp h with ⟨tail, hdrop⟩
  have hx : x ∈ xs.drop i := by
    rw [hdrop]
    exact List.mem_cons_self
  exact List.mem_of_mem_drop hx

private theorem drop_eq_cons_of_listAt? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : listAt? xs i = some x) :
    xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil =>
      cases i with
      | zero => cases h
      | succ j => cases h
  | cons y rest ih =>
      cases i with
      | zero =>
          have hyx : y = x := Option.some.inj h
          subst x
          rfl
      | succ j =>
          exact ih h

private theorem listAt?_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    listAt? (xs.map f) i = Option.map f (listAt? xs i) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j

private theorem listAt?_set_self {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : i < xs.length) : listAt? (xs.set i a) i = some a := by
  induction xs generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons x rest ih =>
      cases i with
      | zero => rfl
      | succ j =>
          rw [List.set_cons_succ]
          exact ih (Nat.lt_of_succ_lt_succ h)

private theorem listAt?_set_ne {α : Type} (xs : List α) (i j : Nat) (a : α)
    (h : i ≠ j) : listAt? (xs.set i a) j = listAt? xs j := by
  induction xs generalizing i j with
  | nil =>
      rw [List.set_nil]
  | cons x rest ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl h
          | succ k =>
              rw [List.set_cons_zero]
              rfl
      | succ i' =>
          cases j with
          | zero =>
              rw [List.set_cons_succ]
              rfl
          | succ j' =>
              have hij : i' ≠ j' := fun heq => h (congrArg Nat.succ heq)
              rw [List.set_cons_succ]
              exact ih i' j' hij

private theorem mem_take_iff_listAt? {α : Type} {n : Nat} {l : List α} {a : α} :
    a ∈ l.take n ↔ ∃ i, i < n ∧ listAt? l i = some a := by
  induction l generalizing n with
  | nil =>
      constructor
      · intro h
        rw [List.take_nil] at h
        exact absurd h List.not_mem_nil
      · rintro ⟨i, _, hi⟩
        cases i <;> cases hi
  | cons x xs ih =>
      cases n with
      | zero =>
          constructor
          · intro h
            rw [List.take_zero] at h
            exact absurd h List.not_mem_nil
          · rintro ⟨i, hi, _⟩
            exact absurd hi (Nat.not_lt_zero i)
      | succ n =>
          constructor
          · intro h
            rw [List.take_succ_cons] at h
            rcases List.mem_cons.mp h with hx | hxs
            · subst hx
              exact ⟨0, Nat.succ_pos n, rfl⟩
            · rcases ih.mp hxs with ⟨i, hi, hget⟩
              exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩
          · rintro ⟨i, hi, hget⟩
            cases i with
            | zero =>
                have hx : x = a := Option.some.inj hget
                subst hx
                rw [List.take_succ_cons]
                exact List.mem_cons.mpr (Or.inl rfl)
            | succ j =>
                have hj : j < n := Nat.lt_of_succ_lt_succ hi
                rw [List.take_succ_cons]
                exact List.mem_cons_of_mem x
                  (ih.mpr ⟨j, hj, hget⟩)

private theorem take_append_listAt? {α : Type} {l : List α} {i : Nat} {x : α}
    (h : listAt? l i = some x) :
    l.take i ++ [x] = l.take (i + 1) := by
  induction l generalizing i with
  | nil =>
      cases i with
      | zero => cases h
      | succ j => cases h
  | cons y rest ih =>
      cases i with
      | zero =>
          have hyx : y = x := Option.some.inj h
          subst x
          rfl
      | succ j =>
          rw [List.take_succ_cons, List.take_succ_cons, List.cons_append]
          exact congrArg (List.cons y) (ih h)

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

private theorem pairwise_of_listAt? {α : Type} {R : α → α → Prop} {es : List α}
    (h : List.Pairwise R es) :
    ∀ {i j : Nat} {a b : α}, i < j →
      listAt? es i = some a → listAt? es j = some b → R a b := by
  induction es with
  | nil =>
      intro i j a b _ hi _
      cases i <;> cases hi
  | cons x rest ih =>
      intro i j a b hij hi hj
      rcases List.pairwise_cons.mp h with ⟨hhead, htail⟩
      cases i with
      | zero =>
          have hax : x = a := Option.some.inj hi
          subst a
          cases j with
          | zero => exact absurd hij (Nat.lt_irrefl 0)
          | succ k =>
              exact hhead b (listAt?_mem hj)
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
              exact ih htail hij' hi hj


private theorem good_total {α : Type} : ∀ {h low : Nat} {n : Node α h},
    Good h low n → total h n = (toList h n).length
  | 0, _, _, good => by
      rcases good with ⟨_, _, htot⟩
      exact htot
  | _ + 1, _, _, good => by
      rcases good with ⟨_, _, _, htot, _⟩
      exact htot

private theorem good_inner_kids_len {α : Type} {h low : Nat} {n : Node α (h + 1)}
    (good : Good (h + 1) low n) :
    (Inner.kids n).length = (Inner.entries n).length + 1 := by
  rcases good with ⟨_, _, hlen, _, _⟩
  exact hlen

private theorem good_inner_kid {α : Type} {h low : Nat} {n : Node α (h + 1)}
    (good : Good (h + 1) low n) {kid : Node α h} (hmem : kid ∈ Inner.kids n) :
    Good h (least - 1) kid := by
  rcases good with ⟨_, _, _, _, hall⟩
  exact hall kid hmem

private theorem good_mono {α : Type} : ∀ {h low low' : Nat} {n : Node α h},
    low ≤ low' → Good h low' n → Good h low n
  | 0, _, _, _, hle, good => by
      rcases good with ⟨h1, h2, h3⟩
      exact ⟨Nat.le_trans hle h1, h2, h3⟩
  | _ + 1, _, _, _, hle, good => by
      rcases good with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨Nat.le_trans hle h1, h2, h3, h4, h5⟩

private theorem good_count_le {α : Type} : ∀ {h low : Nat} {n : Node α h},
    Good h low n → count h n ≤ most
  | 0, _, _, good => good.2.1
  | _ + 1, _, _, good => good.2.1

private theorem good_count_ge {α : Type} : ∀ {h low : Nat} {n : Node α h},
    Good h low n → low ≤ count h n
  | 0, _, _, good => good.1
  | _ + 1, _, _, good => good.1

private theorem listAt?_weave_left {α : Type} (kid : List α) (kids : List (List α))
    (e : α) (es : List α) (rank : Nat) (h : rank < kid.length) :
    (listAt? ((weave (kid :: kids) (e :: es))) (rank)) = (listAt? (kid) (rank)) := by
  rw [show weave (kid :: kids) (e :: es) = kid ++ (e :: weave kids es) from rfl]
  rw [listAt?_append, ite_eq_left h]

private theorem listAt?_weave_entry {α : Type} (kid : List α) (kids : List (List α))
    (e : α) (es : List α) :
    (listAt? ((weave (kid :: kids) (e :: es))) (kid.length)) = some e := by
  rw [show weave (kid :: kids) (e :: es) = kid ++ (e :: weave kids es) from rfl]
  rw [listAt?_append, ite_eq_right (Nat.lt_irrefl kid.length), Nat.sub_self]
  rw [listAt?_cons_zero]

private theorem listAt?_weave_right {α : Type} (kid : List α) (kids : List (List α))
    (e : α) (es : List α) (r : Nat) :
    (listAt? ((weave (kid :: kids) (e :: es))) (kid.length + 1 + r)) = (listAt? ((weave kids es)) (r)) := by
  rw [show weave (kid :: kids) (e :: es) = kid ++ (e :: weave kids es) from rfl]
  have hnot : ¬ kid.length + 1 + r < kid.length :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right kid.length 1)
      (Nat.le_add_right (kid.length + 1) r))
  rw [listAt?_append, ite_eq_right hnot]
  have hsub : (kid.length + 1 + r) - kid.length = 1 + r := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [hsub, Nat.add_comm 1 r, listAt?_cons_succ]

private theorem listAt?_weave_nil {α : Type} (kid : List α) (kids : List (List α))
    (rank : Nat) :
    (listAt? ((weave (kid :: kids) ([] : List α))) (rank)) = (listAt? (kid) (rank)) := by
  rw [show weave (kid :: kids) ([] : List α) = kid from rfl]

private theorem weave_length {α : Type} : ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length + 1 →
    (weave ks es).length = es.length + (ks.map List.length).sum
  | [], es, hlen => by
      simp only [List.length_nil] at hlen
      exact absurd hlen.symm (Nat.succ_ne_zero es.length)
  | kid :: rest, [], hlen => by
      have hrest : rest = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hrest
      simp only [weave, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero]
  | kid :: rest, e :: restE, hlen => by
      have hrest_len : rest.length = restE.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      have ih := weave_length rest restE hrest_len
      rw [show weave (kid :: rest) (e :: restE) =
        kid ++ (e :: weave rest restE) from rfl]
      rw [List.length_append, List.length_cons, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem weave_equal_length {α : Type} : ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length →
    (weave ks es).length = es.length + (ks.map List.length).sum
  | [], es, hlen => by
      have hes : es = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hes
      rfl
  | _ :: _, [], hlen => by cases hlen
  | kid :: rest, e :: restE, hlen => by
      have hrest_len : rest.length = restE.length := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      have ih := weave_equal_length rest restE hrest_len
      rw [show weave (kid :: rest) (e :: restE) =
        kid ++ (e :: weave rest restE) from rfl]
      rw [List.length_append, List.length_cons, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem weave_take_drop {α : Type} : ∀ (i : Nat) (ks : List (List α))
    (es : List α), ks.length = es.length + 1 → i ≤ es.length →
    weave ks es = weave (ks.take i) (es.take i) ++ weave (ks.drop i) (es.drop i)
  | 0, ks, es, hlen, hi => by
      simp only [List.take_zero, List.drop_zero]
      rw [show weave ([] : List (List α)) [] = [] from rfl, List.nil_append]
  | i + 1, ks, es, hlen, hi => by
      cases ks with
      | nil =>
          simp only [List.length_nil, Nat.add_one] at hlen
          exact False.elim (Nat.succ_ne_zero es.length hlen.symm)
      | cons kid rest =>
          cases es with
          | nil => exact False.elim (Nat.not_succ_le_zero i hi)
          | cons e restE =>
              have hlen_rest : rest.length = restE.length + 1 := by
                simp only [List.length_cons] at hlen
                exact Nat.succ.inj hlen
              have hi_rest : i ≤ restE.length := Nat.le_of_succ_le_succ hi
              have ih := weave_take_drop i rest restE hlen_rest hi_rest
              simp only [List.take_succ_cons, List.drop_succ_cons]
              rw [show weave (kid :: rest) (e :: restE) =
                kid ++ (e :: weave rest restE) from rfl]
              rw [show weave (kid :: rest.take i) (e :: restE.take i) =
                kid ++ (e :: weave (rest.take i) (restE.take i)) from rfl]
              rw [ih, List.append_assoc, List.cons_append]

private theorem weave_entry_listAt? {α : Type} : ∀ (i : Nat) (ks : List (List α))
    (es : List α) (kid : List α), ks.length = es.length + 1 → i < es.length →
    (listAt? (ks) (i)) = some kid →
    (listAt? ((weave ks es)) (i + ((ks.take i).map List.length).sum + kid.length)) = (listAt? (es) (i))
  | 0, ks, es, kid, hlen, hi, hget => by
      cases es with
      | nil => exact absurd hi (Nat.not_lt_zero _)
      | cons e restE =>
          cases ks with
          | nil => cases hlen
          | cons kid0 restK =>
              have h0 : (listAt? ((kid0 :: restK)) (0)) = some kid0 := listAt?_cons_zero
              rw [h0] at hget
              have hEq : kid0 = kid := Option.some.inj hget
              subst kid
              simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
              rw [listAt?_weave_entry kid0 restK e restE]
              rfl
  | i + 1, ks, es, kid, hlen, hi, hget => by
      cases es with
      | nil => exact absurd hi (Nat.not_lt_zero _)
      | cons e restE =>
          cases ks with
          | nil => cases hlen
          | cons kid0 restK =>
              have hlen_rest : restK.length = restE.length + 1 := by
                simp only [List.length_cons] at hlen
                exact Nat.succ.inj hlen
              have hi_rest : i < restE.length := by
                simp only [List.length_cons] at hi
                exact Nat.lt_of_succ_lt_succ hi
              have hget_rest : (listAt? (restK) (i)) = some kid := by
                rw [listAt?_cons_succ] at hget
                exact hget
              have ih := weave_entry_listAt? i restK restE kid hlen_rest hi_rest hget_rest
              have hidx : i + 1 + (((kid0 :: restK).take (i + 1)).map List.length).sum +
                    kid.length =
                  kid0.length + 1 +
                    (i + ((restK.take i).map List.length).sum + kid.length) := by
                simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
                simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              rw [hidx, listAt?_weave_right kid0 restK e restE, ih]
              rw [listAt?_cons_succ]

private theorem weave_child_listAt? {α : Type} : ∀ (i : Nat) (ks : List (List α))
    (es : List α) (kid : List α), ks.length = es.length + 1 → i ≤ es.length →
    (listAt? (ks) (i)) = some kid → ∀ j < kid.length,
    (listAt? ((weave ks es)) (i + ((ks.take i).map List.length).sum + j)) = (listAt? (kid) (j))
  | i, ks, es, kid, hlen, hi, hget, j, hj => by
      have hi_ks : i < ks.length := listAt?_some_lt hget
      have htake_ks_len : (ks.take i).length = i := by
        rw [List.length_take]
        exact Nat.min_eq_left (Nat.le_of_lt hi_ks)
      have htake_es_len : (es.take i).length = i := by
        rw [List.length_take]
        exact Nat.min_eq_left hi
      have htake_eq : (ks.take i).length = (es.take i).length := by
        rw [htake_ks_len, htake_es_len]
      have hP_len : (weave (ks.take i) (es.take i)).length =
          i + ((ks.take i).map List.length).sum := by
        rw [weave_equal_length (ks.take i) (es.take i) htake_eq]
        rw [htake_es_len]
      have hsplit := weave_take_drop i ks es hlen hi
      have hdrop_ks : ks.drop i = kid :: ks.drop (i + 1) :=
        drop_eq_cons_of_listAt? hget
      rw [hsplit, hdrop_ks]
      by_cases hlt : i < es.length
      · rcases listAt?_some_of_lt hlt with ⟨ei, hget_ei⟩
        have hdrop_es : es.drop i = ei :: es.drop (i + 1) :=
          drop_eq_cons_of_listAt? hget_ei
        rw [hdrop_es]
        have hadd : i + ((ks.take i).map List.length).sum + j =
            (weave (ks.take i) (es.take i)).length + j := by
          rw [hP_len]
        rw [hadd, listAt?_append]
        have hnot : ¬ (weave (ks.take i) (es.take i)).length + j <
            (weave (ks.take i) (es.take i)).length :=
          Nat.not_lt.mpr (Nat.le_add_right _ j)
        rw [ite_eq_right hnot, Nat.add_sub_cancel_left]
        exact listAt?_weave_left kid (ks.drop (i + 1)) ei
          (es.drop (i + 1)) j hj
      · have heq : i = es.length := Nat.le_antisymm hi (Nat.le_of_not_lt hlt)
        have hdrop_tail : ks.drop (i + 1) = [] := by
          apply List.drop_of_length_le
          rw [hlen, ← heq]
          exact Nat.le_refl _
        have hes_drop : es.drop i = [] := by
          rw [heq]
          exact List.drop_length
        rw [hdrop_tail, hes_drop]
        have hadd : i + ((ks.take i).map List.length).sum + j =
            (weave (ks.take i) (es.take i)).length + j := by
          rw [hP_len]
        rw [hadd, listAt?_append]
        have hnot : ¬ (weave (ks.take i) (es.take i)).length + j <
            (weave (ks.take i) (es.take i)).length :=
          Nat.not_lt.mpr (Nat.le_add_right _ j)
        rw [ite_eq_right hnot, Nat.add_sub_cancel_left]
        rfl

private theorem childAt_weave {α : Type} : ∀ (ks : List (List α)) (es : List α)
    (rank : Nat), ks.length = es.length + 1 →
    rank < (weave ks es).length →
    let p := childAt (ks.map List.length) rank
    p.1 < ks.length ∧
      (∀ kid : List α, (listAt? (ks) (p.1)) = some kid →
        p.2 ≤ kid.length ∧
        (p.2 < kid.length → (listAt? ((weave ks es)) (rank)) = (listAt? (kid) (p.2))) ∧
        (p.2 = kid.length → p.1 < es.length ∧
          (listAt? ((weave ks es)) (rank)) = (listAt? (es) (p.1)))) := by
  intro ks
  induction ks with
  | nil =>
      intro es rank hlen
      simp only [List.length_nil] at hlen
      exact absurd hlen.symm (Nat.succ_ne_zero es.length)
  | cons kid rest ih =>
      intro es rank hlen hrank
      cases es with
      | nil =>
          have hrest : rest = [] := by
            simp only [List.length_cons, List.length_nil] at hlen
            exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
          subst hrest
          have hrank_kid : rank < kid.length := hrank
          have hnot : ¬ rank > kid.length := Nat.not_lt.mpr (Nat.le_of_lt hrank_kid)
          have hp : childAt ((kid :: []).map List.length) rank = (0, rank) := by
            simp only [List.map_cons, List.map_nil, childAt, hnot, ite_false]
          constructor
          · rw [hp]
            exact Nat.succ_pos _
          · intro kid' hget
            rw [hp] at hget ⊢
            dsimp only at hget ⊢
            have hkid : kid = kid' := by
              have h0 : (listAt? ((kid :: ([] : List (List α)))) (0)) = some kid :=
                listAt?_cons_zero
              rw [h0] at hget
              exact Option.some.inj hget
            subst kid'
            refine ⟨Nat.le_of_lt hrank_kid, ?_, ?_⟩
            · intro _
              exact listAt?_weave_nil kid [] rank
            · intro heq
              exfalso
              rw [heq] at hrank_kid
              exact Nat.lt_irrefl kid.length hrank_kid
      | cons e restE =>
          have hrest_len : rest.length = restE.length + 1 := by
            simp only [List.length_cons] at hlen
            exact Nat.succ.inj hlen
          by_cases hgt : rank > kid.length
          · let r := rank - (kid.length + 1)
            have hle : kid.length + 1 ≤ rank := Nat.succ_le_of_lt hgt
            have hrank_eq : rank = kid.length + 1 + r := by
              dsimp only [r]
              exact (Nat.add_sub_of_le hle).symm
            have hrank_tail : r < (weave rest restE).length := by
              have hlen_w : (weave (kid :: rest) (e :: restE)).length =
                  kid.length + 1 + (weave rest restE).length := by
                rw [show weave (kid :: rest) (e :: restE) =
                  kid ++ (e :: weave rest restE) from rfl]
                simp only [List.length_append, List.length_cons]
                simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              rw [hlen_w, hrank_eq] at hrank
              exact Nat.lt_of_add_lt_add_left hrank
            let p' := childAt (rest.map List.length) r
            have ihres := ih restE r hrest_len hrank_tail
            dsimp only at ihres
            have hp'i : p'.1 < rest.length := ihres.1
            have hp'kid : ∀ kid : List α, (listAt? (rest) (p'.1)) = some kid →
                p'.2 ≤ kid.length ∧
                (p'.2 < kid.length → (listAt? ((weave rest restE)) (r)) = (listAt? (kid) (p'.2))) ∧
                (p'.2 = kid.length → p'.1 < restE.length ∧
                  (listAt? ((weave rest restE)) (r)) = (listAt? (restE) (p'.1))) := ihres.2
            have hpstep : childAt ((kid :: rest).map List.length) rank =
                (p'.1 + 1, p'.2) := by
              simp only [List.map_cons]
              rw [show childAt (kid.length :: rest.map List.length) rank =
                  if rank > kid.length then
                    let q := childAt (rest.map List.length) (rank - (kid.length + 1))
                    (q.1 + 1, q.2)
                  else (0, rank) from rfl]
              rw [ite_eq_left hgt]
            constructor
            · rw [hpstep]
              dsimp only
              rw [List.length_cons]
              exact Nat.succ_lt_succ hp'i
            · intro kid' hget
              rw [hpstep] at hget ⊢
              dsimp only at hget ⊢
              rw [listAt?_cons_succ] at hget
              rcases hp'kid kid' hget with ⟨hle_len, hlt_eq, heq_entry⟩
              refine ⟨hle_len, ?_, ?_⟩
              · intro hlt
                rw [hrank_eq, listAt?_weave_right kid rest e restE r]
                exact hlt_eq hlt
              · intro heq
                rcases heq_entry heq with ⟨hi, hval⟩
                refine ⟨Nat.succ_lt_succ hi, ?_⟩
                rw [hrank_eq, listAt?_weave_right kid rest e restE r, hval]
                rw [listAt?_cons_succ]
          · have hle_kid : rank ≤ kid.length := Nat.le_of_not_lt hgt
            have hp : childAt ((kid :: rest).map List.length) rank = (0, rank) := by
              simp only [List.map_cons]
              rw [show childAt (kid.length :: rest.map List.length) rank =
                  if rank > kid.length then
                    let q := childAt (rest.map List.length) (rank - (kid.length + 1))
                    (q.1 + 1, q.2)
                  else (0, rank) from rfl]
              rw [ite_eq_right hgt]
            constructor
            · rw [hp]
              exact Nat.succ_pos _
            · intro kid' hget
              rw [hp] at hget ⊢
              dsimp only at hget ⊢
              have h0 : (listAt? ((kid :: rest)) (0)) = some kid := listAt?_cons_zero
              rw [h0] at hget
              have hkid : kid = kid' := Option.some.inj hget
              subst kid'
              refine ⟨hle_kid, ?_, ?_⟩
              · intro hlt
                exact listAt?_weave_left kid rest e restE rank hlt
              · intro heq
                refine ⟨Nat.succ_pos restE.length, ?_⟩
                rw [heq, listAt?_weave_entry kid rest e restE]
                rfl

private theorem childAt_weave_end {α : Type} :
    ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length + 1 →
    ∃ kid, (listAt? (ks) (es.length)) = some kid ∧
      childAt (ks.map List.length) (weave ks es).length =
        (es.length, kid.length)
  | [], es, hlen => by
      simp only [List.length_nil] at hlen
      exact False.elim (absurd hlen.symm (Nat.succ_ne_zero es.length))
  | kid0 :: rest, [], hlen => by
      have hrest : rest = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hrest
      refine ⟨kid0, ?_, ?_⟩
      · rfl
      · have hnot : ¬ kid0.length > kid0.length := Nat.lt_irrefl _
        simp only [weave, List.length_nil, List.map_cons, List.map_nil,
          childAt, hnot, ite_false]
  | kid0 :: rest, e0 :: restE, hlen => by
      have hlen_rest : rest.length = restE.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      rcases childAt_weave_end rest restE hlen_rest with ⟨kid, hget, hchild⟩
      have hget_full : (listAt? ((kid0 :: rest)) ((e0 :: restE).length)) = some kid := by
        simp only [List.length_cons]
        rw [listAt?_cons_succ]
        exact hget
      refine ⟨kid, hget_full, ?_⟩
      have hgt : (weave (kid0 :: rest) (e0 :: restE)).length > kid0.length := by
        have hlenW : (weave (kid0 :: rest) (e0 :: restE)).length =
            kid0.length + 1 + (weave rest restE).length := by
          rw [show weave (kid0 :: rest) (e0 :: restE) =
            kid0 ++ (e0 :: weave rest restE) from rfl]
          simp only [List.length_append, List.length_cons]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        rw [hlenW]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self kid0.length)
          (Nat.le_add_right (kid0.length + 1) _)
      -- evaluate childAt
      have hstep : childAt ((kid0 :: rest).map List.length)
          (weave (kid0 :: rest) (e0 :: restE)).length =
          let p := childAt (rest.map List.length)
            ((weave (kid0 :: rest) (e0 :: restE)).length -
              (kid0.length + 1))
          (p.1 + 1, p.2) := by
        simp only [List.map_cons]
        rw [show childAt (kid0.length :: rest.map List.length)
            (weave (kid0 :: rest) (e0 :: restE)).length =
            if (weave (kid0 :: rest) (e0 :: restE)).length > kid0.length then
              let p := childAt (rest.map List.length)
                ((weave (kid0 :: rest) (e0 :: restE)).length -
                  (kid0.length + 1))
              (p.1 + 1, p.2)
            else (0, (weave (kid0 :: rest) (e0 :: restE)).length) from rfl]
        rw [ite_eq_left hgt]
      rw [hstep, List.length_cons]
      have hsub : (weave (kid0 :: rest) (e0 :: restE)).length -
          (kid0.length + 1) = (weave rest restE).length := by
        have hlenW : (weave (kid0 :: rest) (e0 :: restE)).length =
            kid0.length + 1 + (weave rest restE).length := by
          rw [show weave (kid0 :: rest) (e0 :: restE) =
            kid0 ++ (e0 :: weave rest restE) from rfl]
          simp only [List.length_append, List.length_cons]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        rw [hlenW, Nat.add_sub_cancel_left]
      rw [hsub, hchild]

private theorem listAt?_nil_nat {α : Type} (i : Nat) :
    (listAt? (([] : List α)) (i)) = none := by
  cases i <;> rfl

private theorem atRank_inner_unfold {α : Type} (h : Nat) (n : Node α (h + 1))
    (rank : Nat) :
    atRank (h + 1) n rank =
      (let p := childAt ((Inner.kids n).map (total h)) rank
       match (listAt? ((Inner.kids n)) (p.1)) with
       | none => none
       | some kid =>
         if p.2 = total h kid then (listAt? ((Inner.entries n)) (p.1))
         else atRank h kid p.2) := by
  rw [atRank.eq_2]
  cases h : childAt ((Inner.kids n).map (total h)) rank with
  | mk i inside =>
      dsimp only
      cases hk : (listAt? ((Inner.kids n)) (i)) with
      | none => rfl
      | some kid => rfl

private theorem atRank_eq_toList {α : Type} : ∀ (h : Nat) (n : Node α h)
    (low rank : Nat), Good h low n → rank < total h n →
    atRank h n rank = (listAt? ((toList h n)) (rank))
  | 0, n, _, _, _, _ => rfl
  | h + 1, n, low, rank, good, hrank => by
      let kids := Inner.kids n
      let es := Inner.entries n
      let ks := kids.map (toList h)
      have hlen_kids : kids.length = es.length + 1 := good_inner_kids_len good
      have hlen_ks : ks.length = es.length + 1 := by
        dsimp only [ks]
        rw [List.length_map]
        exact hlen_kids
      have hrankList : rank < (weave ks es).length := by
        have htot := good_total good
        have : rank < (toList (h + 1) n).length := by
          rw [← htot]
          exact hrank
        exact this
      let p := childAt (ks.map List.length) rank
      have hspec := childAt_weave ks es rank hlen_ks hrankList
      dsimp only at hspec
      have hspec1 : p.1 < ks.length := hspec.1
      have hspec2 : ∀ kid : List α, (listAt? (ks) (p.1)) = some kid →
          p.2 ≤ kid.length ∧
          (p.2 < kid.length → (listAt? ((weave ks es)) (rank)) = (listAt? (kid) (p.2))) ∧
          (p.2 = kid.length → p.1 < es.length ∧
            (listAt? ((weave ks es)) (rank)) = (listAt? (es) (p.1))) := hspec.2
      have hmap : ks.map List.length = kids.map (total h) := by
        dsimp only [ks]
        rw [List.map_map]
        apply List.map_congr_left
        intro kid hmem
        exact (good_total (good_inner_kid good hmem)).symm
      have hchildEq : childAt (kids.map (total h)) rank = p := by
        dsimp only [p]
        rw [← hmap]
      have hlen_ks_kids : ks.length = kids.length := by
        dsimp only [ks]
        rw [List.length_map]
      have hpKids : p.1 < kids.length := by
        rw [← hlen_ks_kids]
        exact hspec1
      rcases listAt?_some_of_lt hpKids with ⟨kid, hgetKids⟩
      have hnodeMem : kid ∈ kids := listAt?_mem hgetKids
      have hgoodKid : Good h (least - 1) kid :=
        good_inner_kid good hnodeMem
      have htotKid : total h kid = (toList h kid).length :=
        good_total hgoodKid
      have hgetKs : listAt? ks p.1 = some (toList h kid) := by
        dsimp only [ks]
        rw [listAt?_map, hgetKids]
        rfl
      have hspecKid := hspec2 (toList h kid) hgetKs
      rw [atRank_inner_unfold h n rank]
      dsimp only
      rw [hchildEq]
      change (match listAt? kids p.1 with
        | none => none
        | some kid =>
          if p.2 = total h kid then listAt? es p.1 else atRank h kid p.2) =
        listAt? (toList (h + 1) n) rank
      rw [hgetKids]
      dsimp only
      by_cases hEqTot : p.2 = total h kid
      · rw [ite_eq_left hEqTot]
        have hEqList : p.2 = (toList h kid).length := by
          rw [← htotKid]
          exact hEqTot
        exact (hspecKid.2.2 hEqList).2.symm
      · rw [ite_eq_right hEqTot]
        have hltList : p.2 < (toList h kid).length :=
          Nat.lt_of_le_of_ne hspecKid.1 (fun h => hEqTot (by rw [htotKid]; exact h))
        have hltTot : p.2 < total h kid := by
          rw [htotKid]
          exact hltList
        rw [atRank_eq_toList h kid (least - 1) p.2 hgoodKid hltTot]
        exact (hspecKid.2.1 hltList).symm

theorem at_list {α : Type} (tree : Tree α) (rank : Nat) (good : tree.Good) :
    tree.at rank = Formal.Layout.listAt? tree.list rank := by
  cases tree with
  | empty =>
      dsimp only [Tree.at, Tree.list]
      exact (listAt?_nil_nat rank).symm
  | root h n =>
      dsimp only [Tree.at, Tree.list]
      by_cases hlt : rank < total h n
      · rw [ite_eq_left hlt]
        exact atRank_eq_toList h n 1 rank good hlt
      · rw [ite_eq_right hlt]
        have hge : (toList h n).length ≤ rank := by
          have h := Nat.le_of_not_lt hlt
          rwa [good_total good] at h
        exact (listAt?_eq_none_of_length_le hge).symm

private theorem weave_take_length {α : Type} (i : Nat) (ks : List (List α))
    (es : List α) (hlen : ks.length = es.length + 1) (hi : i ≤ es.length) :
    (weave (ks.take i) (es.take i)).length =
      i + ((ks.take i).map List.length).sum := by
  have htake_es : (es.take i).length = i := by
    rw [List.length_take]
    exact Nat.min_eq_left hi
  have htake_ks : (ks.take i).length = i := by
    rw [List.length_take]
    apply Nat.min_eq_left
    rw [hlen]
    exact Nat.le_trans hi (Nat.le_succ es.length)
  have heq : (ks.take i).length = (es.take i).length := by
    rw [htake_ks, htake_es]
  rw [weave_equal_length (ks.take i) (es.take i) heq, htake_es]

private theorem weave_child_end_le_length {α : Type} : ∀ (i : Nat)
    (ks : List (List α)) (es : List α) (kid : List α),
    ks.length = es.length + 1 → i ≤ es.length → listAt? ks i = some kid →
    i + ((ks.take i).map List.length).sum + kid.length ≤ (weave ks es).length := by
  intro i ks es kid hlen hi hget
  have hdrop_ks : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hget
  by_cases hlt : i < es.length
  · have hget_i := weave_entry_listAt? i ks es kid hlen hlt hget
    rcases listAt?_some_of_lt hlt with ⟨x, hget_es_i⟩
    rw [hget_es_i] at hget_i
    have hltlen := listAt?_some_lt hget_i
    exact Nat.le_of_lt hltlen
  · have heq : i = es.length := Nat.le_antisymm hi (Nat.le_of_not_lt hlt)
    have hdrop_tail : ks.drop (i + 1) = [] := by
      apply List.drop_of_length_le
      rw [hlen, ← heq]
      exact Nat.le_refl _
    have hes_drop : es.drop i = [] := by
      rw [heq]
      exact List.drop_length
    have hsplit := weave_take_drop i ks es hlen hi
    rw [hdrop_ks, hdrop_tail, hes_drop] at hsplit
    have hP_len := weave_take_length i ks es hlen hi
    have htotal : (weave ks es).length =
        i + ((ks.take i).map List.length).sum + kid.length := by
      rw [hsplit, List.length_append, hP_len]
      rw [show (weave [kid] ([] : List α)).length = kid.length from rfl]
    exact Nat.le_of_eq htotal.symm

private def afterWeave {α : Type} (ks : List (List α)) (es : List α) : List α :=
  match es with
  | [] => []
  | e :: rest => e :: weave ks rest

private theorem weave_cons_eq {α : Type} (kid : List α) (ks : List (List α))
    (es : List α) :
    weave (kid :: ks) es = kid ++ afterWeave ks es := by
  cases es with
  | nil =>
      simp only [weave, afterWeave, List.append_nil]
  | cons e rest => rfl

private theorem weave_split_child_eq {α : Type} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kid left right : List α)
      (mid : α),
    ks.length = es.length + 1 → i ≤ es.length → (listAt? (ks) (i)) = some kid →
    kid = left ++ mid :: right →
    weave ((ks.take i) ++ left :: right :: (ks.drop (i + 1)))
        ((es.take i) ++ mid :: (es.drop i)) =
      weave ks es
  | 0, ks, es, kid, left, right, mid, hlen, hi, hget, hkid => by
      cases ks with
      | nil => cases hget
      | cons kid0 rest =>
          rw [listAt?_cons_zero] at hget
          have hEq : kid0 = kid := Option.some.inj hget
          have hkid' : kid0 = left ++ mid :: right := by
            rw [hEq]
            exact hkid
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            List.drop_succ_cons, List.drop_zero]
          rw [weave_cons_eq left (right :: rest) (mid :: es),
            weave_cons_eq kid0 rest es, hkid']
          rw [show afterWeave (right :: rest) (mid :: es) =
            mid :: weave (right :: rest) es from rfl]
          rw [weave_cons_eq right rest es]
          simp only [List.append_assoc, List.cons_append]
  | i + 1, ks, es, kid, left, right, mid, hlen, hi, hget, hkid => by
      cases ks with
      | nil => cases hlen
      | cons kid0 rest =>
          cases es with
          | nil => exact absurd hi (Nat.not_lt_zero _)
          | cons e0 restE =>
              have hlen_rest : rest.length = restE.length + 1 := by
                simp only [List.length_cons] at hlen
                exact Nat.succ.inj hlen
              have hi_rest : i ≤ restE.length := by
                simp only [List.length_cons] at hi
                exact Nat.le_of_succ_le_succ hi
              have hget_rest : (listAt? (rest) (i)) = some kid := by
                rw [listAt?_cons_succ] at hget
                exact hget
              have ih := weave_split_child_eq i rest restE kid left right mid
                hlen_rest hi_rest hget_rest hkid
              simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
              rw [show weave (kid0 :: (rest.take i ++ left :: right :: rest.drop (i + 1)))
                    (e0 :: (restE.take i ++ mid :: restE.drop i)) =
                    kid0 ++ e0 :: weave (rest.take i ++ left :: right :: rest.drop (i + 1))
                      (restE.take i ++ mid :: restE.drop i) from rfl]
              rw [show weave (kid0 :: rest) (e0 :: restE) =
                    kid0 ++ e0 :: weave rest restE from rfl]
              rw [ih]

private theorem weave_merge_child_eq {α : Type} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kidA kidB joined : List α)
      (e : α),
    ks.length = es.length + 1 → i < es.length → (listAt? (ks) (i)) = some kidA →
    (listAt? (ks) (i + 1)) = some kidB → (listAt? (es) (i)) = some e → joined = kidA ++ e :: kidB →
    weave ((ks.take i) ++ joined :: (ks.drop (i + 2)))
        ((es.take i) ++ (es.drop (i + 1))) =
      weave ks es
  | 0, ks, es, kidA, kidB, joined, e, hlen, hi, hgetA, hgetB, hgetE, hjoin => by
      cases ks with
      | nil => cases hgetA
      | cons kid0 rest =>
          rw [listAt?_cons_zero] at hgetA
          have hEqA : kid0 = kidA := Option.some.inj hgetA
          have hgetB' : (listAt? (rest) (0)) = some kidB := by
            simpa only [show (0 : Nat) + 1 = 1 from rfl, listAt?_cons_succ] using hgetB
          cases rest with
          | nil => cases hgetB'
          | cons kid1 restK =>
              rw [listAt?_cons_zero] at hgetB'
              have hEqB : kid1 = kidB := Option.some.inj hgetB'
              cases es with
              | nil => exact absurd hi (Nat.not_lt_zero _)
              | cons e0 restE =>
                  rw [listAt?_cons_zero] at hgetE
                  have hEqE : e0 = e := Option.some.inj hgetE
                  have hjoin' : joined = kid0 ++ e0 :: kid1 := by
                    rw [hjoin, ← hEqA, ← hEqE, ← hEqB]
                  simp only [List.take_zero, List.drop_zero, List.nil_append,
                    List.drop_succ_cons, List.drop_zero]
                  rw [weave_cons_eq joined restK restE, hjoin']
                  rw [show weave (kid0 :: kid1 :: restK) (e0 :: restE) =
                    kid0 ++ e0 :: weave (kid1 :: restK) restE from rfl]
                  rw [weave_cons_eq kid1 restK restE]
                  simp only [List.append_assoc, List.cons_append]
  | i + 1, ks, es, kidA, kidB, joined, e, hlen, hi, hgetA, hgetB, hgetE, hjoin => by
      cases ks with
      | nil => cases hlen
      | cons kid0 restK =>
          cases es with
          | nil => exact absurd hi (Nat.not_lt_zero _)
          | cons e0 restE =>
              have hlen_rest : restK.length = restE.length + 1 := by
                simp only [List.length_cons] at hlen
                exact Nat.succ.inj hlen
              have hi_rest : i < restE.length := by
                simp only [List.length_cons] at hi
                exact Nat.lt_of_succ_lt_succ hi
              have hgetA_rest : (listAt? (restK) (i)) = some kidA := by
                simpa only [listAt?_cons_succ] using hgetA
              have hgetB_rest : (listAt? (restK) (i + 1)) = some kidB := by
                simpa only [listAt?_cons_succ] using hgetB
              have hgetE_rest : (listAt? (restE) (i)) = some e := by
                simpa only [listAt?_cons_succ] using hgetE
              have ih := weave_merge_child_eq i restK restE kidA kidB joined e
                hlen_rest hi_rest hgetA_rest hgetB_rest hgetE_rest hjoin
              simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
              rw [show weave (kid0 :: (restK.take i ++ joined :: restK.drop (i + 2)))
                    (e0 :: (restE.take i ++ restE.drop (i + 1))) =
                    kid0 ++ e0 :: weave (restK.take i ++ joined :: restK.drop (i + 2))
                      (restE.take i ++ restE.drop (i + 1)) from rfl]
              rw [show weave (kid0 :: restK) (e0 :: restE) =
                    kid0 ++ e0 :: weave restK restE from rfl]
              rw [ih]

private theorem take_prefix {α : Type} (a b : List α) :
    (a ++ b).take a.length = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change (x :: (xs ++ b)).take (xs.length + 1) = x :: xs
      rw [List.take_succ_cons]
      exact congrArg (List.cons x) ih

private theorem drop_prefix {α : Type} (a b : List α) :
    (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      change (x :: (xs ++ b)).drop (xs.length + 1) = b
      rw [List.drop_succ_cons]
      exact ih

private theorem set_take {α : Type} : ∀ (i : Nat) (xs : List α) (x : α),
    (xs.set i x).take i = xs.take i
  | 0, _, _ => rfl
  | i + 1, [], _ => by simp only [List.set_nil, List.take_nil]
  | i + 1, a :: as, x => by
      rw [List.set_cons_succ, List.take_succ_cons, List.take_succ_cons]
      exact congrArg (List.cons a) (set_take i as x)

private theorem set_drop {α : Type} : ∀ (i : Nat) (xs : List α) (x : α),
    i < xs.length → (xs.set i x).drop i = x :: xs.drop (i + 1)
  | 0, [], _, h => by simp at h
  | 0, a :: as, x, _ => by
      rw [List.set_cons_zero]
      rfl
  | i + 1, [], _, h => by simp at h
  | i + 1, a :: as, x, h => by
      rw [List.set_cons_succ, List.drop_succ_cons, List.drop_succ_cons]
      have h' : i < as.length := Nat.lt_of_succ_lt_succ h
      exact set_drop i as x h'

private theorem weave_set_child_insert {α : Type} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kid kid' : List α)
      (x : α) (inside : Nat),
    ks.length = es.length + 1 → i ≤ es.length → (listAt? (ks) (i)) = some kid →
    inside ≤ kid.length →
    kid' = kid.take inside ++ x :: kid.drop inside →
    weave (ks.set i kid') es =
      (weave ks es).take (i + ((ks.take i).map List.length).sum + inside) ++
        x :: (weave ks es).drop (i + ((ks.take i).map List.length).sum + inside) := by
  intro i ks es kid kid' x inside hlen hi hget hle hkid'
  have hi_ks : i < ks.length := by
    rw [hlen]
    exact Nat.lt_succ_of_le hi
  have hlen_set : (ks.set i kid').length = es.length + 1 := by
    rw [List.length_set]
    exact hlen
  have hsplit_old := weave_take_drop i ks es hlen hi
  have hsplit_new := weave_take_drop i (ks.set i kid') es hlen_set hi
  rw [set_take, set_drop i ks kid' hi_ks] at hsplit_new
  have hdrop_ks : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hget
  rw [hdrop_ks] at hsplit_old
  let P := weave (ks.take i) (es.take i)
  let T := afterWeave (ks.drop (i + 1)) (es.drop i)
  have hold : weave ks es = P ++ kid ++ T := by
    rw [hsplit_old]
    dsimp only [P, T]
    rw [weave_cons_eq, List.append_assoc]
  have hnew : weave (ks.set i kid') es = P ++ kid' ++ T := by
    rw [hsplit_new]
    dsimp only [P, T]
    rw [weave_cons_eq, List.append_assoc]
  let Q := P ++ kid.take inside
  let D := kid.drop inside ++ T
  have hkid_split : kid = kid.take inside ++ kid.drop inside :=
    (List.take_append_drop inside kid).symm
  have hold_eq : weave ks es = Q ++ D := by
    rw [hold, hkid_split]
    dsimp only [Q, D]
    simp only [List.append_assoc, List.cons_append]
  have hnew_eq : weave (ks.set i kid') es = Q ++ x :: D := by
    rw [hnew, hkid']
    dsimp only [Q, D]
    simp only [List.append_assoc, List.cons_append]
  have hP_len : P.length = i + ((ks.take i).map List.length).sum := by
    dsimp only [P]
    exact weave_take_length i ks es hlen hi
  have htake_len : (kid.take inside).length = inside := by
    rw [List.length_take]
    exact Nat.min_eq_left hle
  have hQ_len : Q.length = i + ((ks.take i).map List.length).sum + inside := by
    dsimp only [Q]
    rw [List.length_append, hP_len, htake_len]
  rw [hnew_eq, hold_eq, ← hQ_len, take_prefix Q D, drop_prefix Q D]

private theorem weave_set_child_delete {α : Type} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kid kid' : List α)
      (rank : Nat),
    ks.length = es.length + 1 → i ≤ es.length → (listAt? (ks) (i)) = some kid →
    rank < kid.length →
    kid' = kid.take rank ++ kid.drop (rank + 1) →
    weave (ks.set i kid') es =
      (weave ks es).take (i + ((ks.take i).map List.length).sum + rank) ++
        (weave ks es).drop (i + ((ks.take i).map List.length).sum + rank + 1) := by
  intro i ks es kid kid' rank hlen hi hget hrank hkid'
  have hi_ks : i < ks.length := by
    rw [hlen]
    exact Nat.lt_succ_of_le hi
  have hlen_set : (ks.set i kid').length = es.length + 1 := by
    rw [List.length_set]
    exact hlen
  have hsplit_old := weave_take_drop i ks es hlen hi
  have hsplit_new := weave_take_drop i (ks.set i kid') es hlen_set hi
  rw [set_take, set_drop i ks kid' hi_ks] at hsplit_new
  have hdrop_ks : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hget
  rw [hdrop_ks] at hsplit_old
  let P := weave (ks.take i) (es.take i)
  let T := afterWeave (ks.drop (i + 1)) (es.drop i)
  have hold : weave ks es = P ++ kid ++ T := by
    rw [hsplit_old]
    dsimp only [P, T]
    rw [weave_cons_eq, List.append_assoc]
  have hnew : weave (ks.set i kid') es = P ++ kid' ++ T := by
    rw [hsplit_new]
    dsimp only [P, T]
    rw [weave_cons_eq, List.append_assoc]
  rcases listAt?_some_of_lt hrank with ⟨x, hx⟩
  let Q := P ++ kid.take rank
  let D := kid.drop (rank + 1) ++ T
  have hkid_split : kid = kid.take rank ++ x :: kid.drop (rank + 1) := by
    calc kid = kid.take rank ++ kid.drop rank :=
          (List.take_append_drop rank kid).symm
      _ = kid.take rank ++ (x :: kid.drop (rank + 1)) := by
          rw [drop_eq_cons_of_listAt? hx]
      _ = kid.take rank ++ x :: kid.drop (rank + 1) := rfl
  have hold_eq : weave ks es = Q ++ x :: D := by
    rw [hold, hkid_split]
    dsimp only [Q, D]
    simp only [List.append_assoc, List.cons_append]
  have hnew_eq : weave (ks.set i kid') es = Q ++ D := by
    rw [hnew, hkid']
    dsimp only [Q, D]
    simp only [List.append_assoc, List.cons_append]
  have hP_len : P.length = i + ((ks.take i).map List.length).sum := by
    dsimp only [P]
    exact weave_take_length i ks es hlen hi
  have htake_len : (kid.take rank).length = rank := by
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hrank)
  have hQ_len : Q.length = i + ((ks.take i).map List.length).sum + rank := by
    dsimp only [Q]
    rw [List.length_append, hP_len, htake_len]
  have hdrop_one : (Q ++ x :: D).drop (Q.length + 1) = D := by
    rw [← List.drop_drop (i := 1) (j := Q.length) (l := Q ++ x :: D)]
    rw [drop_prefix Q (x :: D)]
    rfl
  rw [hnew_eq, hold_eq, ← hQ_len, take_prefix Q (x :: D), hdrop_one]

private theorem childAt_offset_le {α : Type} :
    ∀ (ks : List (List α)) (es : List α) (rank : Nat),
    ks.length = es.length + 1 → rank ≤ (weave ks es).length →
    let p := childAt (ks.map List.length) rank
    rank = p.1 + ((ks.take p.1).map List.length).sum + p.2
  | [], es, rank, hlen, _ => by
      simp only [List.length_nil] at hlen
      exact False.elim (absurd hlen.symm (Nat.succ_ne_zero es.length))
  | kid :: rest, [], rank, hlen, hrank => by
      have hrest : rest = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hrest
      have hrank_kid : rank ≤ kid.length := by
        simpa only [weave, List.length_nil, List.append_nil] using hrank
      have hnot : ¬ rank > kid.length := Nat.not_lt.mpr hrank_kid
      have hp : childAt ((kid :: []).map List.length) rank = (0, rank) := by
        simp only [List.map_cons, List.map_nil, childAt, hnot, ite_false]
      rw [hp]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
  | kid :: rest, e :: es, rank, hlen, hrank => by
      have hlen_rest : rest.length = es.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      have hlenW : (weave (kid :: rest) (e :: es)).length =
          kid.length + 1 + (weave rest es).length := by
        rw [show weave (kid :: rest) (e :: es) =
          kid ++ (e :: weave rest es) from rfl]
        simp only [List.length_append, List.length_cons]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      by_cases hgt : rank > kid.length
      · have hle_rank : kid.length + 1 ≤ rank := Nat.succ_le_of_lt hgt
        have hj : rank = kid.length + 1 + (rank - (kid.length + 1)) :=
          (Nat.add_sub_of_le hle_rank).symm
        let r := rank - (kid.length + 1)
        have hrank_rest : r ≤ (weave rest es).length := by
          have hrank' := hrank
          rw [hlenW] at hrank'
          have htmp : kid.length + 1 + r ≤ kid.length + 1 +
              (weave rest es).length := by
            rw [show kid.length + 1 + r = rank from hj.symm]
            exact hrank'
          exact (Nat.add_le_add_iff_left).mp htmp
        let p' := childAt (rest.map List.length) r
        have ih : r = p'.1 + ((rest.take p'.1).map List.length).sum + p'.2 := by
          dsimp only [p']
          exact childAt_offset_le rest es r hlen_rest hrank_rest
        have hstep : childAt ((kid :: rest).map List.length) rank =
            (p'.1 + 1, p'.2) := by
          simp only [List.map_cons]
          rw [show childAt (kid.length :: rest.map List.length) rank =
              if rank > kid.length then
                let q := childAt (rest.map List.length)
                  (rank - (kid.length + 1))
                (q.1 + 1, q.2)
              else (0, rank) from rfl]
          rw [ite_eq_left hgt]
        rw [hstep]
        dsimp only
        have htake : ((kid :: rest).take (p'.1 + 1)).map List.length =
            kid.length :: (rest.take p'.1).map List.length := by
          rw [List.take_succ_cons, List.map_cons]
        rw [htake, List.sum_cons]
        rw [hj, show rank - (kid.length + 1) =
          p'.1 + ((rest.take p'.1).map List.length).sum + p'.2 from ih]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have hrank_le : rank ≤ kid.length := Nat.le_of_not_lt hgt
        have hp : childAt ((kid :: rest).map List.length) rank = (0, rank) := by
          simp only [List.map_cons]
          rw [show childAt (kid.length :: rest.map List.length) rank =
              if rank > kid.length then
                let q := childAt (rest.map List.length)
                  (rank - (kid.length + 1))
                (q.1 + 1, q.2)
              else (0, rank) from rfl]
          rw [ite_eq_right hgt]
        rw [hp]
        simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]

private theorem weave_append_last {α : Type} :
    ∀ (ks : List (List α)) (es : List α) (kid : List α) (e : α),
    ks.length = es.length + 1 →
    weave (ks ++ [kid]) (es ++ [e]) = weave ks es ++ e :: kid
  | [], es, _, _, h => by
      simp only [List.length_nil] at h
      exact False.elim (absurd h.symm (Nat.succ_ne_zero es.length))
  | k :: ks, [], kid, e, h => by
      have hrest : ks = [] := by
        simp only [List.length_cons, List.length_nil] at h
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj h)
      subst hrest
      simp only [List.cons_append, List.nil_append, weave]
  | k :: ks, e0 :: es, kid, e, h => by
      have h' : ks.length = es.length + 1 := by
        simp only [List.length_cons] at h
        exact Nat.succ.inj h
      change k ++ e0 :: weave (ks ++ [kid]) (es ++ [e]) =
        (k ++ e0 :: weave ks es) ++ e :: kid
      rw [weave_append_last ks es kid e h']
      simp only [List.append_assoc, List.cons_append]

private theorem weave_join_entries {α : Type} :
    ∀ (ksA : List (List α)) (esA : List α) (e : α)
      (ksB : List (List α)) (esB : List α),
    ksA.length = esA.length + 1 → ksB.length = esB.length + 1 →
    weave (ksA ++ ksB) (esA ++ e :: esB) =
      weave ksA esA ++ e :: weave ksB esB
  | [], esA, _, _, _, hA, _ => by
      simp only [List.length_nil] at hA
      exact False.elim (absurd hA.symm (Nat.succ_ne_zero esA.length))
  | k :: ks, [], e, ksB, esB, hA, hB => by
      have hrest : ks = [] := by
        simp only [List.length_cons, List.length_nil] at hA
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hA)
      subst hrest
      simp only [List.cons_append, List.nil_append, weave]
  | k :: ks, e0 :: es, e, ksB, esB, hA, hB => by
      have hA' : ks.length = es.length + 1 := by
        simp only [List.length_cons] at hA
        exact Nat.succ.inj hA
      change k ++ e0 :: weave (ks ++ ksB) (es ++ e :: esB) =
        (k ++ e0 :: weave ks es) ++ e :: weave ksB esB
      rw [weave_join_entries ks es e ksB esB hA' hB]
      simp only [List.append_assoc, List.cons_append]

private theorem mem_of_mem_take_aux {α : Type} : ∀ (i : Nat) (l : List α) (a : α),
    a ∈ l.take i → a ∈ l
  | 0, l, a, h => by
      simp only [List.take_zero] at h
      cases h
  | i + 1, [], a, h => by
      simp only [List.take_nil] at h
      exact h
  | i + 1, x :: xs, a, h => by
      rw [List.take_succ_cons] at h
      rcases List.mem_cons.mp h with rfl | hxs
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (mem_of_mem_take_aux i xs a hxs))

private theorem mem_of_mem_take {α : Type} {i : Nat} {l : List α} {a : α}
    (h : a ∈ l.take i) : a ∈ l :=
  mem_of_mem_take_aux i l a h

private theorem weave_snoc {α : Type} : ∀ (ks : List (List α)) (es : List α)
    (last : List α), ks.length = es.length →
    weave (ks ++ [last]) es = weave ks es ++ last
  | [], [], _, _ => rfl
  | [], e :: rest, _, h => by
      simp only [List.length_nil, List.length_cons, Nat.add_one] at h
      exact False.elim (Nat.succ_ne_zero rest.length h.symm)
  | _ :: rest, [], _, h => by
      simp only [List.length_cons, List.length_nil, Nat.add_one] at h
      exact False.elim (Nat.succ_ne_zero rest.length h)
  | k :: ks, e :: es, last, h => by
      have h' : ks.length = es.length := by
        simp only [List.length_cons] at h
        exact Nat.succ.inj h
      have ih := weave_snoc ks es last h'
      change k ++ e :: weave (ks ++ [last]) es =
        (k ++ e :: weave ks es) ++ last
      rw [ih]
      simp only [List.append_assoc, List.cons_append]

private theorem dropLast_append_getLast {α : Type} : ∀ (l : List α) (h : l ≠ []),
    l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: ys, h => by
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      have ih := dropLast_append_getLast (y :: ys) hne
      rw [List.dropLast_cons_cons]
      change x :: ((y :: ys).dropLast ++ [(y :: ys).getLast hne]) = x :: y :: ys
      rw [ih]

private theorem lastEntry_some_last {α : Type} :
    ∀ (h : Nat) (n : Node α h), Good h 7 n →
    ∃ pre up, toList h n = pre ++ [up] ∧ lastEntry h n = some up
  | 0, n, good => by
      rcases good with ⟨hlow, _, _⟩
      have hlen : 0 < (Leaf.entries n).length :=
        Nat.lt_of_lt_of_le (by decide : 0 < 7) hlow
      have hne : Leaf.entries n ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        exact Nat.not_lt_zero _ hlen
      have hlast : (Leaf.entries n).getLast? = some ((Leaf.entries n).getLast hne) :=
        List.getLast?_eq_some_getLast hne
      refine ⟨(Leaf.entries n).dropLast, (Leaf.entries n).getLast hne, ?_, ?_⟩
      · exact (dropLast_append_getLast (Leaf.entries n) hne).symm
      · exact hlast
  | h + 1, n, good => by
      rcases good with ⟨hlow, _, hlenkids, _, hall⟩
      have hlenK : 0 < (Inner.kids n).length := by
        rw [hlenkids]
        exact Nat.succ_pos _
      have hkne : Inner.kids n ≠ [] := by
        intro hnil
        rw [hnil] at hlenK
        exact Nat.not_lt_zero _ hlenK
      let kid := (Inner.kids n).getLast hkne
      have hlastK : (Inner.kids n).getLast? = some kid :=
        List.getLast?_eq_some_getLast hkne
      let preKids := (Inner.kids n).dropLast
      have hpreKids : Inner.kids n = preKids ++ [kid] :=
        (dropLast_append_getLast (Inner.kids n) hkne).symm
      have hmemKid : kid ∈ Inner.kids n := by
        rw [hpreKids]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      have hgoodKid : Good h (least - 1) kid := hall kid hmemKid
      rcases lastEntry_some_last h kid hgoodKid with ⟨preKid, up, hkidList, hlastKid⟩
      have hpreLen : preKids.length = (Inner.entries n).length := by
        have h := congrArg List.length hpreKids
        rw [hlenkids] at h
        rw [List.length_append, List.length_singleton] at h
        exact Nat.succ.inj h.symm
      have hweaveLast := weave_snoc (preKids.map (toList h)) (Inner.entries n)
        (toList h kid) (by rw [List.length_map, hpreLen])
      have htoParent : toList (h + 1) n =
          weave (preKids.map (toList h)) (Inner.entries n) ++ toList h kid := by
        dsimp only [toList]
        rw [hpreKids, List.map_append, List.map_singleton]
        exact hweaveLast
      have hlastParent : lastEntry (h + 1) n = some up := by
        change (Inner.kids n).getLast?.bind (lastEntry h) = some up
        rw [hlastK]
        change lastEntry h kid = some up
        exact hlastKid
      refine ⟨weave (preKids.map (toList h)) (Inner.entries n) ++ preKid,
        up, ?_, hlastParent⟩
      rw [htoParent, hkidList]
      exact (List.append_assoc _ _ _).symm

private theorem firstEntry_some_head {α : Type} :
    ∀ (h : Nat) (n : Node α h), Good h 7 n →
    ∃ up rest, toList h n = up :: rest ∧ firstEntry h n = some up
  | 0, n, good => by
      rcases good with ⟨hlow, _, _⟩
      have hlen : 0 < (Leaf.entries n).length :=
        Nat.lt_of_lt_of_le (by decide : 0 < 7) hlow
      have hne : Leaf.entries n ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        exact Nat.not_lt_zero _ hlen
      cases h : Leaf.entries n with
      | nil => exact absurd h hne
      | cons up rest =>
          refine ⟨up, rest, ?_, ?_⟩
          · change Leaf.entries n = up :: rest
            exact h
          · change (Leaf.entries n).head? = some up
            rw [h]
            rfl
  | h + 1, n, good => by
      rcases good with ⟨_, _, hlenkids, _, hall⟩
      have hlenK : 0 < (Inner.kids n).length := by
        rw [hlenkids]
        exact Nat.succ_pos _
      have hkne : Inner.kids n ≠ [] := by
        intro hnil
        rw [hnil] at hlenK
        exact Nat.not_lt_zero _ hlenK
      cases hkids_eq : Inner.kids n with
      | nil => exact absurd hkids_eq hkne
      | cons kid restKids =>
          have hmemKid : kid ∈ Inner.kids n := by
            rw [hkids_eq]
            exact List.mem_cons_self
          have hgoodKid : Good h (least - 1) kid := hall kid hmemKid
          rcases firstEntry_some_head h kid hgoodKid with ⟨up, restKid, hkidList, hfirstKid⟩
          have hfirstParent : firstEntry (h + 1) n = some up := by
            change (Inner.kids n).head?.bind (firstEntry h) = some up
            rw [hkids_eq]
            change Option.bind (some kid) (firstEntry h) = some up
            rw [Option.bind_some]
            exact hfirstKid
          refine ⟨up, restKid ++ afterWeave (restKids.map (toList h)) (Inner.entries n),
            ?_, hfirstParent⟩
          dsimp only [toList]
          rw [hkids_eq, List.map_cons, weave_cons_eq, hkidList, List.cons_append]

private theorem joinNodes_spec {α : Type} :
    ∀ (h : Nat) (a b : Node α h) (e : α),
    Good h 7 a → Good h 7 b →
    count h a = least - 1 → count h b = least - 1 →
    Good h 7 (joinNodes h a e b) ∧
    toList h (joinNodes h a e b) = toList h a ++ e :: toList h b ∧
    total h (joinNodes h a e b) = total h a + (total h b + 1)
  | 0, a, b, e, goodA, goodB, hcountA, hcountB => by
      rcases goodA with ⟨_, _, htotA⟩
      rcases goodB with ⟨_, _, htotB⟩
      have hlenA : (Leaf.entries a).length = 7 := by
        have h := hcountA
        change (Leaf.entries a).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hlenB : (Leaf.entries b).length = 7 := by
        have h := hcountB
        change (Leaf.entries b).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hta : Leaf.total a = (Leaf.entries a).length := htotA
      have htb : Leaf.total b = (Leaf.entries b).length := htotB
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only [joinNodes]
          rw [List.length_append, List.length_cons, hlenA, hlenB]
          decide
        · dsimp only [joinNodes]
          rw [List.length_append, List.length_cons, hlenA, hlenB]
          decide
        · dsimp only [joinNodes]
          rw [hta, htb, List.length_append, List.length_cons]
      · dsimp only [joinNodes, toList]
      · dsimp only [joinNodes]
        rfl
  | h + 1, a, b, e, goodA, goodB, hcountA, hcountB => by
      rcases goodA with ⟨hlowA, hmostA, hlenkidsA, htotA, hallA⟩
      rcases goodB with ⟨hlowB, hmostB, hlenkidsB, htotB, hallB⟩
      have hlenA : (Inner.entries a).length = 7 := by
        have h := hcountA
        change (Inner.entries a).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hlenB : (Inner.entries b).length = 7 := by
        have h := hcountB
        change (Inner.entries b).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hlenKA : (Inner.kids a).length = (Inner.entries a).length + 1 := hlenkidsA
      have hlenKB : (Inner.kids b).length = (Inner.entries b).length + 1 := hlenkidsB
      have htoJoin : toList (h + 1) (joinNodes (h + 1) a e b) =
          toList (h + 1) a ++ e :: toList (h + 1) b := by
        dsimp only [joinNodes, toList]
        rw [List.map_append]
        rw [weave_join_entries ((Inner.kids a).map (toList h)) (Inner.entries a) e
          ((Inner.kids b).map (toList h)) (Inner.entries b)
          (by rw [List.length_map]; exact hlenKA)
          (by rw [List.length_map]; exact hlenKB)]
      have htotJoin : total (h + 1) (joinNodes (h + 1) a e b) =
          total (h + 1) a + (total (h + 1) b + 1) := rfl
      refine ⟨?_, htoJoin, htotJoin⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [joinNodes]
        rw [List.length_append, List.length_cons, hlenA, hlenB]
        decide
      · dsimp only [joinNodes]
        rw [List.length_append, List.length_cons, hlenA, hlenB]
        decide
      · dsimp only [joinNodes]
        rw [List.length_append, List.length_append, List.length_cons,
          hlenKA, hlenKB, hlenA, hlenB]
      · change total (h + 1) (joinNodes (h + 1) a e b) =
          (toList (h + 1) (joinNodes (h + 1) a e b)).length
        rw [htotJoin, htoJoin]
        change a.total + (b.total + 1) =
          (toList (h + 1) a ++ e :: toList (h + 1) b).length
        rw [htotA, htotB, List.length_append, List.length_cons]
      · intro kid hk
        dsimp only [joinNodes] at hk
        rcases List.mem_append.mp hk with hA | hB
        · exact hallA kid hA
        · exact hallB kid hB

private theorem add_sub_succ_eq_sub_one {i n : Nat} (h : i < n) :
    i + (n - (i + 1)) = n - 1 := by
  have hle : i + 1 ≤ n := Nat.succ_le_of_lt h
  have hsum : i + 1 + (n - (i + 1)) = n := Nat.add_sub_of_le hle
  have hsum' : (i + (n - (i + 1))) + 1 = n := by
    calc (i + (n - (i + 1))) + 1
        = (i + 1) + (n - (i + 1)) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = n := hsum
  have hNpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) h
  have hN : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
  have hEq : (i + (n - (i + 1))) + 1 = (n - 1) + 1 := by
    rw [hsum', hN]
  exact Nat.add_right_cancel hEq

private theorem mergeKids_spec {α : Type} (h : Nat) (n : Node α (h + 1))
    (low i : Nat) (kidA kidB : Node α h) (e : α)
    (good : Good (h + 1) low n)
    (slack : low = 0 ∨ low < count (h + 1) n) :
    i < (Inner.entries n).length →
    (listAt? ((Inner.kids n)) (i)) = some kidA →
    (listAt? ((Inner.kids n)) (i + 1)) = some kidB →
    (listAt? ((Inner.entries n)) (i)) = some e →
    Good h 7 kidA → Good h 7 kidB →
    count h kidA = least - 1 → count h kidB = least - 1 →
    ∃ n', mergeKids h n i = some n' ∧
      Good (h + 1) low n' ∧
      total (h + 1) n' = total (h + 1) n ∧
      toList (h + 1) n' = toList (h + 1) n ∧
      n' = Inner.mk (Inner.total n)
        ((Inner.entries n).take i ++ (Inner.entries n).drop (i + 1))
        ((Inner.kids n).take i ++ joinNodes h kidA e kidB ::
          (Inner.kids n).drop (i + 2)) := by
  intro hi hgetA hgetB hgetE goodA goodB countA countB
  rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
  let es := Inner.entries n
  let ks := Inner.kids n
  let joined := joinNodes h kidA e kidB
  let es' := es.take i ++ es.drop (i + 1)
  let ks' := ks.take i ++ joined :: ks.drop (i + 2)
  let n' := Inner.mk (Inner.total n) es' ks'
  have hjoinSpec := joinNodes_spec h kidA kidB e goodA goodB countA countB
  rcases hjoinSpec with ⟨hgoodJoined, htoJoined, htotJoined⟩
  have hlen_ks : ks.length = es.length + 1 := by
    dsimp only [ks, es]
    exact hlenkids
  have hlen_es' : es'.length = es.length - 1 := by
    dsimp only [es']
    rw [List.length_append, List.length_drop]
    have htake : (es.take i).length = i := by
      rw [List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt hi)
    rw [htake]
    exact add_sub_succ_eq_sub_one hi
  have hlen_ks' : ks'.length = ks.length - 1 := by
    dsimp only [ks']
    rw [List.length_append, List.length_cons, List.length_drop]
    have htake : (ks.take i).length = i := by
      rw [List.length_take]
      apply Nat.min_eq_left
      rw [hlen_ks]
      exact Nat.le_of_lt (Nat.lt_succ_of_lt hi)
    rw [htake]
    have hi1 : i + 1 < ks.length := by
      rw [hlen_ks]
      exact Nat.succ_lt_succ hi
    change i + (ks.length - (i + 1 + 1) + 1) = ks.length - 1
    have hEq : i + (ks.length - (i + 1 + 1) + 1) =
        (i + 1) + (ks.length - (i + 1 + 1)) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hEq]
    exact add_sub_succ_eq_sub_one hi1
  have hkids_len' : ks'.length = es'.length + 1 := by
    rw [hlen_ks', hlen_es', hlen_ks]
    have hpos : 0 < es.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    rw [Nat.add_sub_cancel, Nat.sub_add_cancel hpos]
  have hlow' : low ≤ es'.length := by
    rw [hlen_es']
    rcases slack with hlow0 | hlowlt
    · rw [hlow0]; exact Nat.zero_le _
    · exact Nat.le_sub_one_of_lt hlowlt
  have hmost' : es'.length ≤ most := by
    rw [hlen_es']
    exact Nat.le_trans (Nat.sub_le es.length 1) hmost
  have hgetksA : (listAt? ((ks.map (toList h))) (i)) = some (toList h kidA) := by
    dsimp only [ks]
    rw [listAt?_map, hgetA]
    rfl
  have hgetksB : (listAt? ((ks.map (toList h))) (i + 1)) = some (toList h kidB) := by
    dsimp only [ks]
    rw [listAt?_map, hgetB]
    rfl
  have htoEq : toList (h + 1) n' = toList (h + 1) n := by
    have hmapKs' : ks'.map (toList h) =
        (ks.map (toList h)).take i ++
          toList h joined :: (ks.map (toList h)).drop (i + 2) := by
      dsimp only [ks']
      rw [List.map_append, List.map_cons, List.map_take, List.map_drop]
    dsimp only [n', toList, es', es, ks, ks']
    rw [hmapKs']
    exact weave_merge_child_eq i (ks.map (toList h)) es
      (toList h kidA) (toList h kidB) (toList h joined) e
      (by dsimp only [ks, es]; rw [List.length_map]; exact hlen_ks)
      (by simpa only [es] using hi) hgetksA hgetksB hgetE htoJoined
  have hgoodN' : Good (h + 1) low n' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change low ≤ es'.length
      exact hlow'
    · change es'.length ≤ most
      exact hmost'
    · change ks'.length = es'.length + 1
      exact hkids_len'
    · change Inner.total n = (toList (h + 1) n').length
      rw [htoEq]
      exact htot
    · intro kid hk
      dsimp only [n', ks'] at hk
      rcases List.mem_append.mp hk with htake | hrest
      · exact hall kid (mem_of_mem_take htake)
      · rcases List.mem_cons.mp hrest with rfl | hdrop
        · exact hgoodJoined
        · exact hall kid (List.mem_of_mem_drop hdrop)
  have hmergeEq : mergeKids h n i = some n' := by
    dsimp only [mergeKids]
    rw [hgetA]
    simp only [Bind.bind, Option.bind, Option.bind_some]
    rw [hgetE]
    simp only [Bind.bind, Option.bind, Option.bind_some]
    rw [hgetB]
    simp only [Bind.bind, Option.bind, Option.bind_some]
    rfl
  refine ⟨n', hmergeEq, hgoodN', ?_, htoEq, rfl⟩
  rfl

private theorem fromLeft_spec {α : Type} :
    ∀ (h : Nat) (a b : Node α h) (e : α),
    Good h 7 a → Good h 7 b →
    least ≤ count h a → count h b = least - 1 →
    ∃ a' up b' moved,
      fromLeft h a e b = some (a', up, b', moved) ∧
      Good h 7 a' ∧ Good h 7 b' ∧
      count h a' = count h a - 1 ∧ count h b' = count h b + 1 ∧
      total h a' = total h a - moved ∧ total h b' = total h b + moved ∧
      (∃ kidList : List α,
        toList h a = toList h a' ++ up :: kidList ∧
        toList h b' = kidList ++ e :: toList h b ∧
        kidList.length + 1 = moved)
  | 0, a, b, e, goodA, goodB, richA, countB => by
      rcases goodA with ⟨_, hmostA, htotA⟩
      rcases goodB with ⟨_, hmostB, htotB⟩
      have hrichA : 8 ≤ (Leaf.entries a).length := richA
      have hlenB : (Leaf.entries b).length = 7 := by
        have h := countB
        change (Leaf.entries b).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hposA : 0 < (Leaf.entries a).length :=
        Nat.lt_of_lt_of_le (by decide : 0 < 8) hrichA
      have hneA : Leaf.entries a ≠ [] := by
        intro hnil
        rw [hnil] at hposA
        exact Nat.not_lt_zero _ hposA
      have hlastA : (Leaf.entries a).getLast? = some ((Leaf.entries a).getLast hneA) :=
        List.getLast?_eq_some_getLast hneA
      let up := (Leaf.entries a).getLast hneA
      let pre := (Leaf.entries a).dropLast
      have hpre : Leaf.entries a = pre ++ [up] :=
        (dropLast_append_getLast (Leaf.entries a) hneA).symm
      let a' := Leaf.mk (Leaf.total a - 1) pre
      let b' := Leaf.mk (Leaf.total b + 1) (e :: Leaf.entries b)
      have hpre_len : pre.length = (Leaf.entries a).length - 1 := by
        have h := congrArg List.length hpre
        rw [List.length_append, List.length_singleton] at h
        exact (Nat.sub_eq_of_eq_add h).symm
      have hfrom : fromLeft 0 a e b = some (a', up, b', 1) := by
        dsimp only [fromLeft]
        rw [hlastA]
        change (some up).map (fun up_1 => (Leaf.mk (Leaf.total a - 1) (Leaf.entries a).dropLast,
          up_1, Leaf.mk (Leaf.total b + 1) (e :: Leaf.entries b), 1)) =
          some (a', up, b', 1)
        rw [hpre, List.dropLast_concat]
        rfl
      have hgoodA' : Good 0 7 a' := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [a']
          rw [hpre_len]
          exact Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hrichA)
        · dsimp only [a']
          rw [hpre_len]
          exact Nat.le_trans (Nat.sub_le _ _) hmostA
        · dsimp only [a']
          change Leaf.total a - 1 = pre.length
          rw [htotA, ← hpre_len]
      have hgoodB' : Good 0 7 b' := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [b']
          rw [List.length_cons, hlenB]
          decide
        · dsimp only [b']
          rw [List.length_cons, hlenB]
          decide
        · dsimp only [b']
          change Leaf.total b + 1 = (e :: Leaf.entries b).length
          rw [htotB, List.length_cons, hlenB]
      refine ⟨a', up, b', 1, hfrom, hgoodA', hgoodB', ?_, ?_, rfl, rfl, ?_⟩
      · change pre.length = (Leaf.entries a).length - 1
        exact hpre_len
      · change (e :: Leaf.entries b).length = (Leaf.entries b).length + 1
        rw [List.length_cons]
      · refine ⟨[], ?_, ?_, rfl⟩
        · change Leaf.entries a = pre ++ up :: []
          exact hpre
        · change e :: Leaf.entries b = [] ++ e :: Leaf.entries b
          rfl
  | h + 1, a, b, e, goodA, goodB, richA, countB => by
      rcases goodA with ⟨hlowA, hmostA, hlenkidsA, htotA, hallA⟩
      rcases goodB with ⟨hlowB, hmostB, hlenkidsB, htotB, hallB⟩
      have hrichA : 8 ≤ (Inner.entries a).length := richA
      have hlenB : (Inner.entries b).length = 7 := by
        have h := countB
        change (Inner.entries b).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hposE : 0 < (Inner.entries a).length :=
        Nat.lt_of_lt_of_le (by decide : 0 < 8) hrichA
      have hneE : Inner.entries a ≠ [] := by
        intro hnil
        rw [hnil] at hposE
        exact Nat.not_lt_zero _ hposE
      have hlastE : (Inner.entries a).getLast? = some ((Inner.entries a).getLast hneE) :=
        List.getLast?_eq_some_getLast hneE
      let up := (Inner.entries a).getLast hneE
      let preE := (Inner.entries a).dropLast
      have hpreE : Inner.entries a = preE ++ [up] :=
        (dropLast_append_getLast (Inner.entries a) hneE).symm
      have hposK : 0 < (Inner.kids a).length := by
        rw [hlenkidsA]
        exact Nat.succ_pos _
      have hneK : Inner.kids a ≠ [] := by
        intro hnil
        rw [hnil] at hposK
        exact Nat.not_lt_zero _ hposK
      have hlastK : (Inner.kids a).getLast? = some ((Inner.kids a).getLast hneK) :=
        List.getLast?_eq_some_getLast hneK
      let lastKid := (Inner.kids a).getLast hneK
      let preK := (Inner.kids a).dropLast
      have hpreK : Inner.kids a = preK ++ [lastKid] :=
        (dropLast_append_getLast (Inner.kids a) hneK).symm
      let moved := 1 + total h lastKid
      let a' := Inner.mk (Inner.total a - moved)
        (Inner.entries a).dropLast (Inner.kids a).dropLast
      let b' := Inner.mk (Inner.total b + moved)
        (e :: Inner.entries b) (lastKid :: Inner.kids b)
      have hpreE_len : preE.length = (Inner.entries a).length - 1 := by
        have h := congrArg List.length hpreE
        rw [List.length_append, List.length_singleton] at h
        exact (Nat.sub_eq_of_eq_add h).symm
      have hE_succ : (Inner.entries a).length = preE.length + 1 := by
        have h := congrArg List.length hpreE
        rw [List.length_append, List.length_singleton] at h
        exact h
      have hpreK_len : preK.length = (Inner.entries a).length := by
        have h := congrArg List.length hpreK
        rw [hlenkidsA, List.length_append, List.length_singleton] at h
        exact (Nat.succ.inj h).symm
      have hdropLast_kids : (Inner.kids a).dropLast = preK := by
        rw [hpreK, List.dropLast_concat]
      have hdropLast_entries : (Inner.entries a).dropLast = preE := by
        rw [hpreE, List.dropLast_concat]
      have hmemLast : lastKid ∈ Inner.kids a := by
        rw [hpreK]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      have hgoodLast : Good h 7 lastKid := hallA lastKid hmemLast
      have hkid_map : (Inner.kids a).map (toList h) =
          preK.map (toList h) ++ [toList h lastKid] := by
        rw [hpreK, List.map_append, List.map_singleton]
      have hlenPre : (preK.map (toList h)).length = preE.length + 1 := by
        rw [List.length_map, hpreK_len]
        exact hE_succ
      have hweave := weave_append_last (preK.map (toList h)) preE
        (toList h lastKid) up hlenPre
      have htoA_split : toList (h + 1) a =
          toList (h + 1) a' ++ up :: toList h lastKid := by
        dsimp only [toList, a']
        rw [hdropLast_kids, hdropLast_entries, hkid_map, hpreE]
        exact hweave
      have htoB_split : toList (h + 1) b' =
          toList h lastKid ++ e :: toList (h + 1) b := by
        dsimp only [toList, b']
        rw [List.map_cons, weave_cons_eq]
        rfl
      have hfrom : fromLeft (h + 1) a e b = some (a', up, b', moved) := by
        dsimp only [fromLeft]
        rw [hlastE, hlastK]
        rfl
      have hgoodA' : Good (h + 1) 7 a' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change 7 ≤ (Inner.entries a').length
          dsimp only [a']
          rw [hdropLast_entries, hpreE_len]
          exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (by decide : 7 < 8) hrichA)
        · change (Inner.entries a').length ≤ most
          dsimp only [a']
          rw [hdropLast_entries, hpreE_len]
          exact Nat.le_trans (Nat.sub_le _ _) hmostA
        · change (Inner.kids a').length = (Inner.entries a').length + 1
          dsimp only [a']
          rw [hdropLast_kids, hdropLast_entries, hpreK_len, hpreE_len]
          rw [hE_succ, Nat.add_sub_cancel]
        · change Inner.total a - moved = (toList (h + 1) a').length
          rw [htotA, htoA_split, List.length_append, List.length_cons]
          have htotLast : total h lastKid = (toList h lastKid).length :=
            good_total hgoodLast
          dsimp only [moved]
          rw [htotLast]
          have hcomm : (toList h lastKid).length + 1 =
              1 + (toList h lastKid).length := Nat.add_comm _ _
          rw [hcomm]
          exact Nat.add_sub_cancel _ _
        · intro kid hk
          dsimp only [a'] at hk
          have hmem : kid ∈ Inner.kids a := by
            rw [List.dropLast_eq_take] at hk
            exact mem_of_mem_take hk
          exact hallA kid hmem
      have hgoodB' : Good (h + 1) 7 b' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change 7 ≤ (Inner.entries b').length
          dsimp only [b']
          rw [List.length_cons, hlenB]
          decide
        · change (Inner.entries b').length ≤ most
          dsimp only [b']
          rw [List.length_cons, hlenB]
          decide
        · change (Inner.kids b').length = (Inner.entries b').length + 1
          dsimp only [b']
          rw [List.length_cons, List.length_cons, hlenkidsB, hlenB]
        · change Inner.total b + moved = (toList (h + 1) b').length
          rw [htoB_split, List.length_append, List.length_cons, htotB]
          have htotLast : total h lastKid = (toList h lastKid).length :=
            good_total hgoodLast
          dsimp only [moved]
          rw [htotLast]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · intro kid hk
          dsimp only [b'] at hk
          rcases List.mem_cons.mp hk with rfl | hkRest
          · exact hgoodLast
          · exact hallB kid hkRest
      refine ⟨a', up, b', moved, hfrom, hgoodA', hgoodB', ?_, ?_, rfl, rfl, ?_⟩
      · change (Inner.entries a').length = (Inner.entries a).length - 1
        dsimp only [a']
        rw [hdropLast_entries, hpreE_len]
      · change (Inner.entries b').length = (Inner.entries b).length + 1
        dsimp only [b']
        rw [List.length_cons]
      · refine ⟨toList h lastKid, htoA_split, htoB_split, ?_⟩
        dsimp only [moved]
        rw [good_total hgoodLast]
        exact Nat.add_comm _ _

private theorem fromRight_spec {α : Type} :
    ∀ (h : Nat) (a b : Node α h) (e : α),
    Good h 7 a → Good h 7 b →
    count h a = least - 1 → least ≤ count h b →
    ∃ a' up b' moved,
      fromRight h a e b = some (a', up, b') ∧
      Good h 7 a' ∧ Good h 7 b' ∧
      count h a' = count h a + 1 ∧ count h b' = count h b - 1 ∧
      total h a' = total h a + moved ∧ total h b' = total h b - moved ∧
      (∃ kidList : List α,
        toList h a' = toList h a ++ e :: kidList ∧
        toList h b = kidList ++ up :: toList h b' ∧
        kidList.length + 1 = moved)
  | 0, a, b, e, goodA, goodB, countA, richB => by
      rcases goodA with ⟨_, hmostA, htotA⟩
      rcases goodB with ⟨_, hmostB, htotB⟩
      have hlenA : (Leaf.entries a).length = 7 := by
        have h := countA
        change (Leaf.entries a).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hrichB : 8 ≤ (Leaf.entries b).length := richB
      have hneB : Leaf.entries b ≠ [] := by
        intro hnil
        rw [hnil] at hrichB
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (by decide : 0 < 8) hrichB)
      cases hb : Leaf.entries b with
      | nil => exact absurd hb hneB
      | cons up rest =>
          have hrest_len : rest.length = (Leaf.entries b).length - 1 := by
            have h := congrArg List.length hb
            rw [List.length_cons] at h
            exact (Nat.sub_eq_of_eq_add h).symm
          let a' := Leaf.mk (Leaf.total a + 1) (Leaf.entries a ++ [e])
          let b' := Leaf.mk (Leaf.total b - 1) rest
          have hfrom : fromRight 0 a e b = some (a', up, b') := by
            dsimp only [fromRight]
            rw [hb]
            rfl
          have hgoodA' : Good 0 7 a' := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [a']
              rw [List.length_append, List.length_singleton, hlenA]
              decide
            · dsimp only [a']
              rw [List.length_append, List.length_singleton, hlenA]
              decide
            · dsimp only [a']
              change Leaf.total a + 1 = (Leaf.entries a ++ [e]).length
              rw [htotA, List.length_append, List.length_singleton, hlenA]
          have hgoodB' : Good 0 7 b' := by
            refine ⟨?_, ?_, ?_⟩
            · dsimp only [b']
              rw [hrest_len]
              exact Nat.le_sub_one_of_lt
                (Nat.lt_of_lt_of_le (by decide : 7 < 8) hrichB)
            · dsimp only [b']
              rw [hrest_len]
              exact Nat.le_trans (Nat.sub_le _ _) hmostB
            · dsimp only [b']
              change Leaf.total b - 1 = rest.length
              rw [htotB, hrest_len]
          refine ⟨a', up, b', 1, hfrom, hgoodA', hgoodB', ?_, ?_, rfl, rfl, ?_⟩
          · change (Leaf.entries a ++ [e]).length = (Leaf.entries a).length + 1
            rw [List.length_append, List.length_singleton]
          · change rest.length = (Leaf.entries b).length - 1
            exact hrest_len
          · refine ⟨[], ?_, ?_, rfl⟩
            · change Leaf.entries a ++ [e] = Leaf.entries a ++ e :: []
              rfl
            · change Leaf.entries b = [] ++ up :: rest
              rw [hb]
              rfl
  | h + 1, a, b, e, goodA, goodB, countA, richB => by
      rcases goodA with ⟨hlowA, hmostA, hlenkidsA, htotA, hallA⟩
      rcases goodB with ⟨hlowB, hmostB, hlenkidsB, htotB, hallB⟩
      have hlenA : (Inner.entries a).length = 7 := by
        have h := countA
        change (Inner.entries a).length = least - 1 at h
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hrichB : 8 ≤ (Inner.entries b).length := richB
      have hneE : Inner.entries b ≠ [] := by
        intro hnil
        rw [hnil] at hrichB
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (by decide : 0 < 8) hrichB)
      cases hb : Inner.entries b with
      | nil => exact absurd hb hneE
      | cons up rest =>
          have hneK : Inner.kids b ≠ [] := by
            intro hnil
            rw [hnil] at hlenkidsB
            rw [hb] at hlenkidsB
            exact Nat.succ_ne_zero (Nat.succ rest.length)
              (by simpa only [List.length_cons, List.length_nil, Nat.add_one]
                using hlenkidsB.symm)
          cases hk : Inner.kids b with
          | nil => exact absurd hk hneK
          | cons kid kidsRest =>
              have hrest_len : rest.length = (Inner.entries b).length - 1 := by
                have h := congrArg List.length hb
                rw [List.length_cons] at h
                exact (Nat.sub_eq_of_eq_add h).symm
              have hkidsRest_len : kidsRest.length = rest.length + 1 := by
                have h := hlenkidsB
                rw [hk, hb, List.length_cons, List.length_cons] at h
                exact Nat.succ.inj h
              have hmemKid : kid ∈ Inner.kids b := by
                rw [hk]
                exact List.mem_cons_self
              have hgoodKid : Good h 7 kid := hallB kid hmemKid
              let moved := 1 + total h kid
              let a' := Inner.mk (Inner.total a + moved)
                (Inner.entries a ++ [e]) (Inner.kids a ++ [kid])
              let b' := Inner.mk (Inner.total b - moved) rest kidsRest
              have hfrom : fromRight (h + 1) a e b = some (a', up, b') := by
                dsimp only [fromRight]
                rw [hb, hk]
                rfl
              have htoA_split : toList (h + 1) a' =
                  toList (h + 1) a ++ e :: toList h kid := by
                dsimp only [toList, a']
                rw [List.map_append, List.map_singleton]
                exact weave_append_last ((Inner.kids a).map (toList h))
                  (Inner.entries a) (toList h kid) e
                  (by rw [List.length_map]; exact hlenkidsA)
              have htoB_split : toList (h + 1) b =
                  toList h kid ++ up :: toList (h + 1) b' := by
                dsimp only [toList, b']
                rw [hb, hk, List.map_cons]
                rfl
              have hgoodA' : Good (h + 1) 7 a' := by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · change 7 ≤ (Inner.entries a').length
                  dsimp only [a']
                  rw [List.length_append, List.length_singleton, hlenA]
                  decide
                · change (Inner.entries a').length ≤ most
                  dsimp only [a']
                  rw [List.length_append, List.length_singleton, hlenA]
                  decide
                · change (Inner.kids a').length = (Inner.entries a').length + 1
                  dsimp only [a']
                  rw [List.length_append, List.length_singleton,
                    List.length_append, List.length_singleton, hlenkidsA]
                · change Inner.total a + moved = (toList (h + 1) a').length
                  rw [htotA, htoA_split, List.length_append, List.length_cons]
                  have htotKid : total h kid = (toList h kid).length :=
                    good_total hgoodKid
                  dsimp only [moved]
                  rw [htotKid, Nat.add_comm 1 (toList h kid).length]
                · intro kid' hk'
                  dsimp only [a'] at hk'
                  rcases List.mem_append.mp hk' with hkA | hkOne
                  · exact hallA kid' hkA
                  · rw [List.mem_singleton.mp hkOne]
                    exact hgoodKid
              have hgoodB' : Good (h + 1) 7 b' := by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · change 7 ≤ (Inner.entries b').length
                  dsimp only [b']
                  rw [hrest_len]
                  exact Nat.le_sub_one_of_lt
                    (Nat.lt_of_lt_of_le (by decide : 7 < 8) hrichB)
                · change (Inner.entries b').length ≤ most
                  dsimp only [b']
                  rw [hrest_len]
                  exact Nat.le_trans (Nat.sub_le _ _) hmostB
                · change (Inner.kids b').length = (Inner.entries b').length + 1
                  dsimp only [b']
                  exact hkidsRest_len
                · change Inner.total b - moved = (toList (h + 1) b').length
                  rw [htotB, htoB_split, List.length_append, List.length_cons]
                  have htotKid : total h kid = (toList h kid).length :=
                    good_total hgoodKid
                  dsimp only [moved]
                  rw [htotKid]
                  have hsum : (toList h kid).length +
                        ((toList (h + 1) b').length + 1) =
                      (1 + (toList h kid).length) +
                        (toList (h + 1) b').length := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  rw [hsum]
                  exact Nat.add_sub_cancel_left _ _
                · intro kid' hk'
                  dsimp only [b'] at hk'
                  apply hallB
                  rw [hk]
                  exact List.mem_cons.mpr (Or.inr hk')
              refine ⟨a', up, b', moved, hfrom, hgoodA', hgoodB', ?_, ?_, rfl, rfl, ?_⟩
              · change (Inner.entries a ++ [e]).length = (Inner.entries a).length + 1
                rw [List.length_append, List.length_singleton]
              · change rest.length = (Inner.entries b).length - 1
                exact hrest_len
              · refine ⟨toList h kid, htoA_split, htoB_split, ?_⟩
                dsimp only [moved]
                rw [good_total hgoodKid]
                exact Nat.add_comm _ _

private theorem map_toList_length_eq_total {α : Type} {h low : Nat}
    {kids : List (Node α h)} (all : ∀ kid ∈ kids, Good h low kid) :
    (kids.map (toList h)).map List.length = kids.map (total h) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro kid hk
  exact (good_total (all kid hk)).symm

private theorem good_full_seven {α : Type} {h low : Nat} {n : Node α h}
    (good : Good h low n) (hfull : count h n = most) : Good h 7 n := by
  cases h with
  | zero =>
      rcases good with ⟨_, hmost, htot⟩
      have hlen : (Leaf.entries n).length = most := hfull
      refine ⟨?_, hmost, htot⟩
      rw [hlen]
      decide
  | succ h =>
      rcases good with ⟨_, hmost, hlenkids, htot, hall⟩
      have hlen : (Inner.entries n).length = most := hfull
      refine ⟨?_, hmost, hlenkids, htot, hall⟩
      rw [hlen]
      decide

private theorem halve_some {α : Type} :
    ∀ (h : Nat) (n : Node α h), Good h 7 n → count h n = most →
    ∃ left middle right,
      halve h n = some (left, middle, right) ∧
      Good h 7 left ∧ Good h 7 right ∧
      count h left = least - 1 ∧ count h right = least - 1 ∧
      toList h n = toList h left ++ middle :: toList h right
  | 0, n, good, hfull => by
      have hlen : (Leaf.entries n).length = 15 := hfull
      have h7 : 7 < (Leaf.entries n).length := by
        rw [hlen]; decide
      rcases listAt?_some_of_lt h7 with ⟨middle, hget7⟩
      have hdrop : (Leaf.entries n).drop (least - 1) =
          middle :: (Leaf.entries n).drop 8 := by
        have h := drop_eq_cons_of_listAt? hget7
        simpa only [show least - 1 = 7 from rfl, show 7 + 1 = 8 from rfl] using h
      let taken := (Leaf.entries n).take (least - 1)
      let after := (Leaf.entries n).drop 8
      let left := Leaf.mk (Leaf.total n - least) taken
      let right := Leaf.mk (least - 1) after
      have htot : Leaf.total n = (Leaf.entries n).length := good.2.2
      have htake_len : taken.length = 7 := by
        dsimp only [taken]
        rw [show least - 1 = 7 from rfl, List.length_take, hlen]
        decide
      have hafter_len : after.length = 7 := by
        dsimp only [after]
        rw [List.length_drop, hlen]
      refine ⟨left, middle, right, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [halve.eq_1, hdrop]
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only [left]
          rw [htake_len]
          decide
        · dsimp only [left]
          rw [htake_len]
          decide
        · dsimp only [left, taken]
          rw [htot, show least = 8 from rfl, List.length_take, hlen]
          decide
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only [right]
          rw [hafter_len]
          decide
        · dsimp only [right]
          rw [hafter_len]
          decide
        · dsimp only [right, after]
          rw [show least - 1 = 7 from rfl, List.length_drop, hlen]
      · change (Leaf.entries left).length = least - 1
        dsimp only [left, taken]
        rw [htake_len, show least - 1 = 7 from rfl]
      · change (Leaf.entries right).length = least - 1
        dsimp only [right, after]
        rw [hafter_len, show least - 1 = 7 from rfl]
      · have hentries : Leaf.entries n =
            (Leaf.entries n).take (least - 1) ++
              middle :: (Leaf.entries n).drop 8 := by
          have h := (List.take_append_drop (least - 1) (Leaf.entries n)).symm
          rw [hdrop] at h
          exact h
        dsimp only [toList, left, right, taken, after]
        exact hentries
  | h + 1, n, good, hfull => by
      let entries := Inner.entries n
      let kids := Inner.kids n
      have hlen_entries : entries.length = 15 := hfull
      have hgood7 : Good (h + 1) 7 n := good_full_seven good hfull
      rcases hgood7 with ⟨hlow7, hmost7, hlenkids, htot7, hall7⟩
      have hlen_kids : kids.length = 16 := by
        have h := hlenkids
        rw [hlen_entries] at h
        exact h
      have h7_kids : 7 < kids.length := by rw [hlen_kids]; decide
      have h7_entries : 7 < entries.length := by rw [hlen_entries]; decide
      rcases listAt?_some_of_lt h7_entries with ⟨mid, hgetMid⟩
      have hdrop_entries : entries.drop (least - 1) =
          mid :: entries.drop 8 := by
        have h := drop_eq_cons_of_listAt? hgetMid
        simpa only [show least - 1 = 7 from rfl, show 7 + 1 = 8 from rfl] using h
      rcases listAt?_some_of_lt h7_kids with ⟨kid7, hgetKid7⟩
      have hdrop_kids : kids.drop 7 = kid7 :: kids.drop 8 := by
        have h := drop_eq_cons_of_listAt? hgetKid7
        simpa only [show 7 + 1 = 8 from rfl] using h
      let after := entries.drop 8
      let leftKids := kids.take least
      let rightKids := kids.drop least
      have hleftKids_eq : leftKids = kids.take 7 ++ [kid7] := by
        dsimp only [leftKids]
        have h := take_append_listAt? hgetKid7
        simpa only [show 7 + 1 = 8 from rfl, show least = 8 from rfl] using h.symm
      have hrightKids_eq : rightKids = kids.drop 8 := by
        dsimp only [rightKids]
        rfl
      have htake_entries_len : (entries.take (least - 1)).length = 7 := by
        rw [show least - 1 = 7 from rfl, List.length_take, hlen_entries]
        decide
      have hafter_len : after.length = 7 := by
        dsimp only [after]
        rw [List.length_drop, hlen_entries]
      have hleftKids_len : leftKids.length = 8 := by
        dsimp only [leftKids]
        rw [show least = 8 from rfl, List.length_take, hlen_kids]
        decide
      have hrightKids_len : rightKids.length = 8 := by
        dsimp only [rightKids]
        rw [show least = 8 from rfl, List.length_drop, hlen_kids]
      let right := least - 1 + (rightKids.map (total h)).sum
      let leftNode := Inner.mk (Inner.total n - (right + 1))
        (entries.take (least - 1)) leftKids
      let rightNode := Inner.mk right after rightKids
      have hright_good : Good (h + 1) 7 rightNode := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hafter_len]; decide
        · rw [hafter_len]; decide
        · dsimp only [rightNode]
          rw [hrightKids_len, hafter_len]
        · dsimp only [rightNode]
          change right = (weave (rightKids.map (toList h)) after).length
          rw [weave_length (rightKids.map (toList h)) after (by
            rw [List.length_map, hrightKids_len, hafter_len])]
          have hsum_eq : ((rightKids.map (toList h)).map List.length).sum =
              (rightKids.map (total h)).sum := by
            rw [map_toList_length_eq_total
              (h := h) (low := least - 1) (kids := rightKids)
              (fun kid hk => hall7 kid (List.mem_of_mem_drop hk))]
          rw [hsum_eq, hafter_len]
          dsimp only [right]
          rw [show least - 1 = 7 from rfl]
        · intro kid hk
          exact hall7 kid (List.mem_of_mem_drop hk)
      let allKids := kids.map (toList h)
      have hto_def : toList (h + 1) n = weave allKids entries := rfl
      have hmap_drop : allKids.drop 7 =
          toList h kid7 :: rightKids.map (toList h) := by
        dsimp only [allKids]
        rw [← List.map_drop]
        rw [hdrop_kids]
        simp only [List.map_cons]
        congr 1
      have hmap_left : leftKids.map (toList h) =
          allKids.take 7 ++ [toList h kid7] := by
        rw [hleftKids_eq, List.map_append, List.map_singleton]
        congr 1
        dsimp only [allKids]
        rw [List.map_take]
      have hlen_all : allKids.length = entries.length + 1 := by
        dsimp only [allKids]
        rw [List.length_map, hlen_kids, hlen_entries]
      have htake7_all_len : (allKids.take 7).length = 7 := by
        rw [List.length_take]
        apply Nat.min_eq_left
        rw [hlen_all, hlen_entries]
        decide
      have htake7_entries_len : (entries.take 7).length = 7 := by
        rw [List.length_take, hlen_entries]
        decide
      have hsplit_old := weave_take_drop 7 allKids entries hlen_all (by
        rw [hlen_entries]; decide)
      have hsplit_left := weave_take_drop 7 (leftKids.map (toList h))
        (entries.take 7) (by
          rw [List.length_map, hleftKids_len, htake7_entries_len]) (by
          rw [htake7_entries_len]; decide)
      have htake_left : (leftKids.map (toList h)).take 7 = allKids.take 7 := by
        rw [hmap_left]
        simpa only [htake7_all_len] using
          take_prefix (allKids.take 7) [toList h kid7]
      have hdrop_left : (leftKids.map (toList h)).drop 7 =
          [toList h kid7] := by
        rw [hmap_left]
        simpa only [htake7_all_len] using
          drop_prefix (allKids.take 7) [toList h kid7]
      have htake_take : (entries.take 7).take 7 = entries.take 7 :=
        List.take_of_length_le (Nat.le_of_eq htake7_entries_len)
      have hdrop_take : (entries.take 7).drop 7 = [] :=
        List.drop_of_length_le (Nat.le_of_eq htake7_entries_len)
      have hweave_left : weave (leftKids.map (toList h)) (entries.take 7) =
          weave (allKids.take 7) (entries.take 7) ++ toList h kid7 := by
        rw [hsplit_left, htake_left, hdrop_left, htake_take, hdrop_take]
        rfl
      have hdrop_entries7 : entries.drop 7 = mid :: after := by
        have h := hdrop_entries
        rw [show least - 1 = 7 from rfl] at h
        exact h
      have hweave_split : weave allKids entries =
          (weave (leftKids.map (toList h)) (entries.take 7)) ++
            mid :: weave (rightKids.map (toList h)) after := by
        have hstep : weave (toList h kid7 :: rightKids.map (toList h))
            (mid :: after) =
            toList h kid7 ++ mid ::
              weave (rightKids.map (toList h)) after := rfl
        rw [hsplit_old, hmap_drop, hdrop_entries7, hstep]
        rw [← List.append_assoc, ← hweave_left]
      have hto_split : toList (h + 1) n =
          toList (h + 1) leftNode ++ mid :: toList (h + 1) rightNode := by
        rw [hto_def, hweave_split]
        dsimp only [toList, leftNode, rightNode]
        rw [show entries.take (least - 1) = entries.take 7 from by
          rw [show least - 1 = 7 from rfl]]
      refine ⟨leftNode, mid, rightNode, ?_, ?_, hright_good, ?_, ?_, ?_⟩
      · rw [halve.eq_2, hdrop_entries]
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [htake_entries_len]; decide
        · rw [htake_entries_len]; decide
        · dsimp only [leftNode]
          rw [hleftKids_len, htake_entries_len]
        · dsimp only [leftNode]
          have hright_len := hright_good.2.2.2.1
          change Inner.total n - (right + 1) =
            (weave (leftKids.map (toList h)) (entries.take (least - 1))).length
          rw [show (entries.take (least - 1)) = entries.take 7 from by
            rw [show least - 1 = 7 from rfl]]
          have htotal_split : Inner.total n =
              (weave (leftKids.map (toList h)) (entries.take 7)).length + 1 +
                (weave (rightKids.map (toList h)) after).length := by
            have h := htot7
            rw [hto_def, hweave_split] at h
            rw [h, List.length_append, List.length_cons]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          have hright_eq : (weave (rightKids.map (toList h)) after).length =
              right := by
            change (toList (h + 1) rightNode).length = right
            rw [← hright_len]
          have hsum : Inner.total n =
              (weave (leftKids.map (toList h)) (entries.take 7)).length +
                (right + 1) := by
            rw [htotal_split, hright_eq]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [hsum, Nat.add_sub_cancel]
        · intro kid hk
          dsimp only [leftNode] at hk
          exact hall7 kid (mem_of_mem_take hk)
      · change (Inner.entries leftNode).length = least - 1
        dsimp only [leftNode]
        rw [htake_entries_len, show least - 1 = 7 from rfl]
      · change (Inner.entries rightNode).length = least - 1
        dsimp only [rightNode]
        rw [hafter_len, show least - 1 = 7 from rfl]
      · dsimp only [toList]
        exact hto_split

private theorem splitKid_some {α : Type} (h : Nat) (n : Node α (h + 1))
    (i low : Nat) (kid : Node α h) :
    Good (h + 1) low n → count (h + 1) n < most →
    i ≤ (Inner.entries n).length → (listAt? ((Inner.kids n)) (i)) = some kid →
    count h kid = most →
    ∃ n' left middle right,
      splitKid h n i = some n' ∧
      Good (h + 1) low n' ∧
      toList (h + 1) n' = toList (h + 1) n ∧
      Inner.total n' = Inner.total n ∧
      (Inner.entries n').length = (Inner.entries n).length + 1 ∧
      n' = Inner.mk (Inner.total n)
        ((Inner.entries n).take i ++ middle :: (Inner.entries n).drop i)
        ((Inner.kids n).take i ++ left :: right :: (Inner.kids n).drop (i + 1)) ∧
      Good h 7 left ∧ Good h 7 right ∧
      count h left = least - 1 ∧ count h right = least - 1 ∧
      toList h kid = toList h left ++ middle :: toList h right := by
  intro good hnotfull hi hgetKid hfullKid
  rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
  let entries := Inner.entries n
  let kids := Inner.kids n
  have hmem : kid ∈ kids := listAt?_mem hgetKid
  have hgood_kid : Good h (least - 1) kid := hall kid hmem
  have hgood7_kid : Good h 7 kid := good_full_seven hgood_kid hfullKid
  rcases halve_some h kid hgood7_kid hfullKid with
    ⟨left, middle, right, hhalve_eq, hleft_good, hright_good,
      hleft_count, hright_count, hkid_split⟩
  have hi_kids : i ≤ kids.length := by
    rw [hlenkids]
    exact Nat.le_trans hi (Nat.le_succ entries.length)
  have hi_lt_kids : i < kids.length := by
    rw [hlenkids]
    exact Nat.lt_succ_of_le hi
  let entries' := entries.take i ++ middle :: entries.drop i
  let kids' := kids.take i ++ left :: right :: kids.drop (i + 1)
  let n' := Inner.mk (Inner.total n) entries' kids'
  have hnotfull' : entries.length < most := hnotfull
  have htake_entries_len : (entries.take i).length = i := by
    rw [List.length_take]
    exact Nat.min_eq_left hi
  have htake_kids_len : (kids.take i).length = i := by
    rw [List.length_take]
    exact Nat.min_eq_left hi_kids
  have hentries_len : entries'.length = entries.length + 1 := by
    dsimp only [entries']
    rw [List.length_append, List.length_cons, htake_entries_len,
      List.length_drop]
    rw [show i + (entries.length - i + 1) =
      (i + (entries.length - i)) + 1 by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm], Nat.add_sub_of_le hi]
  have hkids_len : kids'.length = entries.length + 2 := by
    dsimp only [kids', entries]
    rw [List.length_append, List.length_cons, List.length_cons,
      htake_kids_len, List.length_drop, hlenkids]
    rw [Nat.add_sub_add_right]
    rw [show i + (n.entries.length - i + 1 + 1) =
      i + ((n.entries.length - i) + 2) by
        rw [Nat.add_assoc (n.entries.length - i) 1 1],
      ← Nat.add_assoc i (n.entries.length - i) 2,
      Nat.add_sub_of_le hi]
  have hmap_kids' : kids'.map (toList h) =
      (kids.map (toList h)).take i ++
        toList h left :: toList h right :: (kids.map (toList h)).drop (i + 1) := by
    dsimp only [kids']
    rw [List.map_append, List.map_take, List.map_cons, List.map_cons,
      List.map_drop]
  have hlen_ks : (kids.map (toList h)).length = entries.length + 1 := by
    rw [List.length_map]
    exact hlenkids
  have hget_ks : (listAt? ((kids.map (toList h))) (i)) = some (toList h kid) := by
    rw [listAt?_map, hgetKid]
    rfl
  have hto_new_weave : toList (h + 1) n' =
      weave (((kids.map (toList h)).take i) ++
          toList h left :: toList h right ::
            ((kids.map (toList h)).drop (i + 1)))
        (entries.take i ++ middle :: entries.drop i) := by
    dsimp only [n', entries', toList]
    rw [hmap_kids']
  have hto_eq : toList (h + 1) n' = toList (h + 1) n := by
    rw [hto_new_weave,
      weave_split_child_eq i (kids.map (toList h)) entries (toList h kid)
        (toList h left) (toList h right) middle hlen_ks hi hget_ks hkid_split]
    rfl
  have htotal_new : Inner.total n' = (toList (h + 1) n').length := by
    dsimp only [n']
    rw [hto_eq]
    exact htot
  have hchildren_good : ∀ kid' ∈ kids', Good h (least - 1) kid' := by
    intro kid' hk
    dsimp only [kids'] at hk
    rcases List.mem_append.mp hk with hprefix | hsuffix
    · rcases mem_take_iff_listAt?.mp hprefix with ⟨_, _, hje⟩
      exact hall kid' (listAt?_mem hje)
    · rcases List.mem_cons.mp hsuffix with rfl | hsuffix2
      · exact hleft_good
      · rcases List.mem_cons.mp hsuffix2 with rfl | hdropmem
        · exact hright_good
        · exact hall kid' (List.mem_of_mem_drop hdropmem)
  have hgood_new : Good (h + 1) low n' := by
    refine ⟨?_, ?_, ?_, ?_, hchildren_good⟩
    · rw [show (Inner.entries n').length = entries'.length from rfl]
      rw [hentries_len]
      exact Nat.le_trans hlow (Nat.le_succ entries.length)
    · rw [show (Inner.entries n').length = entries'.length from rfl]
      rw [hentries_len]
      exact Nat.succ_le_of_lt hnotfull'
    · rw [show (Inner.entries n').length = entries'.length from rfl,
        show (Inner.kids n').length = kids'.length from rfl,
        hentries_len, hkids_len]
    · exact htotal_new
  have hsplit_eq : splitKid h n i = some n' := by
    dsimp only [splitKid]
    rw [hgetKid]
    simp only [Bind.bind, Option.bind, Option.bind_some]
    rw [hhalve_eq]
    rfl
  refine ⟨n', left, middle, right, hsplit_eq, hgood_new, hto_eq, rfl,
    ?_, ?_, hleft_good, hright_good, hleft_count, hright_count, hkid_split⟩
  · change entries'.length = entries.length + 1
    exact hentries_len
  · rfl

private theorem childAt_basic_le {α : Type} (ks : List (List α)) (es : List α)
    (rank : Nat) (hlen : ks.length = es.length + 1)
    (hrank : rank ≤ (weave ks es).length) :
    let p := childAt (ks.map List.length) rank
    p.1 < ks.length ∧
    (∃ kid : List α, (listAt? (ks) (p.1)) = some kid ∧ p.2 ≤ kid.length) ∧
    rank = p.1 + ((ks.take p.1).map List.length).sum + p.2 := by
  by_cases hlt : rank < (weave ks es).length
  · have hs := childAt_weave ks es rank hlen hlt
    dsimp only at hs
    have hoff := childAt_offset_le ks es rank hlen (Nat.le_of_lt hlt)
    dsimp only at hoff
    have hp1 : (childAt (ks.map List.length) rank).1 < ks.length := hs.1
    rcases listAt?_some_of_lt hp1 with ⟨kid, hget⟩
    have hprops := hs.2 kid hget
    exact ⟨hp1, ⟨kid, hget, hprops.1⟩, hoff⟩
  · have heq : rank = (weave ks es).length :=
      Nat.le_antisymm hrank (Nat.le_of_not_lt hlt)
    rcases childAt_weave_end ks es hlen with ⟨kid, hget, hchild⟩
    have heq_idx : (childAt (ks.map List.length) rank).1 = es.length := by
      rw [heq, hchild]
    have hlt_idx : (childAt (ks.map List.length) rank).1 < ks.length := by
      rw [heq_idx]
      exact listAt?_some_lt hget
    have hget' : (listAt? (ks) ((childAt (ks.map List.length) rank).1)) = some kid := by
      rw [heq_idx]
      exact hget
    have hinside_eq : (childAt (ks.map List.length) rank).2 = kid.length := by
      rw [heq, hchild]
    refine ⟨hlt_idx, ⟨kid, hget', ?_⟩, ?_⟩
    · rw [hinside_eq]
      exact Nat.le_refl _
    · have hoff := childAt_offset_le ks es rank hlen hrank
      dsimp only at hoff
      exact hoff

private theorem mem_set_imp {α : Type} {l : List α} {i : Nat} {a y : α}
    (h : y ∈ l.set i a) : y = a ∨ y ∈ l := by
  induction l generalizing i with
  | nil =>
      rw [List.set_nil] at h
      exact absurd h List.not_mem_nil
  | cons x xs ih =>
      cases i with
      | zero =>
          rw [List.set_cons_zero] at h
          rcases List.mem_cons.mp h with hya | hyxs
          · exact Or.inl hya
          · exact Or.inr (List.mem_cons_of_mem x hyxs)
      | succ i' =>
          rw [List.set_cons_succ] at h
          rcases List.mem_cons.mp h with hyx | hyxs
          · exact Or.inr (by rw [hyx]; exact List.mem_cons_self)
          · rcases ih hyxs with hya | hymem
            · exact Or.inl hya
            · exact Or.inr (List.mem_cons_of_mem x hymem)

private theorem length_take_insert_drop {α : Type} (l : List α) (rank : Nat) (x : α)
    (h : rank ≤ l.length) :
    (l.take rank ++ x :: l.drop rank).length = l.length + 1 := by
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop,
    Nat.min_eq_left h]
  rw [← Nat.add_assoc rank (l.length - rank) 1, Nat.add_sub_of_le h]

private theorem insertInnerNode {α : Type} (h low : Nat) (n : Node α (h + 1))
    (i inside rank : Nat) (kidOld kidNew : Node α h) (x : α)
    (good : Good (h + 1) low n)
    (hi : i ≤ (Inner.entries n).length)
    (hgetKid : (listAt? ((Inner.kids n)) (i)) = some kidOld)
    (hinside : inside ≤ (toList h kidOld).length)
    (hgoodNew : Good h (least - 1) kidNew)
    (hlistNew : toList h kidNew =
      (toList h kidOld).take inside ++ x :: (toList h kidOld).drop inside)
    (hrank : rank = i +
      (((Inner.kids n).take i).map (fun kid => (toList h kid).length)).sum + inside)
    (hrank_le : rank ≤ (toList (h + 1) n).length) :
    let out := Inner.mk (Inner.total n + 1) (Inner.entries n)
      ((Inner.kids n).set i kidNew)
    Good (h + 1) low out ∧
    total (h + 1) out = total (h + 1) n + 1 ∧
    toList (h + 1) out =
      (toList (h + 1) n).take rank ++ x :: (toList (h + 1) n).drop rank := by
  rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
  let kids := Inner.kids n
  let es := Inner.entries n
  let ks := kids.map (toList h)
  let out := Inner.mk (Inner.total n + 1) es (kids.set i kidNew)
  have hi_ks : i < ks.length := by
    dsimp only [ks]
    rw [List.length_map, hlenkids]
    exact Nat.lt_succ_of_le hi
  have hget_ks : (listAt? (ks) (i)) = some (toList h kidOld) := by
    dsimp only [ks]
    rw [listAt?_map, hgetKid]
    rfl
  have htake_map : ks.take i = (kids.take i).map (toList h) := by
    dsimp only [ks]
    exact (List.map_take).symm
  have hsum_eq : ((ks.take i).map List.length).sum =
      ((kids.take i).map (fun kid => (toList h kid).length)).sum := by
    rw [htake_map, List.map_map]
    rfl
  have hlen_ks : ks.length = es.length + 1 := by
    dsimp only [ks]
    rw [List.length_map]
    exact hlenkids
  have hupdate := weave_set_child_insert i ks es (toList h kidOld) (toList h kidNew)
    x inside hlen_ks hi hget_ks hinside hlistNew
  have hrank_weave : rank = i + ((ks.take i).map List.length).sum + inside := by
    rw [hrank, hsum_eq]
  have hto_out : toList (h + 1) out =
      (toList (h + 1) n).take rank ++ x :: (toList (h + 1) n).drop rank := by
    dsimp only [out, toList]
    rw [List.map_set]
    change weave (ks.set i (toList h kidNew)) es =
      (weave ks es).take rank ++ x :: (weave ks es).drop rank
    rw [hrank_weave]
    exact hupdate
  have hlen_out : (toList (h + 1) out).length = (toList (h + 1) n).length + 1 := by
    have h := congrArg List.length hto_out
    rw [length_take_insert_drop _ rank x hrank_le] at h
    exact h
  have hgood_out : Good (h + 1) low out := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change low ≤ es.length
      exact hlow
    · change es.length ≤ most
      exact hmost
    · change (kids.set i kidNew).length = es.length + 1
      rw [List.length_set]
      dsimp only [kids, es]
      exact hlenkids
    · change Inner.total n + 1 = (toList (h + 1) out).length
      rw [hlen_out, ← htot]
    · intro kid hk
      dsimp only [out] at hk
      rcases mem_set_imp hk with rfl | hkold
      · exact hgoodNew
      · exact hall kid hkold
  exact ⟨hgood_out, rfl, hto_out⟩

private theorem insertInto_spec {α : Type} :
    ∀ (h : Nat) (n : Node α h) (low rank : Nat) (x : α),
    Good h low n → count h n < most →
    rank ≤ (toList h n).length →
    ∃ n', insertInto h n rank x = some n' ∧
      Good h low n' ∧
      total h n' = total h n + 1 ∧
      toList h n' = (toList h n).take rank ++ x :: (toList h n).drop rank
  | 0, n, low, rank, x, good, hnotfull, hrank => by
      rcases good with ⟨hlow, hmost, htot⟩
      let es := Leaf.entries n
      have hrank_es : rank ≤ es.length := hrank
      let es' := es.take rank ++ x :: es.drop rank
      let out := Leaf.mk (Leaf.total n + 1) es'
      have hlen' : es'.length = es.length + 1 :=
        length_take_insert_drop es rank x hrank_es
      have hnotfull_es : es.length < most := hnotfull
      have hgood_out : Good 0 low out := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [out]
          rw [hlen']
          exact Nat.le_trans hlow (Nat.le_succ es.length)
        · dsimp only [out]
          rw [hlen']
          exact Nat.succ_le_of_lt hnotfull_es
        · dsimp only [out]
          change Leaf.total n + 1 = es'.length
          rw [hlen']
          dsimp only [es]
          rw [htot]
      have hins : insertInto 0 n rank x = some out := by
        rw [insertInto.eq_1]
        rfl
      refine ⟨out, hins, hgood_out, rfl, ?_⟩
      dsimp only [toList, out, es', es]
  | h + 1, n, low, rank, x, good, hnotfull, hrank => by
      have good0 : Good (h + 1) low n := good
      rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
      let entries := Inner.entries n
      let kids := Inner.kids n
      let ks := kids.map (toList h)
      have hnotfull' : entries.length < most := hnotfull
      have hlen_ks : ks.length = entries.length + 1 := by
        dsimp only [ks]
        rw [List.length_map]
        exact hlenkids
      have hto_def : toList (h + 1) n = weave ks entries := rfl
      have hrank_len : rank ≤ (weave ks entries).length := by
        rw [← hto_def]
        exact hrank
      let p := childAt (ks.map List.length) rank
      have hbasic := childAt_basic_le ks entries rank hlen_ks hrank_len
      change p.1 < ks.length ∧
        (∃ kid : List α, (listAt? (ks) (p.1)) = some kid ∧ p.2 ≤ kid.length) ∧
        rank = p.1 + ((ks.take p.1).map List.length).sum + p.2 at hbasic
      rcases hbasic with ⟨hp_lt, hkidEx, hoffEq⟩
      rcases hkidEx with ⟨kidList, hgetKidList, hinsideLe⟩
      have hall_kids : ∀ kid ∈ kids, Good h (least - 1) kid := by
        intro kid hk
        exact hall kid (by simpa only [kids] using hk)
      have hmap_total : ks.map List.length = kids.map (total h) := by
        dsimp only [ks]
        exact map_toList_length_eq_total hall_kids
      have hchild_total : childAt (kids.map (total h)) rank = p := by
        dsimp only [p]
        rw [← hmap_total]
      have hlen_ks_kids : ks.length = kids.length := by
        dsimp only [ks]
        rw [List.length_map]
      have hp_kids : p.1 < kids.length := by
        rw [← hlen_ks_kids]
        exact hp_lt
      rcases listAt?_some_of_lt hp_kids with ⟨nodeKid, hgetKids⟩
      have hgetKs : (listAt? (ks) (p.1)) = some (toList h nodeKid) := by
        dsimp only [ks]
        rw [listAt?_map, hgetKids]
        rfl
      have hkidList_eq : kidList = toList h nodeKid :=
        Option.some.inj (hgetKidList.symm.trans hgetKs)
      rw [hkidList_eq] at hinsideLe
      have hmemKid : nodeKid ∈ kids := listAt?_mem hgetKids
      have hgoodKid : Good h (least - 1) nodeKid := hall_kids nodeKid hmemKid
      have hsum_take : ((ks.take p.1).map List.length).sum =
          ((kids.take p.1).map (fun kid => (toList h kid).length)).sum := by
        dsimp only [ks]
        rw [← List.map_take, List.map_map]
        rfl
      have hrank_offset : rank = p.1 +
          ((kids.take p.1).map (fun kid => (toList h kid).length)).sum + p.2 := by
        rw [hoffEq, hsum_take]
      have hi_entries : p.1 ≤ entries.length := by
        have hlt := hp_lt
        rw [hlen_ks] at hlt
        exact Nat.lt_succ_iff.mp hlt
      by_cases hfullKid : count h nodeKid = most
      · have hgetKidsInner : (listAt? ((Inner.kids n)) (p.1)) = some nodeKid := hgetKids
        rcases splitKid_some h n p.1 low nodeKid good0 hnotfull hi_entries
          hgetKidsInner hfullKid with
          ⟨nSplit, left, middle, right, hsplitEq, hgoodSplit, htoSplit, htotalSplit,
            hentriesSplitLen, hnSplitRep, hleftGood, hrightGood,
            hleftCount, hrightCount, hkidSplit⟩
        have hentries_split : Inner.entries nSplit =
            entries.take p.1 ++ middle :: entries.drop p.1 := by
          rw [hnSplitRep]
        have hkids_split : Inner.kids nSplit =
            kids.take p.1 ++ left :: right :: kids.drop (p.1 + 1) := by
          rw [hnSplitRep]
        have htake_kids_len : (kids.take p.1).length = p.1 := by
          rw [List.length_take]
          exact Nat.min_eq_left (Nat.le_of_lt hp_kids)
        have hleftIndex : (listAt? ((Inner.kids nSplit)) (p.1)) = some left := by
          rw [hkids_split, listAt?_append]
          have hnot : ¬ p.1 < (kids.take p.1).length := by
            rw [htake_kids_len]
            exact Nat.lt_irrefl _
          rw [ite_eq_right hnot, htake_kids_len, Nat.sub_self]
          rw [listAt?_cons_zero]
        have hrightIndex : (listAt? ((Inner.kids nSplit)) (p.1 + 1)) = some right := by
          rw [hkids_split, listAt?_append]
          have hnot : ¬ p.1 + 1 < (kids.take p.1).length := by
            rw [htake_kids_len]
            exact Nat.lt_asymm (Nat.lt_succ_self p.1)
          rw [ite_eq_right hnot]
          have hsub : p.1 + 1 - (kids.take p.1).length = 1 := by
            rw [htake_kids_len]
            exact Nat.add_sub_cancel_left p.1 1
          rw [hsub, show (1 : Nat) = 0 + 1 from rfl,
            listAt?_cons_succ, listAt?_cons_zero]
        have htake_split_prefix : (Inner.kids nSplit).take p.1 = kids.take p.1 := by
          rw [hkids_split, take_append_eq, htake_kids_len, Nat.sub_self,
            List.take_zero, List.append_nil]
          exact List.take_of_length_le (Nat.le_of_eq htake_kids_len)
        have htake_split_prefix_succ : (Inner.kids nSplit).take (p.1 + 1) =
            kids.take p.1 ++ [left] := by
          rw [hkids_split, take_append_eq, htake_kids_len]
          have htake_left : List.take (p.1 + 1) (kids.take p.1) = kids.take p.1 :=
            List.take_of_length_le (by rw [htake_kids_len]; exact Nat.le_succ p.1)
          rw [htake_left]
          have hsub : p.1 + 1 - p.1 = 1 := Nat.add_sub_cancel_left p.1 1
          rw [hsub, List.take_succ_cons, List.take_zero]
        have hi_split : p.1 ≤ (Inner.entries nSplit).length := by
          rw [hentriesSplitLen]
          exact Nat.le_trans hi_entries (Nat.le_succ entries.length)
        have hi_split_succ : p.1 + 1 ≤ (Inner.entries nSplit).length := by
          rw [hentriesSplitLen]
          exact Nat.succ_le_succ hi_entries
        have hrank_le_split : rank ≤ (toList (h + 1) nSplit).length := by
          rw [htoSplit]
          exact hrank
        by_cases hgtLeft : p.2 > total h left
        · -- insert into right child
          have hrightTotalEq : total h left = (toList h left).length := good_total hleftGood
          have hrec := insertInto_spec h right (least - 1)
            (p.2 - (total h left + 1)) x hrightGood (by
              rw [hrightCount]; decide) (by
              have hle1 : (toList h left).length + 1 ≤ p.2 := by
                have hgt := hgtLeft
                rw [hrightTotalEq] at hgt
                exact Nat.succ_le_of_lt hgt
              have hlenKid : (toList h nodeKid).length =
                  (toList h left).length + 1 + (toList h right).length := by
                have hlenEq := congrArg List.length hkidSplit
                rw [List.length_append, List.length_cons] at hlenEq
                calc (toList h nodeKid).length
                    = (toList h left).length + ((toList h right).length + 1) := hlenEq
                  _ = (toList h left).length + 1 + (toList h right).length := by
                      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              have hle2 : p.2 ≤ ((toList h left).length + 1) +
                  (toList h right).length := by
                have hinsLe := hinsideLe
                rw [hlenKid] at hinsLe
                exact hinsLe
              have hsubeq : ((toList h left).length + 1) +
                    (p.2 - ((toList h left).length + 1)) = p.2 :=
                Nat.add_sub_of_le hle1
              have htmp : ((toList h left).length + 1) +
                    (p.2 - ((toList h left).length + 1)) ≤
                  ((toList h left).length + 1) + (toList h right).length := by
                rw [hsubeq]
                exact hle2
              rw [hrightTotalEq]
              exact (Nat.add_le_add_iff_left).mp htmp)
          rcases hrec with ⟨kidNew, hinsRight, hgoodNew, htotNew, hlistNew⟩
          have hlenKid : (toList h nodeKid).length =
              (toList h left).length + 1 + (toList h right).length := by
            have hlenEq := congrArg List.length hkidSplit
            rw [List.length_append, List.length_cons] at hlenEq
            calc (toList h nodeKid).length
                = (toList h left).length + ((toList h right).length + 1) := hlenEq
              _ = (toList h left).length + 1 + (toList h right).length := by
                  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          have hsum_succ : ((Inner.kids nSplit).take (p.1 + 1)).map
                (fun kid => (toList h kid).length) =
              ((kids.take p.1).map (fun kid => (toList h kid).length)) ++
                [(toList h left).length] := by
            rw [htake_split_prefix_succ, List.map_append, List.map_singleton]
          have hrank_offset_right : rank = (p.1 + 1) +
              (((Inner.kids nSplit).take (p.1 + 1)).map
                (fun kid => (toList h kid).length)).sum +
              (p.2 - (total h left + 1)) := by
            rw [hsum_succ, List.sum_append]
            simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
            rw [hrightTotalEq, hrank_offset]
            have hle1 : (toList h left).length + 1 ≤ p.2 := by
              have hgt := hgtLeft
              rw [hrightTotalEq] at hgt
              exact Nat.succ_le_of_lt hgt
            have hsubeq : ((toList h left).length + 1) +
                (p.2 - ((toList h left).length + 1)) = p.2 :=
              Nat.add_sub_of_le hle1
            have hL : p.1 +
                  (List.map (fun kid => (toList h kid).length) (List.take p.1 kids)).sum + p.2 =
                p.1 +
                  (List.map (fun kid => (toList h kid).length) (List.take p.1 kids)).sum +
                  (((toList h left).length + 1) +
                    (p.2 - ((toList h left).length + 1))) := by
              rw [hsubeq]
            rw [hL]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          let out := Inner.mk (Inner.total nSplit + 1) (Inner.entries nSplit)
            ((Inner.kids nSplit).set (p.1 + 1) kidNew)
          have hin := insertInnerNode h low nSplit (p.1 + 1)
            (p.2 - (total h left + 1)) rank right kidNew x hgoodSplit
            hi_split_succ hrightIndex (by
              have hle1 : (toList h left).length + 1 ≤ p.2 := by
                have hgt := hgtLeft
                rw [hrightTotalEq] at hgt
                exact Nat.succ_le_of_lt hgt
              have hle2 : p.2 ≤ ((toList h left).length + 1) +
                  (toList h right).length := by
                have hinsLe := hinsideLe
                rw [hlenKid] at hinsLe
                exact hinsLe
              have hsubeq : ((toList h left).length + 1) +
                    (p.2 - ((toList h left).length + 1)) = p.2 :=
                Nat.add_sub_of_le hle1
              have htmp : ((toList h left).length + 1) +
                    (p.2 - ((toList h left).length + 1)) ≤
                  ((toList h left).length + 1) + (toList h right).length := by
                rw [hsubeq]
                exact hle2
              rw [hrightTotalEq]
              exact (Nat.add_le_add_iff_left).mp htmp)
            hgoodNew hlistNew hrank_offset_right hrank_le_split
          dsimp only at hin
          have hins : insertInto (h + 1) n rank x = some out := by
            have hct := hchild_total
            have hgk := hgetKids
            have hfk := hfullKid
            have hsp := hsplitEq
            have hgl := hleftIndex
            have hgr := hrightIndex
            have hcond := hgtLeft
            have hik := hinsRight
            dsimp only [kids, entries, p] at hct hgk hfk hsp hgl hgr hcond hik
            dsimp only [out, entries, kids, p]
            simp only [insertInto.eq_2]
            simp [hct, hgk, hfk, hsp, hgl, hgr, hcond, hik,
              Bind.bind, Option.bind]
            rfl
          refine ⟨out, hins, hin.1, ?_, ?_⟩
          · rw [hin.2.1]
            change Inner.total nSplit + 1 = Inner.total n + 1
            rw [htotalSplit]
          · rw [hin.2.2, htoSplit]
        · -- insert into left child
          have hleft_le : p.2 ≤ (toList h left).length := by
            have hle := Nat.le_of_not_lt hgtLeft
            rwa [good_total hleftGood] at hle
          have hrec := insertInto_spec h left (least - 1) p.2 x hleftGood (by
            rw [hleftCount]; decide) hleft_le
          rcases hrec with ⟨kidNew, hinsLeft, hgoodNew, htotNew, hlistNew⟩
          have hrank_offset_left : rank = p.1 +
              (((Inner.kids nSplit).take p.1).map
                (fun kid => (toList h kid).length)).sum + p.2 := by
            rw [htake_split_prefix]
            exact hrank_offset
          let out := Inner.mk (Inner.total nSplit + 1) (Inner.entries nSplit)
            ((Inner.kids nSplit).set p.1 kidNew)
          have hin := insertInnerNode h low nSplit p.1 p.2 rank left kidNew x
            hgoodSplit hi_split hleftIndex hleft_le hgoodNew hlistNew
            hrank_offset_left hrank_le_split
          dsimp only at hin
          have hins : insertInto (h + 1) n rank x = some out := by
            have hct := hchild_total
            have hgk := hgetKids
            have hfk := hfullKid
            have hsp := hsplitEq
            have hgl := hleftIndex
            have hcond : ¬ p.2 > total h left := hgtLeft
            have hik := hinsLeft
            dsimp only [kids, entries, p] at hct hgk hfk hsp hgl hcond hik
            dsimp only [out, entries, kids, p]
            simp only [insertInto.eq_2]
            simp [hct, hgk, hfk, hsp, hgl, hcond, hik,
              Bind.bind, Option.bind]
            rfl
          refine ⟨out, hins, hin.1, ?_, ?_⟩
          · rw [hin.2.1]
            change Inner.total nSplit + 1 = Inner.total n + 1
            rw [htotalSplit]
          · rw [hin.2.2, htoSplit]
      · have hcountKid : count h nodeKid < most :=
          Nat.lt_of_le_of_ne (good_count_le hgoodKid) hfullKid
        have hrec := insertInto_spec h nodeKid (least - 1) p.2 x hgoodKid
          hcountKid hinsideLe
        rcases hrec with ⟨kidNew, hinsKid, hgoodNew, htotNew, hlistNew⟩
        let out := Inner.mk (Inner.total n + 1) entries (kids.set p.1 kidNew)
        have hin := insertInnerNode h low n p.1 p.2 rank nodeKid kidNew x good0
          hi_entries hgetKids hinsideLe hgoodNew hlistNew hrank_offset hrank
        dsimp only at hin
        have hins : insertInto (h + 1) n rank x = some out := by
          have hct := hchild_total
          have hgk := hgetKids
          have hfk := hfullKid
          have hik := hinsKid
          dsimp only [kids, entries, p] at hct hgk hfk hik
          dsimp only [out, entries, kids, p]
          simp only [insertInto.eq_2]
          simp [hct, hgk, hfk, hik, Bind.bind, Option.bind]
          rfl
        exact ⟨out, hins, hin.1, hin.2.1, hin.2.2⟩

/-- Insertion never stops half way, puts the entry at its rank and keeps the
    shape of the tree. -/
theorem insert_ok {α : Type} (tree : Tree α) (rank : Nat) (x : α) (good : tree.Good)
    (fits : rank ≤ tree.list.length) :
    ∃ out, tree.insert rank x = some out ∧ out.Good ∧
      out.list = tree.list.take rank ++ x :: tree.list.drop rank := by
  cases tree with
  | empty =>
      have hrank0 : rank = 0 := Nat.le_zero.mp fits
      subst rank
      let n0 : Node α 0 := Leaf.mk 0 []
      have hgood0 : Good 0 0 n0 := by
        refine ⟨Nat.zero_le _, ?_, rfl⟩
        change (0 : Nat) ≤ most
        decide
      have hnotfull0 : count 0 n0 < most := by
        change (0 : Nat) < most
        decide
      have hfit0 : 0 ≤ (toList 0 n0).length := Nat.zero_le _
      rcases insertInto_spec 0 n0 0 0 x hgood0 hnotfull0 hfit0 with
        ⟨nOut, hins, hgoodOut, htotOut, hlistOut⟩
      have hTreeIns : Tree.insert .empty 0 x = some (Tree.root 0 nOut) := by
        dsimp only [Tree.insert]
        rw [hins]
        rfl
      rcases hgoodOut with ⟨_, hmostOut, htotGood⟩
      have htotVal : Leaf.total nOut = 1 := by
        simpa only [total, n0, Leaf.total, Nat.zero_add] using htotOut
      have hgoodOut1 : Good 0 1 nOut := by
        refine ⟨?_, hmostOut, htotGood⟩
        rw [← htotGood, htotVal]
        exact Nat.le_refl 1
      refine ⟨Tree.root 0 nOut, hTreeIns, ?_, ?_⟩
      · change Good 0 1 nOut
        exact hgoodOut1
      · change toList 0 nOut = ([] : List α).take 0 ++ x :: ([] : List α).drop 0
        rw [hlistOut]
        dsimp only [n0, toList]
  | root h n =>
      have good0 : Good h 1 n := good
      have fits0 : rank ≤ (toList h n).length := fits
      by_cases hfull : count h n = most
      · let top : Node α (h + 1) := Inner.mk (total h n) [] [n]
        have hlenTop : (Inner.entries top).length = 0 := rfl
        have hcountTop : count (h + 1) top < most := by
          change (Inner.entries top).length < most
          rw [hlenTop]
          decide
        have hgoodTop0 : Good (h + 1) 0 top := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hlenTop]
            exact Nat.zero_le _
          · rw [hlenTop]
            decide
          · dsimp only [top]
            rw [List.length_cons, List.length_nil, hlenTop, Nat.zero_add]
          · dsimp only [top, toList]
            rw [List.map_cons, List.map_nil]
            rw [show weave [toList h n] [] = toList h n from rfl]
            exact good_total good0
          · intro kid hk
            dsimp only [top] at hk
            rw [List.mem_singleton] at hk
            subst kid
            exact good_full_seven good0 hfull
        have hgetTop : (listAt? ((Inner.kids top)) (0)) = some n := by
          dsimp only [top]
          rfl
        have hiTop : 0 ≤ (Inner.entries top).length := Nat.zero_le _
        rcases splitKid_some h top 0 0 n hgoodTop0 hcountTop hiTop hgetTop hfull with
          ⟨nSplit, left, middle, right, hsplitEq, hgoodSplit0, htoSplit, htotalSplit,
            hentriesSplitLen, hnRep, hleftGood, hrightGood,
            hleftCount, hrightCount, hkidSplit⟩
        have hentries_nSplit : (Inner.entries nSplit).length = 1 := by
          rw [hentriesSplitLen]
          change (Inner.entries top).length + 1 = 1
          rw [hlenTop]
        have hgoodSplit1 : Good (h + 1) 1 nSplit := by
          rcases hgoodSplit0 with ⟨_, hmostSplit, hlenkidsSplit, htotSplit, hallSplit⟩
          refine ⟨?_, hmostSplit, hlenkidsSplit, htotSplit, hallSplit⟩
          rw [hentries_nSplit]
          exact Nat.le_refl 1
        have hnotfullSplit : count (h + 1) nSplit < most := by
          change (Inner.entries nSplit).length < most
          rw [hentries_nSplit]
          decide
        have hfitsSplit : rank ≤ (toList (h + 1) nSplit).length := by
          rw [htoSplit]
          exact fits0
        rcases insertInto_spec (h + 1) nSplit 1 rank x hgoodSplit1 hnotfullSplit
            hfitsSplit with
          ⟨outNode, hins, hgoodOut, htotOut, hlistOut⟩
        have hsp' := hsplitEq
        dsimp only [top] at hsp'
        have hTreeIns : Tree.insert (Tree.root h n) rank x =
            some (Tree.root (h + 1) outNode) := by
          simp only [Tree.insert]
          simp only [hfull, bind, Option.bind, hsp', hins]
          rfl
        refine ⟨Tree.root (h + 1) outNode, hTreeIns, hgoodOut, ?_⟩
        change toList (h + 1) outNode =
          (toList h n).take rank ++ x :: (toList h n).drop rank
        rw [hlistOut, htoSplit]
        rfl
      · have hcountLt : count h n < most :=
          Nat.lt_of_le_of_ne (good_count_le good0) hfull
        rcases insertInto_spec h n 1 rank x good0 hcountLt fits0 with
          ⟨outNode, hins, hgoodOut, htotOut, hlistOut⟩
        have hTreeIns : Tree.insert (Tree.root h n) rank x =
            some (Tree.root h outNode) := by
          simp only [Tree.insert]
          simp only [hfull, if_neg, bind, Option.bind, hins]
          rfl
        refine ⟨Tree.root h outNode, hTreeIns, hgoodOut, ?_⟩
        change toList h outNode =
          (toList h n).take rank ++ x :: (toList h n).drop rank
        exact hlistOut


private theorem length_take_delete {α : Type} (l : List α) (rank : Nat)
    (h : rank < l.length) :
    (l.take rank ++ l.drop (rank + 1)).length = l.length - 1 := by
  rw [List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt h)]
  exact add_sub_succ_eq_sub_one h

private theorem removeInnerNode {α : Type} (h low : Nat) (n : Node α (h + 1))
    (i inside rank : Nat) (kidOld kidNew : Node α h)
    (good : Good (h + 1) low n)
    (hi : i ≤ (Inner.entries n).length)
    (hgetKid : (listAt? ((Inner.kids n)) (i)) = some kidOld)
    (hinside : inside < (toList h kidOld).length)
    (hgoodNew : Good h (least - 1) kidNew)
    (hlistNew : toList h kidNew =
      (toList h kidOld).take inside ++ (toList h kidOld).drop (inside + 1))
    (hrank : rank = i +
      (((Inner.kids n).take i).map (fun kid => (toList h kid).length)).sum + inside)
    (hrank_lt : rank < (toList (h + 1) n).length) :
    let out := Inner.mk (Inner.total n - 1) (Inner.entries n)
      ((Inner.kids n).set i kidNew)
    Good (h + 1) low out ∧
    total (h + 1) out = total (h + 1) n - 1 ∧
    toList (h + 1) out =
      (toList (h + 1) n).take rank ++ (toList (h + 1) n).drop (rank + 1) := by
  rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
  let kids := Inner.kids n
  let es := Inner.entries n
  let ks := kids.map (toList h)
  let out := Inner.mk (Inner.total n - 1) es (kids.set i kidNew)
  have hi_ks : i < ks.length := by
    dsimp only [ks]
    rw [List.length_map, hlenkids]
    exact Nat.lt_succ_of_le hi
  have hget_ks : (listAt? (ks) (i)) = some (toList h kidOld) := by
    dsimp only [ks]
    rw [listAt?_map, hgetKid]
    rfl
  have htake_map : ks.take i = (kids.take i).map (toList h) := by
    dsimp only [ks]
    exact (List.map_take).symm
  have hsum_eq : ((ks.take i).map List.length).sum =
      ((kids.take i).map (fun kid => (toList h kid).length)).sum := by
    rw [htake_map, List.map_map]
    rfl
  have hlen_ks : ks.length = es.length + 1 := by
    dsimp only [ks]
    rw [List.length_map]
    exact hlenkids
  have hupdate := weave_set_child_delete i ks es (toList h kidOld)
    (toList h kidNew) inside hlen_ks hi hget_ks hinside hlistNew
  have hrank_weave : rank = i + ((ks.take i).map List.length).sum + inside := by
    rw [hrank, hsum_eq]
  have hto_out : toList (h + 1) out =
      (toList (h + 1) n).take rank ++ (toList (h + 1) n).drop (rank + 1) := by
    dsimp only [out, toList]
    rw [List.map_set]
    change weave (ks.set i (toList h kidNew)) es =
      (weave ks es).take rank ++ (weave ks es).drop (rank + 1)
    rw [hrank_weave]
    exact hupdate
  have hlen_out : (toList (h + 1) out).length = (toList (h + 1) n).length - 1 := by
    rw [hto_out]
    exact length_take_delete (toList (h + 1) n) rank hrank_lt
  have hgood_out : Good (h + 1) low out := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change low ≤ es.length
      exact hlow
    · change es.length ≤ most
      exact hmost
    · change (kids.set i kidNew).length = es.length + 1
      rw [List.length_set]
      dsimp only [kids, es]
      exact hlenkids
    · change Inner.total n - 1 = (toList (h + 1) out).length
      rw [hlen_out, ← htot]
    · intro kid hk
      dsimp only [out] at hk
      rcases mem_set_imp hk with rfl | hkold
      · exact hgoodNew
      · exact hall kid hkold
  exact ⟨hgood_out, rfl, hto_out⟩

private theorem weave_split_with_entry {α : Type} (i : Nat)
    (ks : List (List α)) (es : List α) (kid : List α) (e : α)
    (hlen : ks.length = es.length + 1) (hi : i < es.length)
    (hgetK : (listAt? (ks) (i)) = some kid) (hgetE : (listAt? (es) (i)) = some e) :
    weave ks es = weave (ks.take i) (es.take i) ++ kid ++ e ::
      weave (ks.drop (i + 1)) (es.drop (i + 1)) := by
  have hi_le : i ≤ es.length := Nat.le_of_lt hi
  have hsplit := weave_take_drop i ks es hlen hi_le
  have hks_drop : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hgetK
  have hes_drop : es.drop i = e :: es.drop (i + 1) :=
    drop_eq_cons_of_listAt? hgetE
  rw [hsplit, hks_drop, hes_drop]
  change weave (ks.take i) (es.take i) ++
    (kid ++ e :: weave (ks.drop (i + 1)) (es.drop (i + 1))) =
    (weave (ks.take i) (es.take i) ++ kid) ++
      e :: weave (ks.drop (i + 1)) (es.drop (i + 1))
  exact (List.append_assoc _ _ _).symm

private theorem weave_split_last {α : Type} (i : Nat)
    (ks : List (List α)) (es : List α) (kid : List α)
    (hlen : ks.length = es.length + 1) (hi : i = es.length)
    (hgetK : (listAt? (ks) (i)) = some kid) :
    weave ks es = weave (ks.take i) (es.take i) ++ kid := by
  have hi_le : i ≤ es.length := Nat.le_of_eq hi
  have hsplit := weave_take_drop i ks es hlen hi_le
  have hks_drop : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hgetK
  have htail : ks.drop (i + 1) = [] := by
    apply List.drop_of_length_le
    rw [hlen, hi]
    exact Nat.le_refl (es.length + 1)
  have hes_drop : es.drop i = [] := by
    rw [hi, List.drop_length]
  rw [hsplit, hks_drop, htail, hes_drop]
  rfl

private theorem weave_set_entry {α : Type} (i : Nat)
    (ks : List (List α)) (es : List α) (kid : List α) (x : α)
    (hlen : ks.length = es.length + 1) (hi : i < es.length)
    (hgetK : (listAt? (ks) (i)) = some kid) :
    weave ks (es.set i x) =
      weave (ks.take i) (es.take i) ++ kid ++ x ::
        weave (ks.drop (i + 1)) (es.drop (i + 1)) := by
  have hlen' : ks.length = (es.set i x).length + 1 := by
    rw [List.length_set]
    exact hlen
  have hi_le : i ≤ (es.set i x).length := by
    rw [List.length_set]
    exact Nat.le_of_lt hi
  have hsplit := weave_take_drop i ks (es.set i x) hlen' hi_le
  have hks_drop : ks.drop i = kid :: ks.drop (i + 1) :=
    drop_eq_cons_of_listAt? hgetK
  have hset_drop := set_drop i es x hi
  have hset_take := set_take i es x
  rw [hsplit, hset_take, hks_drop, hset_drop]
  change weave (ks.take i) (es.take i) ++
    (kid ++ x :: weave (ks.drop (i + 1)) (es.drop (i + 1))) =
    (weave (ks.take i) (es.take i) ++ kid) ++
      x :: weave (ks.drop (i + 1)) (es.drop (i + 1))
  exact (List.append_assoc _ _ _).symm

private theorem node_replace_delete_list {α : Type} (h : Nat)
    (n : Node α (h + 1)) (i inside rank : Nat)
    (kidOld kidNew : Node α h)
    (hlenkids : (Inner.kids n).length = (Inner.entries n).length + 1)
    (hi : i ≤ (Inner.entries n).length)
    (hgetKid : (listAt? ((Inner.kids n)) (i)) = some kidOld)
    (hinside : inside < (toList h kidOld).length)
    (hlistNew : toList h kidNew =
      (toList h kidOld).take inside ++ (toList h kidOld).drop (inside + 1))
    (hrank : rank = i +
      (((Inner.kids n).take i).map (fun kid => (toList h kid).length)).sum + inside) :
    toList (h + 1) (Inner.mk (Inner.total n - 1) (Inner.entries n)
      ((Inner.kids n).set i kidNew)) =
      (toList (h + 1) n).take rank ++ (toList (h + 1) n).drop (rank + 1) := by
  let kids := Inner.kids n
  let es := Inner.entries n
  let ks := kids.map (toList h)
  have hlen_ks : ks.length = es.length + 1 := by
    dsimp only [ks]
    rw [List.length_map]
    exact hlenkids
  have hget_ks : (listAt? (ks) (i)) = some (toList h kidOld) := by
    dsimp only [ks]
    rw [listAt?_map, hgetKid]
    rfl
  have htake_map : ks.take i = (kids.take i).map (toList h) := by
    dsimp only [ks]
    exact (List.map_take).symm
  have hsum_eq : ((ks.take i).map List.length).sum =
      ((kids.take i).map (fun kid => (toList h kid).length)).sum := by
    rw [htake_map, List.map_map]
    rfl
  have hupdate := weave_set_child_delete i ks es (toList h kidOld)
    (toList h kidNew) inside hlen_ks hi hget_ks hinside hlistNew
  have hrank_weave : rank = i + ((ks.take i).map List.length).sum + inside := by
    rw [hrank, hsum_eq]
  dsimp only [toList]
  rw [List.map_set]
  change weave (ks.set i (toList h kidNew)) es =
    (weave ks es).take rank ++ (weave ks es).drop (rank + 1)
  rw [hrank_weave]
  exact hupdate

private theorem count_joinNodes {α : Type} : ∀ (h : Nat) (a b : Node α h) (e : α),
    count h (joinNodes h a e b) = count h a + (count h b + 1)
  | 0, a, b, e => by
      change (Leaf.entries (joinNodes 0 a e b)).length =
        (Leaf.entries a).length + ((Leaf.entries b).length + 1)
      dsimp only [joinNodes]
      rw [List.length_append, List.length_cons]
  | h + 1, a, b, e => by
      change (Inner.entries (joinNodes (h + 1) a e b)).length =
        (Inner.entries a).length + ((Inner.entries b).length + 1)
      dsimp only [joinNodes]
      rw [List.length_append, List.length_cons]

private theorem listAt?_set_pair_fst {α : Type} (i : Nat) (l : List α)
    (a b : α) (h : i < l.length) :
    (listAt? (((l.set i a).set (i + 1) b)) (i)) = some a := by
  have hne : ¬ (i + 1 = i) := by
    intro heq
    have hlt : i < i + 1 := Nat.lt_succ_self i
    rw [heq] at hlt
    exact Nat.lt_irrefl i hlt
  rw [listAt?_set_ne (l.set i a) (i + 1) i b hne]
  exact listAt?_set_self h

private theorem listAt?_set_pair_snd {α : Type} (i : Nat) (l : List α)
    (a b : α) (h : i + 1 < l.length) :
    (listAt? (((l.set i a).set (i + 1) b)) (i + 1)) = some b := by
  apply listAt?_set_self
  rw [List.length_set]
  exact h

private theorem take_set_pair_succ {α : Type} : ∀ (i : Nat) (l : List α)
    (a b : α), i < l.length →
    ((l.set i a).set (i + 1) b).take (i + 1) = l.take i ++ [a]
  | 0, [], _, _, h => by simp at h
  | 0, x :: xs, a, b, _ => by
      simp only [List.set_cons_zero, List.set_cons_succ, List.take_succ_cons,
        List.take_zero, List.nil_append]
  | i + 1, [], _, _, h => by simp at h
  | i + 1, x :: xs, a, b, h => by
      have h' : i < xs.length := Nat.lt_of_succ_lt_succ h
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact take_set_pair_succ i xs a b h'

private theorem take_set_pair_fst {α : Type} : ∀ (i : Nat) (l : List α)
    (a b : α), i < l.length →
    ((l.set i a).set (i + 1) b).take i = l.take i
  | 0, _, _, _, _ => rfl
  | i + 1, [], _, _, h => by simp at h
  | i + 1, x :: xs, a, b, h => by
      have h' : i < xs.length := Nat.lt_of_succ_lt_succ h
      simp only [List.set_cons_succ, List.take_succ_cons]
      congr 1
      exact take_set_pair_fst i xs a b h'

private theorem drop_set_pair_snd {α : Type} : ∀ (i : Nat) (l : List α)
    (a b : α), i + 1 < l.length →
    ((l.set i a).set (i + 1) b).drop (i + 1) = b :: l.drop (i + 2)
  | 0, [], _, _, h => by simp at h
  | 0, x :: xs, a, b, h => by
      cases xs with
      | nil => simp at h
      | cons y ys =>
          simp only [List.set_cons_zero, List.set_cons_succ, List.drop_succ_cons,
            List.drop_zero]
  | i + 1, [], _, _, h => by simp at h
  | i + 1, x :: xs, a, b, h => by
      have h' : i + 1 < xs.length := by
        simp only [List.length_cons] at h
        exact Nat.lt_of_succ_lt_succ h
      simp only [List.set_cons_succ, List.drop_succ_cons]
      exact drop_set_pair_snd i xs a b h'

private theorem drop_set_before {α : Type} (i j : Nat) (l : List α) (a : α)
    (h : j < i) : (l.set j a).drop i = l.drop i := by
  rw [List.drop_set, ite_eq_left h]

private theorem prepare_spec {α : Type} (h : Nat) (n : Node α (h + 1))
    (low rank : Nat)
    (good : Good (h + 1) low n)
    (slack : low = 0 ∨ low < count (h + 1) n)
    (pos : 0 < count (h + 1) n)
    (hrank : rank < total (h + 1) n) :
    ∃ nMid i inside kidMid,
      prepare h n rank = some (nMid, i, inside) ∧
      Good (h + 1) low nMid ∧
      total (h + 1) nMid = total (h + 1) n ∧
      i ≤ (Inner.entries nMid).length ∧
      (listAt? ((Inner.kids nMid)) (i)) = some kidMid ∧
      Good h 7 kidMid ∧
      least ≤ count h kidMid ∧
      inside < total h kidMid ∧
      (∀ childOut : Node α h,
        toList h childOut =
          (toList h kidMid).take inside ++ (toList h kidMid).drop (inside + 1) →
        toList (h + 1) (Inner.mk (Inner.total nMid - 1) (Inner.entries nMid)
          ((Inner.kids nMid).set i childOut)) =
        (toList (h + 1) n).take rank ++ (toList (h + 1) n).drop (rank + 1)) := by
  have good0 : Good (h + 1) low n := good
  rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
  let entries := Inner.entries n
  let kids := Inner.kids n
  let ks := kids.map (toList h)
  have hlen_ks : ks.length = entries.length + 1 := by
    dsimp only [ks]
    rw [List.length_map]
    exact hlenkids
  have hto_def : toList (h + 1) n = weave ks entries := rfl
  have hrank_len : rank < (toList (h + 1) n).length := by
    rw [← htot]
    exact hrank
  have hrank_w : rank < (weave ks entries).length := by
    rw [← hto_def]
    exact hrank_len
  let p := childAt (ks.map List.length) rank
  have hbasic := childAt_basic_le ks entries rank hlen_ks (Nat.le_of_lt hrank_w)
  rcases hbasic with ⟨hp_lt, hkidEx, hoffEq⟩
  rcases hkidEx with ⟨kidList, hgetKidList, hinsideLe⟩
  have hall_kids : ∀ kid ∈ kids, Good h (least - 1) kid := by
    intro kid hk
    exact hall kid (by simpa only [kids] using hk)
  have hmap_total : ks.map List.length = kids.map (total h) := by
    dsimp only [ks]
    exact map_toList_length_eq_total hall_kids
  have hchild_total : childAt ((Inner.kids n).map (total h)) rank = p := by
    dsimp only [p]
    rw [← hmap_total]
  have hlen_ks_kids : ks.length = kids.length := by
    dsimp only [ks]
    rw [List.length_map]
  have hp_kids : p.1 < kids.length := by
    rw [← hlen_ks_kids]
    exact hp_lt
  rcases listAt?_some_of_lt hp_kids with ⟨nodeKid, hgetKids⟩
  have hgetKs : (listAt? (ks) (p.1)) = some (toList h nodeKid) := by
    dsimp only [ks]
    rw [listAt?_map, hgetKids]
    rfl
  have hkidList_eq : kidList = toList h nodeKid :=
    Option.some.inj (hgetKidList.symm.trans hgetKs)
  rw [hkidList_eq] at hinsideLe
  have hmemKid : nodeKid ∈ kids := listAt?_mem hgetKids
  have hgoodKid : Good h 7 nodeKid := hall_kids nodeKid hmemKid
  have hsum_take : ((ks.take p.1).map List.length).sum =
      ((kids.take p.1).map (fun kid => (toList h kid).length)).sum := by
    dsimp only [ks]
    rw [← List.map_take, List.map_map]
    rfl
  have hrank_offset : rank = p.1 +
      ((kids.take p.1).map (fun kid => (toList h kid).length)).sum + p.2 := by
    rw [hoffEq, hsum_take]
  have hi_entries : p.1 ≤ entries.length := by
    have hlt := hp_lt
    rw [hlen_ks] at hlt
    exact Nat.lt_succ_iff.mp hlt
  let i := p.1
  let inside := p.2
  have hchild_eq : childAt ((Inner.kids n).map (total h)) rank = (i, inside) := by
    dsimp only [i, inside]
    rw [hchild_total]
  have hget_i : (listAt? (kids) (i)) = some nodeKid := hgetKids
  have hget_ks_i : (listAt? (ks) (i)) = some (toList h nodeKid) := hgetKs
  have hinside_le_i : inside ≤ (toList h nodeKid).length := hinsideLe
  have hrank_offset_i : rank = i +
      ((kids.take i).map (fun kid => (toList h kid).length)).sum + inside := hrank_offset
  have hi_entries_i : i ≤ entries.length := hi_entries
  let rich : Nat → Bool := fun j =>
    Option.any (fun kid : Node α h => decide (least ≤ count h kid)) ((listAt? (kids) (j)))
  by_cases hbound : inside = total h nodeKid
  · -- separator position: inside = total kid
    by_cases hri : rich i
    · -- A1: borrow from self (last entry of the child moves up)
      have hi_lt_entries : i < entries.length := by
        by_cases hi_eq : i = entries.length
        · have hsplit := weave_split_last i ks entries (toList h nodeKid)
            hlen_ks hi_eq hget_ks_i
          have hP_len := weave_take_length i ks entries hlen_ks
            (by rw [hi_eq]; exact Nat.le_refl _)
          have hrank_ks : rank = i +
              ((ks.take i).map List.length).sum + inside := by
            simpa only [i, inside, p] using hoffEq
          have htot_len : (weave ks entries).length = i +
              ((ks.take i).map List.length).sum +
              (toList h nodeKid).length := by
            rw [hsplit, List.length_append, hP_len]
          have hEqLen : rank = (weave ks entries).length := by
            rw [hrank_ks, hbound, htot_len, good_total hgoodKid]
          rw [hEqLen] at hrank_w
          exact absurd hrank_w (Nat.lt_irrefl _)
        · exact Nat.lt_of_le_of_ne hi_entries_i hi_eq
      rcases listAt?_some_of_lt hi_lt_entries with ⟨entry, hgetEntry⟩
      have hri_dec_true : decide (least ≤ count h nodeKid) = true := by
        simpa only [rich, kids, hget_i, Option.any_some] using hri
      have hrichCount : least ≤ count h nodeKid := decide_eq_true_eq.mp hri_dec_true
      rcases lastEntry_some_last h nodeKid hgoodKid with
        ⟨preKid, up, hkidLast, hlastEq⟩
      have hinside_eq_len : inside = (toList h nodeKid).length := by
        rw [hbound, good_total hgoodKid]
      have hkid_len : (toList h nodeKid).length = preKid.length + 1 := by
        rw [hkidLast, List.length_append, List.length_singleton]
      have hinsideMid_eq : inside - 1 = preKid.length := by
        rw [hinside_eq_len, hkid_len, Nat.add_sub_cancel]
      have hinsideMid_lt : inside - 1 < total h nodeKid := by
        rw [good_total hgoodKid, hinsideMid_eq, hkid_len]
        exact Nat.lt_succ_self preKid.length
      let nMid := Inner.mk (Inner.total n) (entries.set i up) kids
      let P := weave (ks.take i) (entries.take i)
      let T := weave (ks.drop (i + 1)) (entries.drop (i + 1))
      have hsplitOld : toList (h + 1) n =
          P ++ toList h nodeKid ++ entry :: T := by
        rw [hto_def]
        dsimp only [P, T]
        exact weave_split_with_entry i ks entries (toList h nodeKid) entry
          hlen_ks hi_lt_entries hget_ks_i hgetEntry
      have hsplitNew : toList (h + 1) nMid =
          P ++ toList h nodeKid ++ up :: T := by
        dsimp only [nMid]
        change weave ks (entries.set i up) = P ++ toList h nodeKid ++ up :: T
        dsimp only [P, T]
        exact weave_set_entry i ks entries (toList h nodeKid) up hlen_ks
          hi_lt_entries hget_ks_i
      have hlenMid : (toList (h + 1) nMid).length =
          (toList (h + 1) n).length := by
        rw [hsplitNew, hsplitOld]
        simp only [List.length_append, List.length_cons]
      have hgoodMid : Good (h + 1) low nMid := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · change low ≤ (entries.set i up).length
          rw [List.length_set]
          exact hlow
        · change (entries.set i up).length ≤ most
          rw [List.length_set]
          exact hmost
        · change (Inner.kids n).length = (entries.set i up).length + 1
          rw [List.length_set]
          exact hlenkids
        · change Inner.total n = (toList (h + 1) nMid).length
          rw [hlenMid]
          exact htot
        · intro kid hk
          dsimp only [nMid] at hk
          exact hall kid hk
      have hP_len_kids : P.length = i +
          ((kids.take i).map (fun k => (toList h k).length)).sum := by
        dsimp only [P]
        rw [weave_take_length i ks entries hlen_ks
          (Nat.le_of_lt hi_lt_entries)]
        rw [hsum_take]
      have hprep : prepare h n rank = some (nMid, i, inside - 1) := by
        have hchild_eq' :
            childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
        have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
        have hlastEq' : lastEntry h nodeKid = some up := hlastEq
        dsimp only [prepare]
        simp [hchild_eq', hget_i', hbound, hri_dec_true, hlastEq',
          Bind.bind, Option.bind]
        rfl
      refine ⟨nMid, i, inside - 1, nodeKid, hprep, hgoodMid, rfl, ?_, ?_,
        hgoodKid, hrichCount, ?_, ?_⟩
      · change i ≤ (Inner.entries nMid).length
        dsimp only [nMid]
        rw [List.length_set]
        exact hi_entries_i
      · change (listAt? ((Inner.kids nMid)) (i)) = some nodeKid
        dsimp only [nMid]
        exact hget_i
      · exact hinsideMid_lt
      · intro childOut hlist
        let rankPre := i +
          (((Inner.kids nMid).take i).map
            (fun kid => (toList h kid).length)).sum + (inside - 1)
        have hkidsMid_same : (Inner.kids nMid).take i = kids.take i := by
          dsimp only [nMid]
        have hiMid : i ≤ (Inner.entries nMid).length := by
          change i ≤ (entries.set i up).length
          rw [List.length_set]
          exact hi_entries_i
        have hgetKidMid : (listAt? ((Inner.kids nMid)) (i)) = some nodeKid := by
          dsimp only [nMid]
          exact hget_i
        have hinsideMid_len : inside - 1 < (toList h nodeKid).length := by
          rw [← good_total hgoodKid]
          exact hinsideMid_lt
        have hupd := node_replace_delete_list h nMid i (inside - 1) rankPre
          nodeKid childOut hgoodMid.2.2.1 hiMid hgetKidMid hinsideMid_len
          hlist rfl
        have hrankPre_val : rankPre = P.length + preKid.length := by
          dsimp only [rankPre]
          rw [hkidsMid_same, ← hP_len_kids, hinsideMid_eq]
        have hnewDecomp : toList (h + 1) nMid =
            (P ++ preKid) ++ (up :: up :: T) := by
          rw [hsplitNew, hkidLast]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hrightNew : (toList (h + 1) nMid).take rankPre ++
            (toList (h + 1) nMid).drop (rankPre + 1) =
            P ++ preKid ++ up :: T := by
          have hr : rankPre = (P ++ preKid).length := by
            rw [hrankPre_val, List.length_append]
          rw [hnewDecomp, hr, take_prefix]
          have hdrop : ((P ++ preKid) ++ (up :: up :: T)).drop
              ((P ++ preKid).length + 1) = up :: T := by
            rw [← List.drop_drop (i := 1) (j := (P ++ preKid).length)
              (l := (P ++ preKid) ++ (up :: up :: T))]
            rw [drop_prefix]
            rfl
          rw [hdrop]
        have hrankOld : rank = (P ++ toList h nodeKid).length := by
          rw [hrank_offset_i, hbound, good_total hgoodKid,
            List.length_append, hP_len_kids]
        have holdDelete : (toList (h + 1) n).take rank ++
            (toList (h + 1) n).drop (rank + 1) =
            P ++ toList h nodeKid ++ T := by
          rw [hsplitOld, hrankOld, take_prefix]
          have hdropOld : ((P ++ toList h nodeKid) ++ entry :: T).drop
              ((P ++ toList h nodeKid).length + 1) = T := by
            rw [← List.drop_drop (i := 1) (j := (P ++ toList h nodeKid).length)
              (l := (P ++ toList h nodeKid) ++ entry :: T)]
            rw [drop_prefix]
            rfl
          rw [hdropOld]
        rw [hupd, hrightNew, holdDelete, hkidLast]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    · by_cases hrnext : rich (i + 1)
      · -- A2: borrow from right sibling (first entry of right child moves up)
        have hi_lt_entries : i < entries.length := by
          by_cases hi_eq : i = entries.length
          · have hsplit := weave_split_last i ks entries (toList h nodeKid)
              hlen_ks hi_eq hget_ks_i
            have hP_len := weave_take_length i ks entries hlen_ks
              (by rw [hi_eq]; exact Nat.le_refl _)
            have hrank_ks : rank = i +
                ((ks.take i).map List.length).sum + inside := by
              simpa only [i, inside, p] using hoffEq
            have htot_len : (weave ks entries).length = i +
                ((ks.take i).map List.length).sum +
                (toList h nodeKid).length := by
              rw [hsplit, List.length_append, hP_len]
            have hEqLen : rank = (weave ks entries).length := by
              rw [hrank_ks, hbound, htot_len, good_total hgoodKid]
            rw [hEqLen] at hrank_w
            exact absurd hrank_w (Nat.lt_irrefl _)
          · exact Nat.lt_of_le_of_ne hi_entries_i hi_eq
        rcases listAt?_some_of_lt hi_lt_entries with ⟨entry, hgetEntry⟩
        have hri_false : rich i = false := by
          cases hb : rich i with
          | false => rfl
          | true => exact absurd hb hri
        have hnotRichKid : ¬ least ≤ count h nodeKid := by
          intro hle
          apply hri
          have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          dsimp only [rich, kids]
          rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
        have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
          decide_eq_false_iff_not.mpr hnotRichKid
        have hcountKid : count h nodeKid = least - 1 := by
          have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
          have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
          have hlt8 : count h nodeKid < 8 := hlt
          have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
          exact Nat.le_antisymm hle7 hge
        have hnext_ex : ∃ kidNext : Node α h,
            (listAt? (kids) (i + 1)) = some kidNext ∧ least ≤ count h kidNext := by
          have hr := hrnext
          dsimp only [rich] at hr
          cases hk : (listAt? (kids) (i + 1)) with
          | none =>
              rw [hk, Option.any_none] at hr
              exact absurd hr (by decide)
          | some k =>
              rw [hk, Option.any_some] at hr
              exact ⟨k, rfl, decide_eq_true_eq.mp hr⟩
        rcases hnext_ex with ⟨kidNext, hgetNext, hrichNextCount⟩
        have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
        have hi_lt_kids : i < kids.length := by
          rw [hlen_kids_ent]
          exact Nat.lt_succ_of_lt hi_lt_entries
        have hmemNext : kidNext ∈ kids := listAt?_mem hgetNext
        have hgoodNext : Good h 7 kidNext := hall_kids kidNext hmemNext
        rcases firstEntry_some_head h kidNext hgoodNext with
          ⟨up, restNext, hkidNextList, hfirstEq⟩
        have hzero_len : 0 < (toList h kidNext).length := by
          rw [hkidNextList]
          exact Nat.succ_pos _
        let nMid := Inner.mk (Inner.total n) (entries.set i up) kids
        let P := weave (ks.take i) (entries.take i)
        let T := weave (ks.drop (i + 1)) (entries.drop (i + 1))
        have hsplitOld : toList (h + 1) n =
            P ++ toList h nodeKid ++ entry :: T := by
          rw [hto_def]
          dsimp only [P, T]
          exact weave_split_with_entry i ks entries (toList h nodeKid) entry
            hlen_ks hi_lt_entries hget_ks_i hgetEntry
        have hsplitNew : toList (h + 1) nMid =
            P ++ toList h nodeKid ++ up :: T := by
          dsimp only [nMid]
          change weave ks (entries.set i up) = P ++ toList h nodeKid ++ up :: T
          dsimp only [P, T]
          exact weave_set_entry i ks entries (toList h nodeKid) up hlen_ks
            hi_lt_entries hget_ks_i
        have hlenMid : (toList (h + 1) nMid).length =
            (toList (h + 1) n).length := by
          rw [hsplitNew, hsplitOld]
          simp only [List.length_append, List.length_cons]
        have hgoodMid : Good (h + 1) low nMid := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · change low ≤ (entries.set i up).length
            rw [List.length_set]
            exact hlow
          · change (entries.set i up).length ≤ most
            rw [List.length_set]
            exact hmost
          · change (Inner.kids n).length = (entries.set i up).length + 1
            rw [List.length_set]
            exact hlenkids
          · change Inner.total n = (toList (h + 1) nMid).length
            rw [hlenMid]
            exact htot
          · intro kid hk
            dsimp only [nMid] at hk
            exact hall kid hk
        have hP_len_kids : P.length = i +
            ((kids.take i).map (fun k => (toList h k).length)).sum := by
          dsimp only [P]
          rw [weave_take_length i ks entries hlen_ks
            (Nat.le_of_lt hi_lt_entries)]
          rw [hsum_take]
        have hiMid : i + 1 ≤ (Inner.entries nMid).length := by
          change i + 1 ≤ (entries.set i up).length
          rw [List.length_set]
          exact Nat.succ_le_of_lt hi_lt_entries
        have hgetKidMid : (listAt? ((Inner.kids nMid)) (i + 1)) = some kidNext := by
          change (listAt? ((Inner.kids n)) (i + 1)) = some kidNext
          exact hgetNext
        have hri_dec_true : decide (least ≤ count h kidNext) = true :=
          decide_eq_true_eq.mpr hrichNextCount
        have hprep : prepare h n rank = some (nMid, i + 1, 0) := by
          have hchild_eq' :
              childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
          have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          have hgetNext' : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
          have hfirstEq' : firstEntry h kidNext = some up := hfirstEq
          dsimp only [prepare]
          simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
            hnotRichKid, hgetNext', hri_dec_true, hfirstEq', Bind.bind,
            Option.bind]
          rfl
        refine ⟨nMid, i + 1, 0, kidNext, hprep, hgoodMid, rfl, hiMid, hgetKidMid,
          hgoodNext, hrichNextCount, ?_, ?_⟩
        · rw [good_total hgoodNext, hkidNextList, List.length_cons]
          exact Nat.succ_pos restNext.length
        · intro childOut hlist
          let prepRank := (i + 1) +
            (((Inner.kids nMid).take (i + 1)).map
              (fun kid => (toList h kid).length)).sum + 0
          have hupd := node_replace_delete_list h nMid (i + 1) 0 prepRank
            kidNext childOut hgoodMid.2.2.1 hiMid hgetKidMid hzero_len hlist rfl
          have htake_i1 : kids.take (i + 1) = kids.take i ++ [nodeKid] := by
            have h := take_append_listAt? hget_i
            exact h.symm
          have hkidsMid_take : (Inner.kids nMid).take (i + 1) =
              kids.take (i + 1) := by
            dsimp only [nMid]
          have hsum_i1 : (((Inner.kids nMid).take (i + 1)).map
                (fun kid => (toList h kid).length)).sum =
              ((kids.take i).map (fun k => (toList h k).length)).sum +
                (toList h nodeKid).length := by
            rw [hkidsMid_take, htake_i1, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton]
          have hprepRank_val : prepRank =
              P.length + (toList h nodeKid).length + 1 := by
            dsimp only [prepRank]
            rw [hsum_i1]
            calc i + 1 + (((kids.take i).map
                  (fun k => (toList h k).length)).sum +
                    (toList h nodeKid).length) + 0
                = (i + ((kids.take i).map
                    (fun k => (toList h k).length)).sum) +
                    (toList h nodeKid).length + 1 := by
                      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
                        Nat.zero_add, Nat.add_zero]
              _ = P.length + (toList h nodeKid).length + 1 := by
                    rw [hP_len_kids]
          have hget_ks_next : (listAt? (ks) (i + 1)) = some (toList h kidNext) := by
            dsimp only [ks]
            rw [listAt?_map, hgetNext]
            rfl
          have hdrop_ks_next : ks.drop (i + 1) =
              toList h kidNext :: ks.drop (i + 2) := by
            have h := drop_eq_cons_of_listAt? hget_ks_next
            have hd : i + 1 + 1 = i + 2 := by rw [Nat.add_assoc]
            rw [hd] at h
            exact h
          let S := afterWeave (ks.drop (i + 2)) (entries.drop (i + 1))
          have hT_split : T = (up :: restNext) ++ S := by
            dsimp only [T, S]
            rw [hdrop_ks_next, weave_cons_eq, hkidNextList]
          have hprepDecomp : toList (h + 1) nMid =
              (P ++ toList h nodeKid ++ [up]) ++ (up :: (restNext ++ S)) := by
            rw [hsplitNew, hT_split]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hlenA : (P ++ toList h nodeKid ++ [up]).length = prepRank := by
            rw [List.length_append, List.length_append, List.length_singleton,
              hprepRank_val]
          have hrightNew : (toList (h + 1) nMid).take prepRank ++
              (toList (h + 1) nMid).drop (prepRank + 1) =
              P ++ toList h nodeKid ++ T := by
            rw [hprepDecomp, ← hlenA, take_prefix]
            have hdrop : ((P ++ toList h nodeKid ++ [up]) ++
                (up :: (restNext ++ S))).drop
                ((P ++ toList h nodeKid ++ [up]).length + 1) =
                restNext ++ S := by
              rw [← List.drop_drop (i := 1)
                (j := (P ++ toList h nodeKid ++ [up]).length)
                (l := (P ++ toList h nodeKid ++ [up]) ++
                  (up :: (restNext ++ S)))]
              rw [drop_prefix]
              rfl
            rw [hdrop, hT_split]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have hrankOld : rank = (P ++ toList h nodeKid).length := by
            rw [hrank_offset_i, hbound, good_total hgoodKid,
              List.length_append, hP_len_kids]
          have holdDelete : (toList (h + 1) n).take rank ++
              (toList (h + 1) n).drop (rank + 1) =
              P ++ toList h nodeKid ++ T := by
            rw [hsplitOld, hrankOld, take_prefix]
            have hdropOld : ((P ++ toList h nodeKid) ++ entry :: T).drop
                ((P ++ toList h nodeKid).length + 1) = T := by
              rw [← List.drop_drop (i := 1)
                (j := (P ++ toList h nodeKid).length)
                (l := (P ++ toList h nodeKid) ++ entry :: T)]
              rw [drop_prefix]
              rfl
            rw [hdropOld]
          rw [hupd, hrightNew, holdDelete]
      · -- A3: merge with right sibling at the separator
        have hi_lt_entries : i < entries.length := by
          by_cases hi_eq : i = entries.length
          · have hsplit := weave_split_last i ks entries (toList h nodeKid)
              hlen_ks hi_eq hget_ks_i
            have hP_len := weave_take_length i ks entries hlen_ks
              (by rw [hi_eq]; exact Nat.le_refl _)
            have hrank_ks : rank = i +
                ((ks.take i).map List.length).sum + inside := by
              simpa only [i, inside, p] using hoffEq
            have htot_len : (weave ks entries).length = i +
                ((ks.take i).map List.length).sum +
                (toList h nodeKid).length := by
              rw [hsplit, List.length_append, hP_len]
            have hEqLen : rank = (weave ks entries).length := by
              rw [hrank_ks, hbound, htot_len, good_total hgoodKid]
            rw [hEqLen] at hrank_w
            exact absurd hrank_w (Nat.lt_irrefl _)
          · exact Nat.lt_of_le_of_ne hi_entries_i hi_eq
        rcases listAt?_some_of_lt hi_lt_entries with ⟨entry, hgetEntry⟩
        have hri_false : rich i = false := by
          cases hb : rich i with
          | false => rfl
          | true => exact absurd hb hri
        have hnotRichKid : ¬ least ≤ count h nodeKid := by
          intro hle
          apply hri
          have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          dsimp only [rich, kids]
          rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
        have hcountKid : count h nodeKid = least - 1 := by
          have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
          have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
          have hlt8 : count h nodeKid < 8 := hlt
          have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
          exact Nat.le_antisymm hle7 hge
        have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
        have hi_lt_kids : i < kids.length := by
          rw [hlen_kids_ent]
          exact Nat.lt_succ_of_lt hi_lt_entries
        have hlt_next_kids : i + 1 < kids.length := by
          rw [hlen_kids_ent]
          exact Nat.succ_lt_succ hi_lt_entries
        rcases listAt?_some_of_lt hlt_next_kids with ⟨kidNext, hgetNext⟩
        have hmemNext : kidNext ∈ kids := listAt?_mem hgetNext
        have hgoodNext : Good h 7 kidNext := hall_kids kidNext hmemNext
        have hrnext_false : rich (i + 1) = false := by
          cases hb : rich (i + 1) with
          | false => rfl
          | true => exact absurd hb hrnext
        have hnotRichNext : ¬ least ≤ count h kidNext := by
          intro hle
          apply hrnext
          have hgi : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
          dsimp only [rich, kids]
          rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
        have hcountNext : count h kidNext = least - 1 := by
          have hge : 7 ≤ count h kidNext := good_count_ge hgoodNext
          have hlt : count h kidNext < least := Nat.lt_of_not_le hnotRichNext
          have hlt8 : count h kidNext < 8 := hlt
          have hle7 : count h kidNext ≤ 7 := Nat.lt_succ_iff.mp hlt8
          exact Nat.le_antisymm hle7 hge
        let e := entry
        have hgetEntry' : (listAt? ((Inner.entries n)) (i)) = some e := hgetEntry
        rcases mergeKids_spec h n low i nodeKid kidNext e good0 slack hi_lt_entries
          hget_i hgetNext hgetEntry' hgoodKid hgoodNext hcountKid hcountNext with
          ⟨nMid, hmergeEq, hgoodMid, htotalMid, htoMid, hnMidRep⟩
        let joined := joinNodes h nodeKid e kidNext
        have hjoinSpec := joinNodes_spec h nodeKid kidNext e hgoodKid hgoodNext
          hcountKid hcountNext
        rcases hjoinSpec with ⟨hgoodJoined, htoJoined, htotJoined⟩
        have hcountJoined : count h joined = 15 := by
          dsimp only [joined]
          rw [count_joinNodes h nodeKid kidNext e, hcountKid, hcountNext]
          decide
        have hinsideJoined : inside < (toList h joined).length := by
          rw [htoJoined, List.length_append, List.length_cons, hbound,
            good_total hgoodKid]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        have hgetJoined : (listAt? ((Inner.kids nMid)) (i)) = some joined := by
          rw [hnMidRep]
          have htake_len : (kids.take i).length = i := by
            rw [List.length_take]
            exact Nat.min_eq_left (Nat.le_of_lt hi_lt_kids)
          rw [listAt?_append]
          have hnot : ¬ i < ((Inner.kids n).take i).length := by
            rw [show (Inner.kids n).take i = kids.take i from rfl, htake_len]
            exact Nat.lt_irrefl i
          rw [ite_eq_right hnot]
          rw [show (Inner.kids n).take i = kids.take i from rfl, htake_len,
            Nat.sub_self, listAt?_cons_zero]
        have hlenEntriesMid : (Inner.entries nMid).length = entries.length - 1 := by
          rw [hnMidRep]
          exact length_take_delete entries i hi_lt_entries
        have hiMid : i ≤ (Inner.entries nMid).length := by
          rw [hlenEntriesMid]
          exact Nat.le_sub_one_of_lt hi_lt_entries
        have hkidsMid_take : (Inner.kids nMid).take i = kids.take i := by
          rw [hnMidRep]
          have htake_len : (kids.take i).length = i := by
            rw [List.length_take]
            exact Nat.min_eq_left (Nat.le_of_lt hi_lt_kids)
          rw [take_append_eq, htake_len, Nat.sub_self, List.take_zero,
            List.append_nil]
          exact List.take_of_length_le (Nat.le_of_eq htake_len)
        have hrankMid : rank = i +
            (((Inner.kids nMid).take i).map
              (fun kid => (toList h kid).length)).sum + inside := by
          rw [hkidsMid_take]
          exact hrank_offset_i
        have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
          decide_eq_false_iff_not.mpr hnotRichKid
        have hrnext_dec_false : decide (least ≤ count h kidNext) = false :=
          decide_eq_false_iff_not.mpr hnotRichNext
        have hprep : prepare h n rank = some (nMid, i, inside) := by
          have hchild_eq' :
              childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
          have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          have hgetNext' : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
          have hmergeEq' : mergeKids h n i = some nMid := hmergeEq
          dsimp only [prepare]
          simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
            hnotRichKid, hgetNext', hrnext_false, hrnext_dec_false,
            hnotRichNext, hmergeEq', Bind.bind, Option.bind]
        refine ⟨nMid, i, inside, joined, hprep, hgoodMid, htotalMid, hiMid,
          hgetJoined, hgoodJoined, ?_, ?_, ?_⟩
        · rw [hcountJoined]
          decide
        · rw [good_total hgoodJoined]
          exact hinsideJoined
        · intro childOut hlist
          have hupd := node_replace_delete_list h nMid i inside rank joined
            childOut hgoodMid.2.2.1 hiMid hgetJoined hinsideJoined hlist hrankMid
          rw [htoMid] at hupd
          exact hupd
  · -- inside a child, inside < total kid
    have hinside_lt : inside < (toList h nodeKid).length := by
      have hne : inside ≠ (toList h nodeKid).length := by
        intro heq
        apply hbound
        rw [heq, good_total hgoodKid]
      exact Nat.lt_of_le_of_ne hinside_le_i hne
    by_cases hri : rich i
    · -- B1: child already rich, nothing changes
      have hri_dec : decide (least ≤ count h nodeKid) = true := by
        simpa only [rich, kids, hget_i, Option.any_some] using hri
      have hri' : ((listAt? ((Inner.kids n)) (i))).any (fun kid => least ≤ count h kid) = true := by
        have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
        rw [hgi]
        simpa only [Option.any_some] using hri_dec
      refine ⟨n, i, inside, nodeKid, ?_, good0, rfl, hi_entries_i, ?_, hgoodKid,
        decide_eq_true_eq.mp hri_dec, ?_, ?_⟩
      · have hchild_eq' : childAt ((Inner.kids n).map (total h)) rank = (i, inside) :=
          hchild_eq
        have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
        dsimp only [prepare]
        simp [hchild_eq', hget_i', hbound, hri', hri_dec, Bind.bind, Option.bind]
      · have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
        exact hget_i'
      · rw [good_total hgoodKid]
        exact hinside_lt
      · intro childOut hlist
        exact node_replace_delete_list h n i inside rank nodeKid childOut hlenkids
          hi_entries_i hget_i hinside_lt hlist hrank_offset_i
    · by_cases hleft : 0 < i ∧ rich (i - 1)
      · -- B2: borrow from left sibling
        have hi_pos : 0 < i := hleft.1
        let j := i - 1
        have hsub_add1 : j + 1 = i := by
          dsimp only [j]
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
        have hj_lt_i : j < i := by
          dsimp only [j]
          exact Nat.sub_one_lt (Nat.ne_of_gt hi_pos)
        have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
        have hi_lt_kids : i < kids.length := by
          rw [hlen_kids_ent]
          exact Nat.lt_of_le_of_lt hi_entries_i (Nat.lt_succ_self entries.length)
        have hj_lt_entries : j < entries.length :=
          Nat.lt_of_lt_of_le hj_lt_i hi_entries_i
        have hj_lt_kids : j < kids.length :=
          Nat.lt_of_lt_of_le hj_lt_i (Nat.le_of_lt hi_lt_kids)
        have hri_false : rich i = false := by
          cases hb : rich i with
          | false => rfl
          | true => exact absurd hb hri
        have hnotRichKid : ¬ least ≤ count h nodeKid := by
          intro hle
          apply hri
          have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          dsimp only [rich, kids]
          rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
        have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
          decide_eq_false_iff_not.mpr hnotRichKid
        have hcountKid : count h nodeKid = least - 1 := by
          have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
          have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
          have hlt8 : count h nodeKid < 8 := hlt
          have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
          exact Nat.le_antisymm hle7 hge
        rcases listAt?_some_of_lt hj_lt_kids with ⟨kidLeft, hgetLeft⟩
        have hmemLeft : kidLeft ∈ kids := listAt?_mem hgetLeft
        have hgoodLeft : Good h 7 kidLeft := hall_kids kidLeft hmemLeft
        have hrichLeftCount : least ≤ count h kidLeft := by
          have hr := hleft.2
          dsimp only [rich, kids] at hr
          have hgetL : (listAt? ((Inner.kids n)) (i - 1)) = some kidLeft := hgetLeft
          rw [hgetL, Option.any_some] at hr
          exact decide_eq_true_eq.mp hr
        rcases listAt?_some_of_lt hj_lt_entries with ⟨sepLeft, hgetSepLeft⟩
        have hgetSepLeft' : (listAt? ((Inner.entries n)) (i - 1)) = some sepLeft := hgetSepLeft
        rcases fromLeft_spec h kidLeft nodeKid sepLeft hgoodLeft hgoodKid
            hrichLeftCount hcountKid with
          ⟨leftNew, up, kidNew, moved, hfromL, hgoodLeftNew, hgoodKidNew,
            hcountLeftNew, hcountKidNew, htotalLeftNew, htotalKidNew,
            hkidWitness⟩
        rcases hkidWitness with ⟨kidList, hleftSplit, hkidSplit, hmovedLen⟩
        let nMid := setPair h n j leftNew up kidNew
        let insideNew := inside + moved
        let P := weave (ks.take j) (entries.take j)
        let Q := weave (ks.drop i) (entries.drop i)
        let S := afterWeave (ks.drop (i + 1)) (entries.drop i)
        have htotalLeftAdd : total h kidLeft = total h leftNew + moved := by
          have h := congrArg List.length hleftSplit
          rw [← good_total hgoodLeft, List.length_append,
            ← good_total hgoodLeftNew, List.length_cons, hmovedLen] at h
          exact h
        have hget_ks_left : (listAt? (ks) (j)) = some (toList h kidLeft) := by
          dsimp only [ks]
          rw [listAt?_map, hgetLeft]
          rfl
        have hsplitOld : toList (h + 1) n =
            P ++ toList h kidLeft ++ sepLeft :: Q := by
          rw [hto_def]
          dsimp only [P, Q]
          have h := weave_split_with_entry j ks entries (toList h kidLeft)
            sepLeft hlen_ks hj_lt_entries hget_ks_left hgetSepLeft
          rw [hsub_add1] at h
          exact h
        have hi_lt_ks : i < ks.length := by
          rw [hlen_ks_kids]
          exact hi_lt_kids
        have hdrop_ks_i : ks.drop i = toList h nodeKid :: ks.drop (i + 1) :=
          drop_eq_cons_of_listAt? hget_ks_i
        have hQ_split : Q = toList h nodeKid ++ S := by
          dsimp only [Q, S]
          rw [hdrop_ks_i, weave_cons_eq]
        let kidsMid : List (Node α h) := (kids.set j leftNew).set (j + 1) kidNew
        let entriesMid : List α := entries.set j up
        let ksMid : List (List α) := kidsMid.map (toList h)
        have htoMidDef : toList (h + 1) nMid = weave ksMid entriesMid := by
          dsimp only [toList, nMid, setPair, kidsMid, entriesMid, ksMid]
        have hksMid_eq : ksMid =
            (ks.set j (toList h leftNew)).set (j + 1) (toList h kidNew) := by
          dsimp only [ksMid, ks, kidsMid]
          rw [List.map_set, List.map_set]
        have hlen_ksMid : ksMid.length = entriesMid.length + 1 := by
          dsimp only [ksMid, ks, entriesMid, kidsMid]
          simp only [List.length_map, List.length_set]
          exact hlenkids
        have hj1_lt_ks : j + 1 < ks.length := by
          rw [hsub_add1]
          exact hi_lt_ks
        have hj_lt_ks : j < ks.length := by
          rw [hlen_ks_kids]
          exact hj_lt_kids
        have hgetKsMid_j : (listAt? (ksMid) (j)) = some (toList h leftNew) := by
          rw [hksMid_eq]
          exact listAt?_set_pair_fst j ks (toList h leftNew) (toList h kidNew)
            hj_lt_ks
        have hgetEntriesMid_j : (listAt? (entriesMid) (j)) = some up := by
          dsimp only [entriesMid]
          exact listAt?_set_self hj_lt_entries
        have hksMid_take_j : ksMid.take j = ks.take j := by
          rw [hksMid_eq]
          exact take_set_pair_fst j ks (toList h leftNew) (toList h kidNew)
            hj_lt_ks
        have hentriesMid_take_j : entriesMid.take j = entries.take j := by
          dsimp only [entriesMid]
          exact set_take j entries up
        have hksMid_drop_i : ksMid.drop i = toList h kidNew :: ks.drop (i + 1) := by
          rw [hksMid_eq, ← hsub_add1]
          exact drop_set_pair_snd j ks (toList h leftNew) (toList h kidNew)
            hj1_lt_ks
        have hentriesMid_drop_i : entriesMid.drop i = entries.drop i := by
          dsimp only [entriesMid]
          exact drop_set_before i j entries up hj_lt_i
        have htailNew : weave (ksMid.drop i) (entriesMid.drop i) =
            kidList ++ sepLeft :: Q := by
          rw [hksMid_drop_i, hentriesMid_drop_i]
          rw [weave_cons_eq, hkidSplit, hQ_split]
          simp only [S, List.append_assoc, List.cons_append, List.nil_append]
        have htoMid : toList (h + 1) nMid = toList (h + 1) n := by
          have hsplitNewRaw := weave_split_with_entry j ksMid entriesMid
            (toList h leftNew) up hlen_ksMid
            (by dsimp only [entriesMid]; rw [List.length_set]; exact hj_lt_entries)
            hgetKsMid_j hgetEntriesMid_j
          rw [hsub_add1] at hsplitNewRaw
          have hsplitNew : toList (h + 1) nMid =
              P ++ toList h leftNew ++ up :: (kidList ++ sepLeft :: Q) := by
            rw [htoMidDef]
            rw [hksMid_take_j, hentriesMid_take_j, htailNew] at hsplitNewRaw
            simpa only [P] using hsplitNewRaw
          rw [hsplitNew, hsplitOld, hleftSplit]
          simp only [List.append_assoc, List.cons_append]
        have hgoodMid : Good (h + 1) low nMid := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · change low ≤ entriesMid.length
            dsimp only [entriesMid]
            rw [List.length_set]
            exact hlow
          · change entriesMid.length ≤ most
            dsimp only [entriesMid]
            rw [List.length_set]
            exact hmost
          · change kidsMid.length = entriesMid.length + 1
            dsimp only [kidsMid, entriesMid]
            rw [List.length_set, List.length_set, List.length_set]
            exact hlenkids
          · change Inner.total n = (toList (h + 1) nMid).length
            rw [htoMid]
            exact htot
          · intro kid hk
            dsimp only [nMid, setPair, kidsMid] at hk
            rcases mem_set_imp hk with rfl | hkPrev
            · exact hgoodKidNew
            · rcases mem_set_imp hkPrev with rfl | hkOld
              · exact hgoodLeftNew
              · exact hall kid hkOld
        have hiMid : i ≤ (Inner.entries nMid).length := by
          change i ≤ entriesMid.length
          dsimp only [entriesMid]
          rw [List.length_set]
          exact hi_entries_i
        have hgetKidMid : (listAt? ((Inner.kids nMid)) (i)) = some kidNew := by
          have hset := listAt?_set_pair_snd j kids leftNew kidNew
            (by rw [hsub_add1]; exact hi_lt_kids)
          dsimp only [nMid, setPair, kidsMid]
          rw [← hsub_add1]
          exact hset
        have hleastKidNew : least ≤ count h kidNew := by
          rw [hcountKidNew, hcountKid]
          decide
        have hinsideNew_total : insideNew < total h kidNew := by
          dsimp only [insideNew]
          rw [htotalKidNew, good_total hgoodKid]
          exact Nat.add_lt_add_right hinside_lt moved
        have hinsideNew_list : insideNew < (toList h kidNew).length := by
          rw [← good_total hgoodKidNew]
          exact hinsideNew_total
        have htake_i_kids : kids.take i = kids.take j ++ [kidLeft] := by
          have h := take_append_listAt? hgetLeft
          rw [hsub_add1] at h
          exact h.symm
        have hsum_i_old : ((kids.take i).map
              (fun k => (toList h k).length)).sum =
            ((kids.take j).map (fun k => (toList h k).length)).sum +
              (toList h kidLeft).length := by
          rw [htake_i_kids, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
        have hkidsMid_take_i : (Inner.kids nMid).take i =
            kids.take j ++ [leftNew] := by
          dsimp only [nMid, setPair, kidsMid]
          rw [← hsub_add1]
          exact take_set_pair_succ j kids leftNew kidNew hj_lt_kids
        have hsumMid_i : (((Inner.kids nMid).take i).map
              (fun k => (toList h k).length)).sum =
            ((kids.take j).map (fun k => (toList h k).length)).sum +
              (toList h leftNew).length := by
          rw [hkidsMid_take_i, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
        have hlenLeftAdd : (toList h kidLeft).length =
            (toList h leftNew).length + moved := by
          rw [← good_total hgoodLeft, htotalLeftAdd, good_total hgoodLeftNew]
        have hrankMid : rank = i +
            (((Inner.kids nMid).take i).map
              (fun kid => (toList h kid).length)).sum + insideNew := by
          rw [hrank_offset_i, hsum_i_old, hsumMid_i]
          dsimp only [insideNew]
          rw [hlenLeftAdd]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        have hleft_cond : 0 < i ∧
            Option.any (fun kid : Node α h => decide (least ≤ count h kid))
              ((listAt? ((Inner.kids n)) (i - 1))) = true := by
          simpa only [rich, kids] using hleft
        have hgetLeft' : (listAt? ((Inner.kids n)) (i - 1)) = some kidLeft := hgetLeft
        have hfromL' : fromLeft h kidLeft sepLeft nodeKid =
            some (leftNew, up, kidNew, moved) := hfromL
        have hprep : prepare h n rank = some (nMid, i, insideNew) := by
          have hchild_eq' :
              childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
          have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
          dsimp only [prepare]
          simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
            hnotRichKid, hleft_cond, hrichLeftCount, hgetLeft', hgetSepLeft',
            hfromL', Bind.bind, Option.bind]
          exact ⟨rfl, rfl⟩
        refine ⟨nMid, i, insideNew, kidNew, hprep, hgoodMid, rfl, hiMid,
          hgetKidMid, hgoodKidNew, hleastKidNew, hinsideNew_total, ?_⟩
        intro childOut hlist
        let rankPre := i +
          (((Inner.kids nMid).take i).map
            (fun kid => (toList h kid).length)).sum + insideNew
        have hupd := node_replace_delete_list h nMid i insideNew rankPre
          kidNew childOut hgoodMid.2.2.1 hiMid hgetKidMid hinsideNew_list
          hlist rfl
        rw [hupd, htoMid]
        have hprepRankEq : rankPre = rank := hrankMid.symm
        rw [hprepRankEq]
      · by_cases hright : i < entries.length ∧ rich (i + 1)
        · -- B3: borrow from right sibling
          have hi_lt_entries : i < entries.length := hright.1
          have hri_false : rich i = false := by
            cases hb : rich i with
            | false => rfl
            | true => exact absurd hb hri
          have hnotRichKid : ¬ least ≤ count h nodeKid := by
            intro hle
            apply hri
            have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
            dsimp only [rich, kids]
            rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
          have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
            decide_eq_false_iff_not.mpr hnotRichKid
          have hcountKid : count h nodeKid = least - 1 := by
            have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
            have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
            have hlt8 : count h nodeKid < 8 := hlt
            have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
            exact Nat.le_antisymm hle7 hge
          have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
          have hi_lt_kids : i < kids.length := by
            rw [hlen_kids_ent]
            exact Nat.lt_succ_of_lt hi_lt_entries
          have hnext_ex : ∃ kidNext : Node α h,
              (listAt? (kids) (i + 1)) = some kidNext ∧ least ≤ count h kidNext := by
            have hr := hright.2
            dsimp only [rich] at hr
            cases hk : (listAt? (kids) (i + 1)) with
            | none =>
                rw [hk, Option.any_none] at hr
                exact absurd hr (by decide)
            | some k =>
                rw [hk, Option.any_some] at hr
                exact ⟨k, rfl, decide_eq_true_eq.mp hr⟩
          rcases hnext_ex with ⟨kidNext, hgetNext, hrichNextCount⟩
          have hmemNext : kidNext ∈ kids := listAt?_mem hgetNext
          have hgoodNext : Good h 7 kidNext := hall_kids kidNext hmemNext
          rcases listAt?_some_of_lt hi_lt_entries with ⟨sepRight, hgetEntry⟩
          have hgetEntry' : (listAt? ((Inner.entries n)) (i)) = some sepRight := hgetEntry
          rcases fromRight_spec h nodeKid kidNext sepRight hgoodKid hgoodNext
              hcountKid hrichNextCount with
            ⟨aNew, up, bNew, moved, hfromR, hgoodANew, hgoodBNew,
              hcountANew, hcountBNew, htotalANew, htotalBNew, hkidWitness⟩
          rcases hkidWitness with ⟨kidList, haSplit, hkidNextSplit, hmovedLen⟩
          let nMid := setPair h n i aNew up bNew
          let P := weave (ks.take i) (entries.take i)
          let T := weave (ks.drop (i + 1)) (entries.drop (i + 1))
          let S := afterWeave (ks.drop (i + 2)) (entries.drop (i + 1))
          have hsplitOld : toList (h + 1) n =
              P ++ toList h nodeKid ++ sepRight :: T := by
            rw [hto_def]
            dsimp only [P, T]
            have hg : (listAt? (entries) (i)) = some sepRight := hgetEntry
            exact weave_split_with_entry i ks entries (toList h nodeKid)
              sepRight hlen_ks hi_lt_entries hget_ks_i hg
          have hget_ks_next : (listAt? (ks) (i + 1)) = some (toList h kidNext) := by
            dsimp only [ks]
            rw [listAt?_map, hgetNext]
            rfl
          have hlt_next_ks : i + 1 < ks.length := listAt?_some_lt hget_ks_next
          let kidsMid : List (Node α h) := (kids.set i aNew).set (i + 1) bNew
          let entriesMid : List α := entries.set i up
          let ksMid : List (List α) := kidsMid.map (toList h)
          have htoMidDef : toList (h + 1) nMid = weave ksMid entriesMid := by
            dsimp only [toList, nMid, setPair, kidsMid, entriesMid, ksMid]
          have hksMid_eq : ksMid =
              (ks.set i (toList h aNew)).set (i + 1) (toList h bNew) := by
            dsimp only [ksMid, ks, kidsMid]
            rw [List.map_set, List.map_set]
          have hlen_ksMid : ksMid.length = entriesMid.length + 1 := by
            dsimp only [ksMid, ks, entriesMid, kidsMid]
            simp only [List.length_map, List.length_set]
            exact hlenkids
          have hi_lt_ks : i < ks.length := by
            rw [hlen_ks_kids]
            exact hi_lt_kids
          have hgetKsMid_i : (listAt? (ksMid) (i)) = some (toList h aNew) := by
            rw [hksMid_eq]
            exact listAt?_set_pair_fst i ks (toList h aNew) (toList h bNew)
              hi_lt_ks
          have hgetEntriesMid_i : (listAt? (entriesMid) (i)) = some up := by
            dsimp only [entriesMid]
            exact listAt?_set_self hi_lt_entries
          have hksMid_take_i : ksMid.take i = ks.take i := by
            rw [hksMid_eq]
            exact take_set_pair_fst i ks (toList h aNew) (toList h bNew)
              hi_lt_ks
          have hentriesMid_take_i : entriesMid.take i = entries.take i := by
            dsimp only [entriesMid]
            exact set_take i entries up
          have hksMid_drop_i1 : ksMid.drop (i + 1) =
              toList h bNew :: ks.drop (i + 2) := by
            rw [hksMid_eq]
            exact drop_set_pair_snd i ks (toList h aNew) (toList h bNew)
              hlt_next_ks
          have hentriesMid_drop_i1 : entriesMid.drop (i + 1) =
              entries.drop (i + 1) := by
            dsimp only [entriesMid]
            exact drop_set_before (i + 1) i entries up (Nat.lt_succ_self i)
          have hdrop_next : ks.drop (i + 1) =
              toList h kidNext :: ks.drop (i + 2) := by
            have h := drop_eq_cons_of_listAt? hget_ks_next
            have hd : i + 1 + 1 = i + 2 := by rw [Nat.add_assoc]
            rw [hd] at h
            exact h
          have hT_split : T = toList h kidNext ++ S := by
            dsimp only [T, S]
            rw [hdrop_next, weave_cons_eq]
          have htailNew : weave (ksMid.drop (i + 1))
                (entriesMid.drop (i + 1)) = toList h bNew ++ S := by
            rw [hksMid_drop_i1, hentriesMid_drop_i1, weave_cons_eq]
          have htoMid : toList (h + 1) nMid = toList (h + 1) n := by
            have hsplitNewRaw := weave_split_with_entry i ksMid entriesMid
              (toList h aNew) up hlen_ksMid
              (by dsimp only [entriesMid]; rw [List.length_set];
                  exact hi_lt_entries)
              hgetKsMid_i hgetEntriesMid_i
            have hsplitNew : toList (h + 1) nMid =
                P ++ toList h aNew ++ up :: (toList h bNew ++ S) := by
              rw [htoMidDef]
              rw [hksMid_take_i, hentriesMid_take_i, htailNew] at hsplitNewRaw
              simpa only [P] using hsplitNewRaw
            rw [hsplitNew, hsplitOld, haSplit, hT_split, hkidNextSplit]
            simp only [List.append_assoc, List.cons_append]
          have hgoodMid : Good (h + 1) low nMid := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · change low ≤ entriesMid.length
              dsimp only [entriesMid]
              rw [List.length_set]
              exact hlow
            · change entriesMid.length ≤ most
              dsimp only [entriesMid]
              rw [List.length_set]
              exact hmost
            · change kidsMid.length = entriesMid.length + 1
              dsimp only [kidsMid, entriesMid]
              rw [List.length_set, List.length_set, List.length_set]
              exact hlenkids
            · change Inner.total n = (toList (h + 1) nMid).length
              rw [htoMid]
              exact htot
            · intro kid hk
              dsimp only [nMid, setPair, kidsMid] at hk
              rcases mem_set_imp hk with rfl | hkPrev
              · exact hgoodBNew
              · rcases mem_set_imp hkPrev with rfl | hkOld
                · exact hgoodANew
                · exact hall kid hkOld
          have hiMid : i ≤ (Inner.entries nMid).length := by
            change i ≤ entriesMid.length
            dsimp only [entriesMid]
            rw [List.length_set]
            exact hi_entries_i
          have hgetKidMid : (listAt? ((Inner.kids nMid)) (i)) = some aNew := by
            have hset := listAt?_set_pair_fst i kids aNew bNew hi_lt_kids
            dsimp only [nMid, setPair, kidsMid]
            exact hset
          have hleastANew : least ≤ count h aNew := by
            rw [hcountANew, hcountKid]
            decide
          have hinsideAList : inside < (toList h aNew).length := by
            rw [haSplit, List.length_append]
            exact Nat.lt_of_lt_of_le hinside_lt (Nat.le_add_right _ _)
          have hrankMid : rank = i +
              (((Inner.kids nMid).take i).map
                (fun kid => (toList h kid).length)).sum + inside := by
            have htake : (Inner.kids nMid).take i = kids.take i := by
              dsimp only [nMid, setPair, kidsMid]
              exact take_set_pair_fst i kids aNew bNew hi_lt_kids
            rw [htake]
            exact hrank_offset_i
          have hleft_cond : ¬ (0 < i ∧
              Option.any (fun kid : Node α h => decide (least ≤ count h kid))
                ((listAt? ((Inner.kids n)) (i - 1))) = true) := by
            simpa only [rich, kids] using hleft
          have hinsideATotal : inside < total h aNew := by
            rw [good_total hgoodANew]
            exact hinsideAList
          have hright_cond : i < (Inner.entries n).length ∧
              Option.any (fun kid : Node α h => decide (least ≤ count h kid))
                ((listAt? ((Inner.kids n)) (i + 1))) = true := by
            refine ⟨hi_lt_entries, ?_⟩
            have hgi : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
            rw [hgi, Option.any_some]
            exact decide_eq_true_eq.mpr hrichNextCount
          have hprep : prepare h n rank = some (nMid, i, inside) := by
            have hchild_eq' :
                childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
            have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
            have hgetNext' : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
            have hfromR' : fromRight h nodeKid sepRight kidNext =
                some (aNew, up, bNew) := hfromR
            dsimp only [prepare]
            simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
              hnotRichKid, hleft_cond, hright_cond, hrichNextCount,
              hgetEntry', hgetNext', hfromR', Bind.bind, Option.bind]
            rfl
          refine ⟨nMid, i, inside, aNew, hprep, hgoodMid, rfl, hiMid,
            hgetKidMid, hgoodANew, hleastANew, hinsideATotal, ?_⟩
          intro childOut hlist
          have hupd := node_replace_delete_list h nMid i inside rank aNew
            childOut hgoodMid.2.2.1 hiMid hgetKidMid hinsideAList hlist hrankMid
          rw [hupd, htoMid]
        · by_cases hnotlast : i < entries.length
          · -- B4: merge with right sibling
            have hri_false : rich i = false := by
              cases hb : rich i with
              | false => rfl
              | true => exact absurd hb hri
            have hnotRichKid : ¬ least ≤ count h nodeKid := by
              intro hle
              apply hri
              have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
              dsimp only [rich, kids]
              rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
            have hcountKid : count h nodeKid = least - 1 := by
              have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
              have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
              have hlt8 : count h nodeKid < 8 := hlt
              have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
              exact Nat.le_antisymm hle7 hge
            have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
            have hi_lt_kids : i < kids.length := by
              rw [hlen_kids_ent]
              exact Nat.lt_succ_of_lt hnotlast
            have hlt_next_kids : i + 1 < kids.length := by
              rw [hlen_kids_ent]
              exact Nat.succ_lt_succ hnotlast
            rcases listAt?_some_of_lt hlt_next_kids with ⟨kidNext, hgetNext⟩
            have hmemNext : kidNext ∈ kids := listAt?_mem hgetNext
            have hgoodNext : Good h 7 kidNext := hall_kids kidNext hmemNext
            have hnotRichNext : ¬ least ≤ count h kidNext := by
              intro hle
              apply hright
              refine ⟨hnotlast, ?_⟩
              have hgi : (listAt? ((Inner.kids n)) (i + 1)) = some kidNext := hgetNext
              dsimp only [rich, kids]
              rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
            have hcountNext : count h kidNext = least - 1 := by
              have hge : 7 ≤ count h kidNext := good_count_ge hgoodNext
              have hlt : count h kidNext < least := Nat.lt_of_not_le hnotRichNext
              have hlt8 : count h kidNext < 8 := hlt
              have hle7 : count h kidNext ≤ 7 := Nat.lt_succ_iff.mp hlt8
              exact Nat.le_antisymm hle7 hge
            rcases listAt?_some_of_lt hnotlast with ⟨e, hgetEntry⟩
            have hgetEntry' : (listAt? ((Inner.entries n)) (i)) = some e := hgetEntry
            rcases mergeKids_spec h n low i nodeKid kidNext e good0 slack hnotlast
              hget_i hgetNext hgetEntry' hgoodKid hgoodNext hcountKid hcountNext with
              ⟨nMid, hmergeEq, hgoodMid, htotalMid, htoMid, hnMidRep⟩
            let joined := joinNodes h nodeKid e kidNext
            have hjoinSpec := joinNodes_spec h nodeKid kidNext e hgoodKid hgoodNext
              hcountKid hcountNext
            rcases hjoinSpec with ⟨hgoodJoined, htoJoined, htotJoined⟩
            have hcountJoined : count h joined = 15 := by
              dsimp only [joined]
              rw [count_joinNodes h nodeKid kidNext e, hcountKid, hcountNext]
              decide
            have hinsideJoined : inside < (toList h joined).length := by
              rw [htoJoined, List.length_append, List.length_cons]
              exact Nat.lt_of_lt_of_le hinside_lt (Nat.le_add_right _ _)
            have hgetJoined : (listAt? ((Inner.kids nMid)) (i)) = some joined := by
              rw [hnMidRep]
              have htake_len : (kids.take i).length = i := by
                rw [List.length_take]
                exact Nat.min_eq_left (Nat.le_of_lt hi_lt_kids)
              rw [listAt?_append]
              have hnot : ¬ i < ((Inner.kids n).take i).length := by
                rw [show (Inner.kids n).take i = kids.take i from rfl, htake_len]
                exact Nat.lt_irrefl i
              rw [ite_eq_right hnot]
              rw [show (Inner.kids n).take i = kids.take i from rfl, htake_len,
                Nat.sub_self, listAt?_cons_zero]
            have hlenEntriesMid : (Inner.entries nMid).length = entries.length - 1 := by
              rw [hnMidRep]
              exact length_take_delete entries i hnotlast
            have hiMid : i ≤ (Inner.entries nMid).length := by
              rw [hlenEntriesMid]
              exact Nat.le_sub_one_of_lt hnotlast
            have hkidsMid_take : (Inner.kids nMid).take i = kids.take i := by
              rw [hnMidRep]
              have htake_len : (kids.take i).length = i := by
                rw [List.length_take]
                exact Nat.min_eq_left (Nat.le_of_lt hi_lt_kids)
              rw [take_append_eq, htake_len, Nat.sub_self, List.take_zero,
                List.append_nil]
              exact List.take_of_length_le (Nat.le_of_eq htake_len)
            have hrankMid : rank = i +
                (((Inner.kids nMid).take i).map
                  (fun kid => (toList h kid).length)).sum + inside := by
              rw [hkidsMid_take]
              exact hrank_offset_i
            have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
              decide_eq_false_iff_not.mpr hnotRichKid
            have hleft_cond : ¬ (0 < i ∧
                Option.any (fun kid : Node α h => decide (least ≤ count h kid))
                  ((listAt? ((Inner.kids n)) (i - 1))) = true) := by
              simpa only [rich, kids] using hleft
            have hright_cond : ¬ (i < (Inner.entries n).length ∧
                Option.any (fun kid : Node α h => decide (least ≤ count h kid))
                  ((listAt? ((Inner.kids n)) (i + 1))) = true) := by
              simpa only [rich, kids, entries] using hright
            have hprep : prepare h n rank = some (nMid, i, inside) := by
              have hchild_eq' :
                  childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
              have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
              have hmergeEq' : mergeKids h n i = some nMid := hmergeEq
              have hnotlast' : i < (Inner.entries n).length := hnotlast
              have hnotright : ¬ (Option.any (fun kid : Node α h =>
                  decide (least ≤ count h kid)) ((listAt? ((Inner.kids n)) (i + 1))) = true) :=
                fun h => hright_cond ⟨hnotlast', h⟩
              dsimp only [prepare]
              simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
                hnotRichKid, hleft_cond, hnotright, hnotlast', hmergeEq',
                Bind.bind, Option.bind]
            refine ⟨nMid, i, inside, joined, hprep, hgoodMid, htotalMid, hiMid,
              hgetJoined, hgoodJoined, ?_, ?_, ?_⟩
            · rw [hcountJoined]
              decide
            · rw [good_total hgoodJoined]
              exact hinsideJoined
            · intro childOut hlist
              have hupd := node_replace_delete_list h nMid i inside rank joined
                childOut hgoodMid.2.2.1 hiMid hgetJoined hinsideJoined hlist hrankMid
              rw [htoMid] at hupd
              exact hupd
          · -- B5: merge with left sibling (last child)
            have hi_eq : i = entries.length :=
              Nat.le_antisymm hi_entries_i (Nat.le_of_not_lt hnotlast)
            have hpos_entries : 0 < entries.length := pos
            have hi_pos : 0 < i := by
              rw [hi_eq]
              exact hpos_entries
            have hj_lt_i : i - 1 < i := Nat.sub_one_lt (Nat.ne_of_gt hi_pos)
            let j := i - 1
            have hsub_add1 : j + 1 = i := by
              dsimp only [j]
              exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
            have hj_lt_entries : j < entries.length := by
              dsimp only [j]
              rw [← hi_eq]
              exact hj_lt_i
            have hlen_kids_ent : kids.length = entries.length + 1 := hlenkids
            have hj_lt_kids : j < kids.length := by
              rw [hlen_kids_ent, ← hi_eq]
              exact Nat.lt_succ_of_lt hj_lt_i
            have hi_lt_kids : i < kids.length := by
              rw [hlen_kids_ent, ← hi_eq]
              exact Nat.lt_succ_iff.mpr (Nat.le_refl i)
            rcases listAt?_some_of_lt hj_lt_kids with ⟨kidPrev, hgetPrev⟩
            have hmemPrev : kidPrev ∈ kids := listAt?_mem hgetPrev
            have hgoodPrev : Good h 7 kidPrev := hall_kids kidPrev hmemPrev
            have hnotRichPrev : ¬ least ≤ count h kidPrev := by
              intro hle
              have hrichPrev : rich (i - 1) = true := by
                have hgi : (listAt? ((Inner.kids n)) (j)) = some kidPrev := hgetPrev
                dsimp only [rich, kids, j]
                rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
              apply hleft
              exact ⟨hi_pos, hrichPrev⟩
            have hcountPrev : count h kidPrev = least - 1 := by
              have hge : 7 ≤ count h kidPrev := good_count_ge hgoodPrev
              have hlt : count h kidPrev < least := Nat.lt_of_not_le hnotRichPrev
              have hlt8 : count h kidPrev < 8 := hlt
              have hle7 : count h kidPrev ≤ 7 := Nat.lt_succ_iff.mp hlt8
              exact Nat.le_antisymm hle7 hge
            have hri_false : rich i = false := by
              cases hb : rich i with
              | false => rfl
              | true => exact absurd hb hri
            have hnotRichKid : ¬ least ≤ count h nodeKid := by
              intro hle
              apply hri
              have hgi : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
              dsimp only [rich, kids]
              rw [hgi, Option.any_some, decide_eq_true_eq.mpr hle]
            have hcountKid : count h nodeKid = least - 1 := by
              have hge : 7 ≤ count h nodeKid := good_count_ge hgoodKid
              have hlt : count h nodeKid < least := Nat.lt_of_not_le hnotRichKid
              have hlt8 : count h nodeKid < 8 := hlt
              have hle7 : count h nodeKid ≤ 7 := Nat.lt_succ_iff.mp hlt8
              exact Nat.le_antisymm hle7 hge
            rcases listAt?_some_of_lt hj_lt_entries with ⟨e, hgetEntry⟩
            have hgetEntry' : (listAt? ((Inner.entries n)) (j)) = some e := hgetEntry
            have hgetNextKid : (listAt? ((Inner.kids n)) (j + 1)) = some nodeKid := by
              rw [hsub_add1]
              exact hget_i
            have hgetPrev' : (listAt? ((Inner.kids n)) (j)) = some kidPrev := hgetPrev
            rcases mergeKids_spec h n low j kidPrev nodeKid e good0 slack
              hj_lt_entries hgetPrev' hgetNextKid hgetEntry' hgoodPrev hgoodKid
              hcountPrev hcountKid with
              ⟨nMid, hmergeEq, hgoodMid, htotalMid, htoMid, hnMidRep⟩
            let joined := joinNodes h kidPrev e nodeKid
            have hjoinSpec := joinNodes_spec h kidPrev nodeKid e hgoodPrev hgoodKid
              hcountPrev hcountKid
            rcases hjoinSpec with ⟨hgoodJoined, htoJoined, htotJoined⟩
            have hcountJoined : count h joined = 15 := by
              dsimp only [joined]
              rw [count_joinNodes h kidPrev nodeKid e, hcountPrev, hcountKid]
              decide
            let before := total h kidPrev
            let insideNew := inside + before + 1
            have htotalPrev : total h kidPrev = (toList h kidPrev).length :=
              good_total hgoodPrev
            have hinsideJoined : insideNew < (toList h joined).length := by
              have hle1 : inside + 1 ≤ (toList h nodeKid).length :=
                Nat.succ_le_of_lt hinside_lt
              have hlt : inside + 1 < (toList h nodeKid).length + 1 :=
                Nat.lt_succ_of_le hle1
              have hadd := Nat.add_lt_add_left hlt (toList h kidPrev).length
              rw [htoJoined, List.length_append, List.length_cons]
              have hEqL : insideNew =
                  (toList h kidPrev).length + (inside + 1) := by
                dsimp only [insideNew, before]
                rw [htotalPrev]
                simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              rw [hEqL]
              exact hadd
            have hgetJoined : (listAt? ((Inner.kids nMid)) (j)) = some joined := by
              rw [hnMidRep]
              have htake_len : (kids.take j).length = j := by
                rw [List.length_take]
                exact Nat.min_eq_left (Nat.le_of_lt hj_lt_kids)
              rw [listAt?_append]
              have hnot : ¬ j < ((Inner.kids n).take j).length := by
                rw [show (Inner.kids n).take j = kids.take j from rfl, htake_len]
                exact Nat.lt_irrefl j
              rw [ite_eq_right hnot]
              rw [show (Inner.kids n).take j = kids.take j from rfl, htake_len,
                Nat.sub_self, listAt?_cons_zero]
            have hlenEntriesMid : (Inner.entries nMid).length = entries.length - 1 := by
              rw [hnMidRep]
              exact length_take_delete entries j hj_lt_entries
            have hiMid : j ≤ (Inner.entries nMid).length := by
              rw [hlenEntriesMid]
              exact Nat.le_sub_one_of_lt hj_lt_entries
            have hkidsMid_take : (Inner.kids nMid).take j = kids.take j := by
              rw [hnMidRep]
              have htake_len : (kids.take j).length = j := by
                rw [List.length_take]
                exact Nat.min_eq_left (Nat.le_of_lt hj_lt_kids)
              rw [take_append_eq, htake_len, Nat.sub_self, List.take_zero,
                List.append_nil]
              exact List.take_of_length_le (Nat.le_of_eq htake_len)
            have htake_i_eq : kids.take i = kids.take j ++ [kidPrev] := by
              have h := take_append_listAt? hgetPrev
              rw [hsub_add1] at h
              exact h.symm
            have hsum_i : ((kids.take i).map
                  (fun k => (toList h k).length)).sum =
                ((kids.take j).map (fun k => (toList h k).length)).sum +
                  (toList h kidPrev).length := by
              rw [htake_i_eq, List.map_append, List.map_singleton,
                List.sum_append]
              rw [List.sum_singleton]
            have hrankMid : rank = j +
                (((Inner.kids nMid).take j).map
                  (fun kid => (toList h kid).length)).sum + insideNew := by
              rw [hkidsMid_take, hrank_offset_i, hsum_i]
              dsimp only [insideNew, before]
              rw [htotalPrev, ← hsub_add1]
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            have hri_dec_false : decide (least ≤ count h nodeKid) = false :=
              decide_eq_false_iff_not.mpr hnotRichKid
            have hnotBoth : ¬ (0 < i ∧ least ≤ count h kidPrev) := by
              intro h
              apply hleft
              refine ⟨h.1, ?_⟩
              have hgi : (listAt? ((Inner.kids n)) (i - 1)) = some kidPrev := hgetPrev
              dsimp only [rich, kids]
              rw [hgi, Option.any_some, decide_eq_true_eq.mpr h.2]
            have hprep : prepare h n rank = some (nMid, j, insideNew) := by
              have hchild_eq' :
                  childAt ((Inner.kids n).map (total h)) rank = (i, inside) := hchild_eq
              have hget_i' : (listAt? ((Inner.kids n)) (i)) = some nodeKid := hget_i
              have hgetPrev'' : (listAt? ((Inner.kids n)) (i - 1)) = some kidPrev := hgetPrev
              have hmergeEq' : mergeKids h n (i - 1) = some nMid := hmergeEq
              have hnotlast' : ¬ i < (Inner.entries n).length := hnotlast
              dsimp only [prepare]
              simp [hchild_eq', hget_i', hbound, hri_false, hri_dec_false,
                hnotRichKid, hnotBoth, hnotlast', hgetPrev'', hmergeEq',
                Bind.bind, Option.bind]
              exact ⟨rfl, rfl⟩
            refine ⟨nMid, j, insideNew, joined, hprep, hgoodMid, htotalMid,
              hiMid, hgetJoined, hgoodJoined, ?_, ?_, ?_⟩
            · rw [hcountJoined]
              decide
            · rw [good_total hgoodJoined]
              exact hinsideJoined
            · intro childOut hlist
              have hupd := node_replace_delete_list h nMid j insideNew rank joined
                childOut hgoodMid.2.2.1 hiMid hgetJoined hinsideJoined hlist hrankMid
              rw [htoMid] at hupd
              exact hupd

private theorem removeFrom_spec {α : Type} :
    ∀ (h : Nat) (n : Node α h) (low rank : Nat),
    Good h low n → (low = 0 ∨ low < count h n) →
    0 < count h n → rank < total h n →
    ∃ n', removeFrom h n rank = some n' ∧
      Good h low n' ∧
      total h n' = total h n - 1 ∧
      toList h n' = (toList h n).take rank ++ (toList h n).drop (rank + 1)
  | 0, n, low, rank, good, slack, _, hrank => by
      rcases good with ⟨hlow, hmost, htot⟩
      let es := Leaf.entries n
      have hrank_es : rank < es.length := by
        have h : rank < Leaf.total n := hrank
        have h' := h
        rw [htot] at h'
        exact h'
      let es' := es.take rank ++ es.drop (rank + 1)
      let out := Leaf.mk (Leaf.total n - 1) es'
      have hrem : removeFrom 0 n rank = some out := by
        rw [removeFrom.eq_1]
        dsimp only [out, es]
        rfl
      have hlen' : es'.length = es.length - 1 := by
        dsimp only [es']
        exact length_take_delete es rank hrank_es
      have hgoodOut : Good 0 low out := by
        refine ⟨?_, ?_, ?_⟩
        · change low ≤ es'.length
          rw [hlen']
          rcases slack with h0 | hlt
          · rw [h0]
            exact Nat.zero_le _
          · exact Nat.le_sub_one_of_lt hlt
        · change es'.length ≤ most
          rw [hlen']
          exact Nat.le_trans (Nat.sub_le _ _) hmost
        · change Leaf.total n - 1 = es'.length
          rw [hlen']
          dsimp only [es]
          rw [htot]
      refine ⟨out, hrem, hgoodOut, rfl, ?_⟩
      dsimp only [out, toList, es']
  | h + 1, n, low, rank, good, slack, pos, hrank => by
      have good0 : Good (h + 1) low n := good
      rcases good with ⟨hlow, hmost, hlenkids, htot, hall⟩
      have hrankList : rank < (toList (h + 1) n).length := by
        rw [← htot]
        exact hrank
      rcases prepare_spec h n low rank good0 slack pos hrank with
        ⟨nMid, i, inside, kidMid, hprep, hgoodMid, htotalMid, hiMid,
          hgetKidMid, hgoodKidMid, hleastKid, hinsideLtTotal, hdeletion⟩
      have kidSlack : 7 = 0 ∨ 7 < count h kidMid := by
        right
        exact Nat.lt_of_lt_of_le (by decide : 7 < least) hleastKid
      have kidPos : 0 < count h kidMid :=
        Nat.lt_of_lt_of_le (by decide : 0 < least) hleastKid
      rcases removeFrom_spec h kidMid 7 inside hgoodKidMid kidSlack kidPos
          hinsideLtTotal with
        ⟨kidOut, hremKid, hgoodKidOut, htotKidOut, hlistKidOut⟩
      let kidsMid := Inner.kids nMid
      let entriesMid := Inner.entries nMid
      let ksMid := kidsMid.map (toList h)
      let prepRank := i +
        ((kidsMid.take i).map (fun kid => (toList h kid).length)).sum + inside
      let out := Inner.mk (Inner.total nMid - 1) entriesMid
        (kidsMid.set i kidOut)
      have hlenks : ksMid.length = entriesMid.length + 1 := by
        dsimp only [ksMid, kidsMid, entriesMid]
        rw [List.length_map]
        exact hgoodMid.2.2.1
      have hgetKsMid : (listAt? (ksMid) (i)) = some (toList h kidMid) := by
        dsimp only [ksMid, kidsMid]
        rw [listAt?_map, hgetKidMid]
        rfl
      have hinsideKidLen : inside < (toList h kidMid).length := by
        rw [← good_total hgoodKidMid]
        exact hinsideLtTotal
      have hsum_take_mid : ((ksMid.take i).map List.length).sum =
          ((kidsMid.take i).map (fun kid => (toList h kid).length)).sum := by
        dsimp only [ksMid, kidsMid]
        rw [← List.map_take, List.map_map]
        rfl
      have hleEnd := weave_child_end_le_length i ksMid entriesMid
        (toList h kidMid) hlenks hiMid hgetKsMid
      have hleEnd' : i +
            ((kidsMid.take i).map (fun kid => (toList h kid).length)).sum +
            (toList h kidMid).length ≤ (toList (h + 1) nMid).length := by
        have h := hleEnd
        rw [hsum_take_mid] at h
        exact h
      have hprepRank_lt : prepRank < (toList (h + 1) nMid).length := by
        dsimp only [prepRank]
        have hltPrefix : i +
              ((kidsMid.take i).map (fun kid => (toList h kid).length)).sum +
              inside < i +
              ((kidsMid.take i).map (fun kid => (toList h kid).length)).sum +
              (toList h kidMid).length :=
          Nat.add_lt_add_left hinsideKidLen _
        exact Nat.lt_of_lt_of_le hltPrefix hleEnd'
      have hremoveInner := removeInnerNode h low nMid i inside prepRank
        kidMid kidOut hgoodMid hiMid hgetKidMid hinsideKidLen hgoodKidOut
        hlistKidOut rfl hprepRank_lt
      dsimp only at hremoveInner
      rcases hremoveInner with ⟨hgoodOut, htotOut, _⟩
      have htotOut' : total (h + 1) out = total (h + 1) n - 1 := by
        rw [htotOut, htotalMid]
      have hrem : removeFrom (h + 1) n rank = some out := by
        dsimp only [out, entriesMid, kidsMid]
        rw [removeFrom.eq_2]
        simp [hprep, Bind.bind, Option.bind, hgetKidMid, hremKid]
        rfl
      have hlistOutOld : toList (h + 1) out =
          (toList (h + 1) n).take rank ++ (toList (h + 1) n).drop (rank + 1) := by
        dsimp only [out, entriesMid, kidsMid]
        exact hdeletion kidOut hlistKidOut
      exact ⟨out, hrem, hgoodOut, htotOut', hlistOutOld⟩

theorem remove_ok {α : Type} (tree : Tree α) (rank : Nat) (good : tree.Good)
    (fits : rank < tree.list.length) :
    ∃ out, tree.remove rank = some out ∧ out.Good ∧
      out.list = tree.list.take rank ++ tree.list.drop (rank + 1) := by
  cases tree with
  | empty =>
      dsimp only [Tree.list] at fits
      exact False.elim (Nat.not_lt_zero rank fits)
  | root h n =>
      have goodRoot : Good h 1 n := good
      have fitsList : rank < (toList h n).length := fits
      have good0 : Good h 0 n := good_mono (Nat.zero_le 1) goodRoot
      have hrankTotal : rank < total h n := by
        rw [good_total goodRoot]
        exact fitsList
      have hpos : 0 < count h n :=
        Nat.lt_of_lt_of_le (by decide : 0 < 1) (good_count_ge goodRoot)
      rcases removeFrom_spec h n 0 rank good0 (Or.inl rfl) hpos hrankTotal with
        ⟨nOut, hrem, hgood0Out, htotOut, hlistOut⟩
      cases h with
      | zero =>
          cases hes : Leaf.entries nOut with
          | nil =>
              let out : Tree α := Tree.empty
              have hlower : Tree.lower 0 nOut = some out := by
                dsimp only [Tree.lower, out]
                rw [hes]
                simp only [List.isEmpty_nil, ite_true]
              have houtGood : out.Good := trivial
              have houtList : out.list =
                  (toList 0 n).take rank ++ (toList 0 n).drop (rank + 1) := by
                have hzero : toList 0 nOut = [] := hes
                rw [← hlistOut, hzero]
                rfl
              have hremove : Tree.remove (Tree.root 0 n) rank = some out := by
                dsimp only [Tree.remove]
                rw [hrem]
                simp only [Bind.bind, Option.bind]
                exact hlower
              exact ⟨out, hremove, houtGood, houtList⟩
          | cons e rest =>
              let out : Tree α := Tree.root 0 nOut
              have hlower : Tree.lower 0 nOut = some out := by
                dsimp only [Tree.lower, out]
                rw [hes]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
              have hgood1Out : Good 0 1 nOut := by
                refine ⟨?_, good_count_le hgood0Out, good_total hgood0Out⟩
                change 1 ≤ (Leaf.entries nOut).length
                rw [hes, List.length_cons]
                exact Nat.succ_le_succ (Nat.zero_le rest.length)
              have hremove : Tree.remove (Tree.root 0 n) rank = some out := by
                dsimp only [Tree.remove]
                rw [hrem]
                simp only [Bind.bind, Option.bind]
                exact hlower
              have houtList : out.list =
                  (toList 0 n).take rank ++ (toList 0 n).drop (rank + 1) := by
                change toList 0 nOut = _
                exact hlistOut
              exact ⟨out, hremove, hgood1Out, houtList⟩
      | succ k =>
          rcases hgood0Out with ⟨_, hmostOut, hlenkidsOut, htotGoodOut, hallOut⟩
          cases hes : Inner.entries nOut with
          | nil =>
              have hlenKids1 : (Inner.kids nOut).length = 1 := by
                rw [hlenkidsOut, hes, List.length_nil]
              cases hks : Inner.kids nOut with
              | nil =>
                  rw [hks, List.length_nil] at hlenKids1
                  exact absurd hlenKids1 (by decide)
              | cons child restKids =>
                  have hlenRest : restKids.length = 0 := by
                    have h := hlenKids1
                    rw [hks, List.length_cons] at h
                    exact Nat.succ.inj h
                  have hrest : restKids = [] :=
                    List.eq_nil_of_length_eq_zero hlenRest
                  subst hrest
                  let out : Tree α := Tree.root k child
                  have hlower : Tree.lower (k + 1) nOut = some out := by
                    dsimp only [Tree.lower, out]
                    rw [hes, hks]
                    simp only [List.isEmpty_nil, List.head?_cons, Option.map_some,
                      ite_true]
                  have hmemChild : child ∈ Inner.kids nOut := by
                    rw [hks]
                    exact List.mem_cons_self
                  have hchildGood : Good k (least - 1) child :=
                    hallOut child hmemChild
                  have hgoodOut : out.Good :=
                    good_mono (by decide : 1 ≤ least - 1) hchildGood
                  have htoEmpty : toList (k + 1) nOut = toList k child := by
                    dsimp only [toList]
                    rw [hes, hks]
                    simp only [List.map_cons, List.map_nil]
                    rfl
                  have houtList : out.list =
                      (toList (k + 1) n).take rank ++
                        (toList (k + 1) n).drop (rank + 1) := by
                    change toList k child = _
                    rw [← htoEmpty]
                    exact hlistOut
                  have hremove : Tree.remove (Tree.root (k + 1) n) rank = some out := by
                    dsimp only [Tree.remove]
                    rw [hrem]
                    simp only [Bind.bind, Option.bind]
                    exact hlower
                  exact ⟨out, hremove, hgoodOut, houtList⟩
          | cons e rest =>
              let out : Tree α := Tree.root (k + 1) nOut
              have hlower : Tree.lower (k + 1) nOut = some out := by
                dsimp only [Tree.lower, out]
                rw [hes]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
              have hgood1Out : Good (k + 1) 1 nOut := by
                refine ⟨?_, hmostOut, hlenkidsOut, htotGoodOut, hallOut⟩
                change 1 ≤ (Inner.entries nOut).length
                rw [hes, List.length_cons]
                exact Nat.succ_le_succ (Nat.zero_le rest.length)
              have hremove : Tree.remove (Tree.root (k + 1) n) rank = some out := by
                dsimp only [Tree.remove]
                rw [hrem]
                simp only [Bind.bind, Option.bind]
                exact hlower
              have houtList : out.list =
                  (toList (k + 1) n).take rank ++
                    (toList (k + 1) n).drop (rank + 1) := by
                change toList (k + 1) nOut = _
                exact hlistOut
              exact ⟨out, hremove, hgood1Out, houtList⟩

private def AllGtBefore {α : Type} (probe : α → Ordering) (es : List α) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ e, listAt? es i = some e → probe e = .gt

private def AllLtFrom {α : Type} (probe : α → Ordering) (es : List α) (k : Nat) : Prop :=
  ∀ i, k ≤ i → ∀ e, listAt? es i = some e → probe e = .lt

private theorem ordered_lt_tail {α : Type} {probe : α → Ordering} {es : List α}
    {k : Nat} {e : α} (hord : Ordered probe es) (hk : listAt? es k = some e)
    (hpe : probe e = .lt) :
    ∀ i, k ≤ i → ∀ e', listAt? es i = some e' → probe e' = .lt := by
  intro i hki e' hi
  by_cases h : k = i
  · subst i
    rw [hk] at hi
    have he : e = e' := Option.some.inj hi
    subst e'
    exact hpe
  · have hki_lt : k < i := Nat.lt_of_le_of_ne hki h
    have hrel := pairwise_of_listAt? hord hki_lt hk hi
    exact hrel.2 hpe

private theorem ordered_gt_prefix {α : Type} {probe : α → Ordering} {es : List α}
    {k : Nat} {e : α} (hord : Ordered probe es) (hk : listAt? es k = some e)
    (hpe : probe e = .gt) :
    ∀ i, i ≤ k → ∀ e', listAt? es i = some e' → probe e' = .gt := by
  intro i hik e' hi
  by_cases h : i = k
  · subst i
    rw [hk] at hi
    have he : e = e' := Option.some.inj hi
    subst e'
    exact hpe
  · have hlt : i < k := Nat.lt_of_le_of_ne hik h
    have hrel := pairwise_of_listAt? hord hlt hi hk
    cases hp : probe e' with
    | lt =>
        exfalso
        have hklt : probe e = .lt := hrel.2 hp
        rw [hpe] at hklt
        exact Ordering.noConfusion hklt
    | eq =>
        exfalso
        have hklt : probe e = .lt := hrel.1 hp
        rw [hpe] at hklt
        exact Ordering.noConfusion hklt
    | gt => rfl

private theorem half_ge_left {low high : Nat} (h : low < high) :
    low ≤ (low + high) / 2 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  rw [Nat.mul_comm low 2, Nat.two_mul]
  exact Nat.add_le_add_left (Nat.le_of_lt h) low

private theorem half_lt_right {low high : Nat} (h : low < high) :
    (low + high) / 2 < high := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  rw [Nat.mul_comm high 2, Nat.two_mul]
  exact Nat.add_lt_add_right h high

private theorem sub_lt_succ_of_lt_le {a b fuel : Nat} (h1 : a < b)
    (h2 : b ≤ fuel + 1) : a ≤ fuel := by
  exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le h1 h2)

private theorem search_spec {α : Type} (probe : α → Ordering) (es : List α) :
    ∀ (fuel low high : Nat), low ≤ high → high ≤ es.length →
      high - low ≤ fuel → Ordered probe es →
      AllGtBefore probe es low → AllLtFrom probe es high →
      let res := search probe es fuel low high
      low ≤ res.1 ∧ res.1 ≤ high ∧
      (res.2 = true → res.1 < high ∧
        ∃ e, (listAt? (es) (res.1)) = some e ∧ probe e = .eq) ∧
      (res.2 = false → AllGtBefore probe es res.1 ∧ AllLtFrom probe es res.1)
  | 0, low, high, hlowhigh, hhighlen, hfuel, hord, hgt, hlt => by
      have hsub0 : high - low = 0 := Nat.le_zero.mp hfuel
      have hhighlelow : high ≤ low := Nat.sub_eq_zero_iff_le.mp hsub0
      have hEq : high = low := Nat.le_antisymm hhighlelow hlowhigh
      rw [search.eq_1]
      dsimp only
      refine ⟨Nat.le_refl _, hlowhigh, ?_, ?_⟩
      · intro htrue
        exact Bool.noConfusion htrue
      · intro _
        refine ⟨hgt, ?_⟩
        rw [← hEq]
        exact hlt
  | fuel + 1, low, high, hlowhigh, hhighlen, hfuel, hord, hgt, hlt => by
      by_cases hltb : low < high
      · have hm_ge : low ≤ (low + high) / 2 := half_ge_left hltb
        have hm_lt : (low + high) / 2 < high := half_lt_right hltb
        have hm_len : (low + high) / 2 < es.length :=
          Nat.lt_of_lt_of_le hm_lt hhighlen
        rcases listAt?_some_of_lt hm_len with ⟨mid, hget⟩
        rw [search.eq_2, ite_eq_left hltb]
        simp only [hget]
        cases hp : probe mid with
        | eq =>
            dsimp only
            refine ⟨hm_ge, Nat.le_of_lt hm_lt, ?_, ?_⟩
            · intro _
              exact ⟨hm_lt, mid, hget, hp⟩
            · intro hfalse
              exact Bool.noConfusion hfalse
        | lt =>
            dsimp only
            have hfuel' : (low + high) / 2 - low ≤ fuel := by
              have hlt_sub : (low + high) / 2 - low < high - low :=
                Nat.sub_lt_sub_right hm_ge hm_lt
              exact sub_lt_succ_of_lt_le hlt_sub hfuel
            have hlt_mid : AllLtFrom probe es ((low + high) / 2) := by
              intro i hi e hget_i
              exact ordered_lt_tail hord hget hp i hi e hget_i
            have hrec := search_spec probe es fuel low ((low + high) / 2)
              hm_ge (Nat.le_of_lt hm_len) hfuel' hord hgt hlt_mid
            dsimp only at hrec
            rcases hrec with ⟨hrec_lo, hrec_hi, hrec_true, hrec_false⟩
            refine ⟨hrec_lo, Nat.le_trans hrec_hi (Nat.le_of_lt hm_lt), ?_, ?_⟩
            · intro htrue
              rcases hrec_true htrue with ⟨hlt_hi, e, he, hpe⟩
              exact ⟨Nat.lt_of_lt_of_le hlt_hi (Nat.le_of_lt hm_lt), e, he, hpe⟩
            · intro hfalse
              exact hrec_false hfalse
        | gt =>
            dsimp only
            have hm1_lt_high : (low + high) / 2 + 1 ≤ high :=
              Nat.succ_le_of_lt hm_lt
            have hlow_lt_mid1 : low < (low + high) / 2 + 1 :=
              Nat.lt_of_le_of_lt hm_ge (Nat.lt_succ_self ((low + high) / 2))
            have hfuel' : high - ((low + high) / 2 + 1) ≤ fuel := by
              have hlt_sub : high - ((low + high) / 2 + 1) < high - low :=
                Nat.sub_lt_sub_left hltb hlow_lt_mid1
              exact sub_lt_succ_of_lt_le hlt_sub hfuel
            have hgt_mid : AllGtBefore probe es ((low + high) / 2 + 1) := by
              intro i hi e hget_i
              exact ordered_gt_prefix hord hget hp i (Nat.le_of_lt_succ hi)
                e hget_i
            have hrec := search_spec probe es fuel ((low + high) / 2 + 1) high
              hm1_lt_high hhighlen hfuel' hord hgt_mid hlt
            dsimp only at hrec
            rcases hrec with ⟨hrec_lo, hrec_hi, hrec_true, hrec_false⟩
            have hlow_le_new : low ≤ (low + high) / 2 + 1 :=
              Nat.le_trans hm_ge (Nat.le_of_lt (Nat.lt_succ_self ((low + high) / 2)))
            refine ⟨Nat.le_trans hlow_le_new hrec_lo, hrec_hi, ?_, ?_⟩
            · intro htrue
              rcases hrec_true htrue with ⟨hlt_hi, e, he, hpe⟩
              exact ⟨hlt_hi, e, he, hpe⟩
            · intro hfalse
              exact hrec_false hfalse
      · have hhighlelow : high ≤ low := Nat.le_of_not_lt hltb
        have hEq : high = low := Nat.le_antisymm hhighlelow hlowhigh
        rw [search.eq_2, ite_eq_right hltb]
        dsimp only
        refine ⟨Nat.le_refl _, hlowhigh, ?_, ?_⟩
        · intro htrue
          exact Bool.noConfusion htrue
        · intro _
          refine ⟨hgt, ?_⟩
          rw [← hEq]
          exact hlt

private theorem offset_succ {α : Type} (ks : List (List α)) (prev : Nat)
    (x : List α) (hget : listAt? ks prev = some x) :
    (prev + 1) + ((ks.take (prev + 1)).map List.length).sum =
      (prev + ((ks.take prev).map List.length).sum + x.length) + 1 := by
  have htake : ks.take (prev + 1) = ks.take prev ++ [x] :=
    (take_append_listAt? hget).symm
  rw [htake, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.length_singleton,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem entries_mem_weave {α : Type} : ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length + 1 → ∀ e ∈ es, e ∈ weave ks es
  | [], es, hlen, e, _ => by
      simp only [List.length_nil] at hlen
      exact False.elim (absurd hlen.symm (Nat.succ_ne_zero es.length))
  | _ :: _, [], _, e, he => by simp at he
  | kid :: ks, e0 :: es, hlen, e, he => by
      have hlen' : ks.length = es.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      rcases List.mem_cons.mp he with heq | hmem
      · rw [heq]
        rw [show weave (kid :: ks) (e0 :: es) =
          kid ++ (e0 :: weave ks es) from rfl]
        exact List.mem_append.mpr (Or.inr List.mem_cons_self)
      · have ih := entries_mem_weave ks es hlen' e hmem
        rw [show weave (kid :: ks) (e0 :: es) =
          kid ++ (e0 :: weave ks es) from rfl]
        exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem e0 ih))

private theorem ordered_weave_entries {α : Type} {probe : α → Ordering} :
    ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length + 1 →
    Ordered probe (weave ks es) → Ordered probe es
  | [], es, hlen, _ => by
      simp only [List.length_nil] at hlen
      exact False.elim (absurd hlen.symm (Nat.succ_ne_zero es.length))
  | _ :: _, [], _, _ => by
      exact List.Pairwise.nil
  | kid :: ks, e0 :: es, hlen, hord => by
      have hlen' : ks.length = es.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      change List.Pairwise _ (weave (kid :: ks) (e0 :: es)) at hord
      rw [show weave (kid :: ks) (e0 :: es) =
        kid ++ (e0 :: weave ks es) from rfl] at hord
      have htail_full : List.Pairwise _ (e0 :: weave ks es) :=
        (List.pairwise_append.mp hord).2.1
      have htail : List.Pairwise _ (weave ks es) := List.Pairwise.tail htail_full
      have hEs : Ordered probe es := ordered_weave_entries ks es hlen' htail
      have hcons := List.pairwise_cons.mp htail_full
      have hrel : ∀ x ∈ es,
          (probe e0 = .eq → probe x = .lt) ∧ (probe e0 = .lt → probe x = .lt) := by
        intro x hx
        exact hcons.1 x (entries_mem_weave ks es hlen' x hx)
      exact List.Pairwise.cons hrel hEs

private theorem ordered_weave_kid {α : Type} {probe : α → Ordering} :
    ∀ (ks : List (List α)) (es : List α),
    ks.length = es.length + 1 →
    Ordered probe (weave ks es) →
    ∀ kid ∈ ks, Ordered probe kid
  | [], es, hlen, _, _, _ => by
      simp only [List.length_nil] at hlen
      exact False.elim (absurd hlen.symm (Nat.succ_ne_zero es.length))
  | kid0 :: ks, [], hlen, hord, kid, hk => by
      have hks : ks = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hks
      rw [show weave (kid0 :: []) ([] : List α) = kid0 from rfl] at hord
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact hord
      · simp at hmem
  | kid0 :: ks, e :: es, hlen, hord, kid, hk => by
      have hlen' : ks.length = es.length + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.succ.inj hlen
      change List.Pairwise _ (weave (kid0 :: ks) (e :: es)) at hord
      rw [show weave (kid0 :: ks) (e :: es) =
        kid0 ++ (e :: weave ks es) from rfl] at hord
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact (List.pairwise_append.mp hord).1
      · have htail_full : List.Pairwise _ (e :: weave ks es) :=
          (List.pairwise_append.mp hord).2.1
        have htail : List.Pairwise _ (weave ks es) := List.Pairwise.tail htail_full
        exact ordered_weave_kid ks es hlen' htail kid hmem

private theorem allGtBefore_zero {α : Type} (probe : α → Ordering) (es : List α) :
    AllGtBefore probe es 0 := by
  intro i hi e _
  exact absurd hi (Nat.not_lt_zero i)

private theorem allLtFrom_length {α : Type} (probe : α → Ordering) (es : List α) :
    AllLtFrom probe es es.length := by
  intro i hi e hget
  exact absurd (listAt?_some_lt hget) (Nat.not_lt.mpr hi)

private theorem weave_gt_before_child {α : Type} {probe : α → Ordering} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kid : List α) (r : Nat),
    ks.length = es.length + 1 → i ≤ es.length → (listAt? (ks) (i)) = some kid →
    AllGtBefore probe es i → r ≤ kid.length →
    AllGtBefore probe kid r → Ordered probe (weave ks es) →
    AllGtBefore probe (weave ks es)
      (i + ((ks.take i).map List.length).sum + r) := by
  intro i ks es kid r hlen hi hget hgt rle htgt hord
  intro j hj e hgetj
  let before := i + ((ks.take i).map List.length).sum
  by_cases hjbefore : j < before
  · have hi_pos : 0 < i := by
      by_cases hiz : i = 0
      · subst i
        dsimp only [before] at hjbefore
        simp only [Nat.zero_add, List.take_zero, List.map_nil, List.sum_nil] at hjbefore
        exact absurd hjbefore (Nat.not_lt_zero j)
      · exact Nat.pos_of_ne_zero hiz
    let prev := i - 1
    have hprev_i : prev + 1 = i := by
      dsimp only [prev]
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
    have hprev_lt_i : prev < i := by
      rw [← hprev_i]
      exact Nat.lt_succ_self prev
    have hi_ks : i < ks.length := by
      rw [hlen]
      exact Nat.lt_of_le_of_lt hi (Nat.lt_succ_self es.length)
    have hprev_ks : prev < ks.length := Nat.lt_trans hprev_lt_i hi_ks
    have hprev_es : prev < es.length := Nat.lt_of_lt_of_le hprev_lt_i hi
    rcases listAt?_some_of_lt hprev_ks with ⟨prevKid, hget_prev⟩
    rcases listAt?_some_of_lt hprev_es with ⟨prevE, hget_es_prev⟩
    have hgt_prev : probe prevE = .gt := hgt prev hprev_lt_i prevE hget_es_prev
    have hweave_prev := weave_entry_listAt? prev ks es prevKid hlen hprev_es hget_prev
    have hpivot : listAt? (weave ks es)
        (prev + ((ks.take prev).map List.length).sum + prevKid.length) = some prevE := by
      rw [hweave_prev, hget_es_prev]
    have hoff := offset_succ ks prev prevKid hget_prev
    have hbefore_eq : before =
        prev + ((ks.take prev).map List.length).sum + prevKid.length + 1 := by
      dsimp only [before]
      rw [← hprev_i]
      exact hoff
    have hle_pivot : j ≤ prev + ((ks.take prev).map List.length).sum +
        prevKid.length := by
      rw [hbefore_eq] at hjbefore
      exact Nat.le_of_lt_succ hjbefore
    exact ordered_gt_prefix hord hpivot hgt_prev j hle_pivot e hgetj
  · have hge : before ≤ j := Nat.le_of_not_lt hjbefore
    let l := j - before
    have hjeq : j = before + l := (Nat.add_sub_of_le hge).symm
    have htmp : before + l < before + r := by
      rw [← hjeq]
      exact hj
    have hl_lt_r : l < r := (Nat.add_lt_add_iff_left).mp htmp
    have hl_lt_kid : l < kid.length := Nat.lt_of_lt_of_le hl_lt_r rle
    have hchild := weave_child_listAt? i ks es kid hlen hi hget l hl_lt_kid
    have hkid : listAt? kid l = some e := by
      rw [← hchild]
      rw [hjeq] at hgetj
      exact hgetj
    exact htgt l hl_lt_r e hkid

private theorem weave_lt_from_child {α : Type} {probe : α → Ordering} :
    ∀ (i : Nat) (ks : List (List α)) (es : List α) (kid : List α) (r : Nat),
    ks.length = es.length + 1 → i ≤ es.length → (listAt? (ks) (i)) = some kid →
    AllLtFrom probe es i → r ≤ kid.length →
    AllLtFrom probe kid r → Ordered probe (weave ks es) →
    AllLtFrom probe (weave ks es)
      (i + ((ks.take i).map List.length).sum + r) := by
  intro i ks es kid r hlen hi hget hlt rle htlt hord
  intro j hj e hgetj
  let before := i + ((ks.take i).map List.length).sum
  by_cases hinside : j < before + kid.length
  · have hbefore_le : before ≤ j :=
      Nat.le_trans (Nat.le_add_right before r) hj
    let l := j - before
    have hjeq : j = before + l := (Nat.add_sub_of_le hbefore_le).symm
    have htmp : before + r ≤ before + l := by
      rw [← hjeq]
      exact hj
    have hrl : r ≤ l := (Nat.add_le_add_iff_left).mp htmp
    have hlt_kid : l < kid.length := by
      have htmp2 : before + l < before + kid.length := by
        rw [← hjeq]
        exact hinside
      exact (Nat.add_lt_add_iff_left).mp htmp2
    have hchild := weave_child_listAt? i ks es kid hlen hi hget l hlt_kid
    have hkid : listAt? kid l = some e := by
      rw [← hchild]
      rw [hjeq] at hgetj
      exact hgetj
    exact htlt l hrl e hkid
  · have hnotinside : before + kid.length ≤ j := Nat.le_of_not_lt hinside
    by_cases hlt_i : i < es.length
    · rcases listAt?_some_of_lt hlt_i with ⟨ei, hget_ei⟩
      have hlt_i_val : probe ei = .lt := hlt i (Nat.le_refl i) ei hget_ei
      have hweave_i := weave_entry_listAt? i ks es kid hlen hlt_i hget
      have hpivot : listAt? (weave ks es)
          (i + ((ks.take i).map List.length).sum + kid.length) = some ei := by
        rw [hweave_i, hget_ei]
      exact ordered_lt_tail hord hpivot hlt_i_val j hnotinside e hgetj
    · have heq : i = es.length := Nat.le_antisymm hi (Nat.le_of_not_lt hlt_i)
      have hdrop_ks : ks.drop i = kid :: ks.drop (i + 1) :=
        drop_eq_cons_of_listAt? hget
      have hdrop_tail : ks.drop (i + 1) = [] := by
        apply List.drop_of_length_le
        rw [hlen, ← heq]
        exact Nat.le_refl _
      have hes_drop : es.drop i = [] := by
        rw [heq]
        exact List.drop_length
      have hsplit := weave_take_drop i ks es hlen hi
      rw [hdrop_ks, hdrop_tail, hes_drop] at hsplit
      have hP_len : (weave (ks.take i) (es.take i)).length = before := by
        dsimp only [before]
        exact weave_take_length i ks es hlen hi
      have htotal : (weave ks es).length = before + kid.length := by
        rw [hsplit, List.length_append, hP_len]
        rw [show (weave [kid] ([] : List α)).length = kid.length from rfl]
      have hj_lt : j < (weave ks es).length := listAt?_some_lt hgetj
      have hle : (weave ks es).length ≤ j := by
        rw [htotal]
        exact hnotinside
      exact absurd hj_lt (Nat.not_lt.mpr hle)

private theorem find_spec {α : Type} (probe : α → Ordering) :
    ∀ (h : Nat) (n : Node α h) (low : Nat), Good h low n →
      Ordered probe (toList h n) →
      let res := find probe h n
      res.1 ≤ (toList h n).length ∧
      (res.2 = true → ∃ e, (listAt? ((toList h n)) (res.1)) = some e ∧ probe e = .eq) ∧
      (res.2 = false → AllGtBefore probe (toList h n) res.1 ∧
        AllLtFrom probe (toList h n) res.1)
  | 0, n, low, good, hord => by
      dsimp only
      rw [find.eq_1]
      let es := n.entries
      have hord_es : Ordered probe es := hord
      have hs := search_spec probe es es.length 0 es.length
        (Nat.zero_le _) (Nat.le_refl _)
        (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        hord_es (allGtBefore_zero probe es) (allLtFrom_length probe es)
      dsimp only at hs
      rcases hs with ⟨hs1, hs2, hs3, hs4⟩
      refine ⟨hs2, ?_, ?_⟩
      · intro htrue
        rcases hs3 htrue with ⟨_, e, he, hpe⟩
        exact ⟨e, he, hpe⟩
      · intro hfalse
        exact hs4 hfalse
  | h + 1, n, low, good, hord => by
      dsimp only
      let es := Inner.entries n
      let kids := Inner.kids n
      let ks := kids.map (toList h)
      have hlen_kids : kids.length = es.length + 1 := good_inner_kids_len good
      have hlen_ks : ks.length = es.length + 1 := by
        dsimp only [ks]
        rw [List.length_map]
        exact hlen_kids
      have hto : toList (h + 1) n = weave ks es := rfl
      have hord_weave : Ordered probe (weave ks es) := by
        rw [← hto]
        exact hord
      have hord_es : Ordered probe es :=
        ordered_weave_entries ks es hlen_ks hord_weave
      have hs := search_spec probe es es.length 0 es.length
        (Nat.zero_le _) (Nat.le_refl _)
        (by rw [Nat.sub_zero]; exact Nat.le_refl _)
        hord_es (allGtBefore_zero probe es) (allLtFrom_length probe es)
      dsimp only at hs
      cases hres : search probe es es.length 0 es.length with
      | mk idx found =>
          rw [hres] at hs
          dsimp only at hs
          rcases hs with ⟨hs_lo, hs_hi, hs_true, hs_false⟩
          have hidx_lt_kids : idx < kids.length := by
            rw [hlen_kids]
            exact Nat.lt_succ_of_le hs_hi
          rcases listAt?_some_of_lt hidx_lt_kids with ⟨kid, hget_kids⟩
          have hmem_kid : kid ∈ kids := listAt?_mem hget_kids
          have hgood_kid : Good h (least - 1) kid :=
            good_inner_kid good hmem_kid
          have htot_kid : total h kid = (toList h kid).length :=
            good_total hgood_kid
          have hget_ks : listAt? ks idx = some (toList h kid) := by
            dsimp only [ks]
            rw [listAt?_map, hget_kids]
            rfl
          have hord_kid : Ordered probe (toList h kid) := by
            have hmemList : toList h kid ∈ ks := listAt?_mem hget_ks
            exact ordered_weave_kid ks es hlen_ks hord_weave
              (toList h kid) hmemList
          have htake_ks : ks.take idx = (kids.take idx).map (toList h) := by
            dsimp only [ks]
            rw [← List.map_take]
          have hbefore_eq : idx + ((kids.take idx).map (total h)).sum =
              idx + ((ks.take idx).map List.length).sum := by
            congr 1
            rw [htake_ks, List.map_map]
            have hmap_eq : (kids.take idx).map (total h) =
                (kids.take idx).map (fun kid => (toList h kid).length) := by
              apply List.map_congr_left
              intro kid hk_take
              rcases mem_take_iff_listAt?.mp hk_take with ⟨_, _, hjk⟩
              have hmem : kid ∈ kids := listAt?_mem hjk
              exact good_total (good_inner_kid good hmem)
            change ((kids.take idx).map (total h)).sum =
              ((kids.take idx).map (fun kid => (toList h kid).length)).sum
            rw [hmap_eq]
          have hbefore_eq' : idx + (((Inner.kids n).take idx).map (total h)).sum =
              idx + ((ks.take idx).map List.length).sum := by
            simpa only [kids] using hbefore_eq
          rw [find.eq_2]
          dsimp only
          rw [hres]
          dsimp only
          rw [hget_kids]
          dsimp only
          by_cases hfound : found = true
          · rw [ite_eq_left hfound]
            dsimp only
            rcases hs_true hfound with ⟨hidx_lt_es, e, he, hpe⟩
            have hoff_eq : idx + ((ks.take idx).map List.length).sum +
                (toList h kid).length =
                idx + ((kids.take idx).map (total h)).sum + total h kid := by
              rw [hbefore_eq, htot_kid]
            have hweave_entry := weave_entry_listAt? idx ks es (toList h kid)
              hlen_ks (by exact hidx_lt_es) hget_ks
            have hglobal : (listAt? ((weave ks es)) (idx + (((Inner.kids n).take idx).map (total h)).sum + total h kid)) =
                some e := by
              rw [← hoff_eq, hweave_entry, he]
            have hrank_le : idx + (((Inner.kids n).take idx).map (total h)).sum +
                total h kid ≤ (toList (h + 1) n).length := by
              have hparen: (listAt? ((weave ks es)) (idx + (((Inner.kids n).take idx).map (total h)).sum + total h kid)) =
                  some e := hglobal
              have hlt := listAt?_some_lt hparen
              rw [hto]
              exact Nat.le_of_lt hlt
            refine ⟨hrank_le, ?_, ?_⟩
            · intro _
              rw [hto]
              exact ⟨e, hglobal, hpe⟩
            · intro hbad
              exact Bool.noConfusion hbad
          · rw [ite_eq_right hfound]
            dsimp only
            have hfound_false : found = false := by
              cases found with
              | false => rfl
              | true => exact absurd rfl hfound
            have hsplit_es := hs_false hfound_false
            have hrec := find_spec probe h kid (least - 1) hgood_kid hord_kid
            dsimp only at hrec
            cases hrec_res : find probe h kid with
            | mk rank inside =>
                rw [hrec_res] at hrec
                dsimp only at hrec
                rcases hrec with ⟨hrec_bound, hrec_true, hrec_false⟩
                dsimp only
                have hrec_lt_len : rank ≤ (toList h kid).length := hrec_bound
                have hrank_eq_before : idx + ((kids.take idx).map (total h)).sum + rank =
                    idx + ((ks.take idx).map List.length).sum + rank := by
                  rw [hbefore_eq]
                have hchild_bound_le : idx + ((ks.take idx).map List.length).sum +
                    (toList h kid).length ≤ (weave ks es).length := by
                  exact weave_child_end_le_length idx ks es (toList h kid)
                    hlen_ks hs_hi hget_ks
                have hbound : idx + (((Inner.kids n).take idx).map (total h)).sum + rank ≤
                    (toList (h + 1) n).length := by
                  rw [hto]
                  rw [hbefore_eq']
                  exact Nat.le_trans
                    (Nat.add_le_add_left hrec_lt_len
                      (idx + ((ks.take idx).map List.length).sum))
                    hchild_bound_le
                have hglobal_at : ∀ j, j < (toList h kid).length →
                    (listAt? ((weave ks es)) (idx + (((Inner.kids n).take idx).map (total h)).sum + j)) =
                      (listAt? ((toList h kid)) (j)) := by
                  intro j hj
                  rw [hbefore_eq']
                  exact weave_child_listAt? idx ks es (toList h kid)
                    hlen_ks hs_hi hget_ks j hj
                refine ⟨hbound, ?_, ?_⟩
                · intro hinside_true
                  rcases hrec_true hinside_true with ⟨e, he, hpe⟩
                  have hlen_rank : rank < (toList h kid).length :=
                    listAt?_some_lt he
                  refine ⟨e, ?_, hpe⟩
                  rw [hto]
                  rw [hglobal_at rank hlen_rank, he]
                · intro hinside_false
                  have hchild_split := hrec_false hinside_false
                  rcases hchild_split with ⟨hchild_gt, hchild_lt⟩
                  have hglobal_gt : AllGtBefore probe (weave ks es)
                      (idx + ((ks.take idx).map List.length).sum + rank) :=
                    weave_gt_before_child idx ks es (toList h kid) rank
                      hlen_ks hs_hi hget_ks hsplit_es.1 hrec_lt_len hchild_gt hord_weave
                  have hglobal_lt : AllLtFrom probe (weave ks es)
                      (idx + ((ks.take idx).map List.length).sum + rank) :=
                    weave_lt_from_child idx ks es (toList h kid) rank
                      hlen_ks hs_hi hget_ks hsplit_es.2 hrec_lt_len hchild_lt hord_weave
                  rw [hto, hbefore_eq']
                  exact ⟨hglobal_gt, hglobal_lt⟩

private theorem allGtBefore_take {α : Type} {probe : α → Ordering} {L : List α} {k : Nat}
    (h : AllGtBefore probe L k) :
    ∀ e ∈ L.take k, probe e = .gt := by
  induction L generalizing k with
  | nil =>
      intro e he
      simp only [List.take_nil] at he
      exact absurd he List.not_mem_nil
  | cons x xs ih =>
      cases k with
      | zero =>
          intro e he
          rw [List.take_zero] at he
          exact absurd he List.not_mem_nil
      | succ k =>
          intro e he
          rw [List.take_succ_cons] at he
          rcases List.mem_cons.mp he with rfl | hxs
          · exact h 0 (Nat.succ_pos k) _ listAt?_cons_zero
          · have hxs' : AllGtBefore probe xs k := by
              intro i hi e' hget
              exact h (i + 1) (Nat.succ_lt_succ hi) e'
                (by rw [listAt?_cons_succ]; exact hget)
            exact ih hxs' e hxs

private theorem allLtFrom_drop {α : Type} {probe : α → Ordering} {L : List α} {k : Nat}
    (h : AllLtFrom probe L k) :
    ∀ e ∈ L.drop k, probe e = .lt := by
  induction L generalizing k with
  | nil =>
      intro e he
      simp only [List.drop_nil] at he
      exact absurd he List.not_mem_nil
  | cons x xs ih =>
      cases k with
      | zero =>
          intro e he
          rcases List.mem_cons.mp he with rfl | hxs
          · exact h 0 (Nat.le_refl 0) _ listAt?_cons_zero
          · have hxs' : AllLtFrom probe xs 0 := by
              intro i hi e' hget
              exact h (i + 1) (Nat.zero_le (i + 1)) e'
                (by rw [listAt?_cons_succ]; exact hget)
            have hgoal : e ∈ xs.drop 0 := by
              rw [List.drop_zero]
              exact hxs
            exact ih hxs' e hgoal
      | succ k =>
          intro e he
          rw [List.drop_succ_cons] at he
          have hxs' : AllLtFrom probe xs k := by
            intro i hi e' hget
            exact h (i + 1) (Nat.succ_le_succ hi) e'
              (by rw [listAt?_cons_succ]; exact hget)
          exact ih hxs' e he

/-- A found rank names an entry equal to the key. -/
theorem find_found {α : Type} (probe : α → Ordering) (tree : Tree α) (rank : Nat)
    (good : tree.Good) (order : Ordered probe tree.list)
    (found : tree.find probe = (rank, true)) :
    ∃ e, Formal.Layout.listAt? tree.list rank = some e ∧ probe e = .eq := by
  cases tree with
  | empty =>
      change (0, false) = (rank, true) at found
      injection found with _ hbool
      exact Bool.noConfusion hbool
  | root h n =>
      have good' : Good h 1 n := good
      have order' : Ordered probe (toList h n) := order
      change find probe h n = (rank, true) at found
      have hs := find_spec probe h n 1 good' order'
      dsimp only at hs
      rw [found] at hs
      dsimp only at hs
      rcases hs with ⟨_, htrue, _⟩
      change ∃ e, (listAt? ((toList h n)) (rank)) = some e ∧ probe e = .eq
      exact htrue rfl

/-- Otherwise the rank is the place that keeps the order. -/
theorem find_absent {α : Type} (probe : α → Ordering) (tree : Tree α) (rank : Nat)
    (good : tree.Good) (order : Ordered probe tree.list)
    (absent : tree.find probe = (rank, false)) :
    rank ≤ tree.list.length ∧ (∀ e ∈ tree.list.take rank, probe e = .gt) ∧
      ∀ e ∈ tree.list.drop rank, probe e = .lt := by
  cases tree with
  | empty =>
      dsimp only [Tree.find, Tree.list] at absent ⊢
      injection absent with hrank _
      subst rank
      refine ⟨Nat.zero_le _, ?_, ?_⟩
      · intro e he
        simp at he
      · intro e he
        simp at he
  | root h n =>
      have good' : Good h 1 n := good
      have order' : Ordered probe (toList h n) := order
      have hs := find_spec probe h n 1 good' order'
      dsimp only at hs
      dsimp only [Tree.list] at ⊢
      change find probe h n = (rank, false) at absent
      rw [absent] at hs
      dsimp only at hs
      rcases hs with ⟨hbound, _, habs⟩
      have hsplit := habs rfl
      exact ⟨hbound, allGtBefore_take hsplit.1, allLtFrom_drop hsplit.2⟩

private theorem sum_map_add_one (xs : List Nat) :
    (xs.map (fun n => n + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem sum_map_ge {α : Type} (f : α → Nat) (xs : List α) (B : Nat)
    (all : ∀ x ∈ xs, B ≤ f x) :
    xs.length * B ≤ (xs.map f).sum := by
  induction xs with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil]
      exact Nat.le_refl 0
  | cons x rest ih =>
      have hx : B ≤ f x := all x (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ y ∈ rest, B ≤ f y := fun y hy =>
        all y (List.mem_cons.mpr (Or.inr hy))
      have ih' := ih hrest
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_mul, Nat.one_mul]
      have hc := Nat.add_le_add ih' hx
      rwa [Nat.add_comm (rest.map f).sum (f x)] at hc

private theorem good_bound {α : Type} : ∀ (h low : Nat) (n : Node α h),
    Good h low n → (low + 1) * 8 ^ h ≤ (toList h n).length + 1
  | 0, low, n, good => by
      rcases good with ⟨h1, _, _⟩
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.add_le_add_right h1 1
  | h + 1, low, n, good => by
      let es := Inner.entries n
      let kids := Inner.kids n
      have goodOrig : Good (h + 1) low n := good
      rcases good with ⟨hlow, _, hlenkids, _, hall⟩
      let ks := kids.map (toList h)
      let ls := kids.map (fun kid => (toList h kid).length)
      have hlen_ks : ks.length = es.length + 1 := by
        dsimp only [ks, kids, es]
        rw [List.length_map]
        exact hlenkids
      have hto : toList (h + 1) n = weave ks es := rfl
      have hw := weave_length ks es hlen_ks
      have hls : ks.map List.length = ls := by
        dsimp only [ks, ls]
        rw [List.map_map]
        rfl
      have hls_len : ls.length = kids.length := by
        dsimp only [ls]
        rw [List.length_map]
      have hvals : kids.map (fun kid => (toList h kid).length + 1) =
          ls.map (fun m => m + 1) := by
        dsimp only [ls]
        rw [List.map_map]
        rfl
      have hsum_eq : (toList (h + 1) n).length + 1 =
          (kids.map (fun kid => (toList h kid).length + 1)).sum := by
        rw [hto, hw, hls, hvals]
        have hadd := sum_map_add_one ls
        rw [hadd, hls_len, hlenkids]
        dsimp only [es, kids]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hkidB : ∀ kid ∈ kids, 8 * 8 ^ h ≤ (toList h kid).length + 1 := by
        intro kid hmem
        exact good_bound h (least - 1) kid (good_inner_kid goodOrig hmem)
      have hsum_ge := sum_map_ge (fun kid => (toList h kid).length + 1)
        kids (8 * 8 ^ h) hkidB
      have hcnt : low + 1 ≤ kids.length := by
        rw [show kids.length = es.length + 1 from hlenkids]
        exact Nat.add_le_add_right hlow 1
      have hpow : (low + 1) * 8 ^ (h + 1) = (low + 1) * (8 * 8 ^ h) := by
        rw [Nat.pow_succ, Nat.mul_comm (8 ^ h) 8]
      rw [hsum_eq, hpow]
      exact Nat.le_trans (Nat.mul_le_mul_right (8 * 8 ^ h) hcnt) hsum_ge

/-- The height bound that `fortis_tree_free` relies on. -/
theorem height_bound {α : Type} (h : Nat) (n : Node α (h + 1)) (good : Good (h + 1) 1 n) :
    2 * 8 ^ (h + 1) ≤ (toList (h + 1) n).length + 1 := by
  exact good_bound (h + 1) 1 n good

theorem levels_at_most_21 {α : Type} (h : Nat) (n : Node α h) (good : Good h 1 n)
    (small : (toList h n).length < 2 ^ 63) : h + 1 ≤ 21 := by
  by_cases hle : h + 1 ≤ 21
  · exact hle
  · exfalso
    have hb := good_bound h 1 n good
    have hle1 : 2 * 8 ^ h ≤ 2 ^ 63 :=
      Nat.le_trans hb (Nat.succ_le_of_lt small)
    have hge : 21 ≤ h := Nat.le_of_lt_succ (Nat.lt_of_not_le hle)
    have hpow : 8 ^ 21 ≤ 8 ^ h :=
      Nat.pow_le_pow_right (by decide : 0 < 8) hge
    have h81 : (8 : Nat) ^ 21 = 2 ^ 63 := by decide
    have h2pow : 2 ^ 63 ≤ 8 ^ h := by
      rwa [h81] at hpow
    have hpos : 0 < 8 ^ h := Nat.pow_pos (by decide : 0 < 8)
    have h8lt : 8 ^ h < 2 * 8 ^ h := by
      rw [Nat.two_mul]
      exact Nat.lt_add_of_pos_right hpos
    have hcontr : 2 ^ 63 < 2 * 8 ^ h := Nat.lt_of_le_of_lt h2pow h8lt
    exact absurd hcontr (Nat.not_lt.mpr hle1)

end Formal.Proofs.Tree
