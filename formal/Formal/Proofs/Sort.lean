import Formal.Spec.Sort

/-!
Proofs for `Formal.Sort`.

- Whatever a comparison answers, the machine asks only about places inside the
  list, swaps only blocks inside it and needs at most 64 waiting merges
  (`run_good`, `question_in_range`, `swap_in_range`, `pending_fits`).
- Whatever a comparison answers, the machine stops, and the list then holds the
  same items (`machine_sorts`, `sort_perm`).
- When the comparison is a strict order of keys, the result is sorted and equal
  items keep their order (`sort_sorted`, `sort_stable`).
-/

namespace Formal.Proofs.Sort

open Formal.Sort

/-! ## Items of a list -/

section Items
variable {α : Type}

theorem item_append_right : ∀ (xs ys : List α) (i : Nat),
    item (xs ++ ys) (xs.length + i) = item ys i
  | [], ys, i => by rw [List.length_nil, Nat.zero_add]; rfl
  | _ :: xs, ys, i => by
    rw [List.length_cons, Nat.add_right_comm]
    exact item_append_right xs ys i

theorem item_append_left : ∀ (xs ys : List α) {i : Nat}, i < xs.length →
    item (xs ++ ys) i = item xs i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, _ + 1, h => item_append_left xs ys (Nat.lt_of_succ_lt_succ h)

theorem item_exists : ∀ (xs : List α) {i : Nat}, i < xs.length →
    ∃ x, item xs i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, _ + 1, h => item_exists xs (Nat.lt_of_succ_lt_succ h)

theorem item_mem : ∀ {xs : List α} {i : Nat} {x : α},
    item xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; exact .head _
  | _ :: _, _ + 1, _, h => .tail _ (item_mem h)

theorem mem_take_item : ∀ {xs : List α} {j : Nat} {x : α}, x ∈ xs.take j →
    ∃ k, k < j ∧ item xs k = some x
  | [], j, _, h => by cases j <;> exact nomatch h
  | _ :: _, 0, _, h => nomatch h
  | _ :: _, _ + 1, _, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h =>
      obtain ⟨k, hk, e⟩ := mem_take_item h
      exact ⟨k + 1, Nat.succ_lt_succ hk, e⟩

theorem mem_drop_item : ∀ {xs : List α} {j : Nat} {x : α}, x ∈ xs.drop j →
    ∃ k, j ≤ k ∧ item xs k = some x
  | [], j, _, h => by cases j <;> exact nomatch h
  | _ :: xs, 0, _, h => by
    cases h with
    | head => exact ⟨0, Nat.le_refl _, rfl⟩
    | tail _ h =>
      obtain ⟨k, _, e⟩ := mem_drop_item (j := 0) (xs := xs) h
      exact ⟨k + 1, Nat.zero_le _, e⟩
  | _ :: xs, j + 1, _, h => by
    obtain ⟨k, hk, e⟩ := mem_drop_item (xs := xs) (j := j) h
    exact ⟨k + 1, Nat.succ_le_succ hk, e⟩

theorem pairwise_item {r : α → α → Prop} : ∀ {xs : List α}, xs.Pairwise r →
    ∀ {i j : Nat} {x y : α}, i < j → item xs i = some x → item xs j = some y →
      r x y
  | [], _, _, _, _, _, _, h, _ => nomatch h
  | _ :: _, _, _, 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, .cons hx _, 0, _ + 1, _, _, _, h1, h2 => by
    cases h1; exact hx _ (item_mem h2)
  | _ :: _, .cons _ hs, _ + 1, _ + 1, _, _, h, h1, h2 =>
    pairwise_item hs (Nat.lt_of_succ_lt_succ h) h1 h2

end Items

/-! ## The search -/

theorem search_bounds (f : Nat → Bool) : ∀ (n lo hi : Nat), hi - lo ≤ n →
    lo ≤ hi → lo ≤ search f lo hi ∧ search f lo hi ≤ hi := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn h
    have e := Nat.le_antisymm h (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn))
    rw [search, ite_eq_right (e ▸ Nat.lt_irrefl _)]
    exact ⟨Nat.le_refl _, h⟩
  | succ n ih =>
    intro lo hi hn h
    rw [search]
    by_cases hl : lo < hi
    · rw [ite_eq_left hl]
      have h1 := le_middle lo hi
      have h2 := middle_lt hl
      by_cases hf : f (middle lo hi) = true
      · rw [ite_eq_left hf]
        have := ih (middle lo hi + 1) hi
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (Nat.sub_lt_sub_left hl (Nat.lt_succ_of_le h1)) hn)) h2
        exact ⟨Nat.le_trans h1 (Nat.le_trans (Nat.le_succ _) this.1), this.2⟩
      · rw [ite_eq_right hf]
        have := ih lo (middle lo hi)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (Nat.sub_lt_sub_right h1 h2) hn)) h1
        exact ⟨this.1, Nat.le_trans this.2 (Nat.le_of_lt h2)⟩
    · rw [ite_eq_right hl]
      exact ⟨Nat.le_refl _, h⟩

theorem search_le (f : Nat → Bool) (n : Nat) : search f 0 n ≤ n :=
  (search_bounds f n 0 n (Nat.le_refl _) (Nat.zero_le _)).2

/-- When `f` holds on a prefix, the search finds the end of that prefix. -/
theorem search_spec (f : Nat → Bool) : ∀ (n lo hi : Nat), hi - lo ≤ n →
    (∀ i j, i ≤ j → j < hi → f j = true → f i = true) →
      (∀ k, lo ≤ k → k < search f lo hi → f k = true) ∧
        (∀ k, search f lo hi ≤ k → k < hi → f k = false) := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn _
    have e := Nat.not_lt_of_le (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn))
    rw [search, ite_eq_right e]
    exact ⟨fun k h1 h2 => absurd h2 (Nat.not_lt_of_le h1),
      fun k h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) e⟩
  | succ n ih =>
    intro lo hi hn hm
    rw [search]
    by_cases hl : lo < hi
    · rw [ite_eq_left hl]
      have h1 := le_middle lo hi
      have h2 := middle_lt hl
      by_cases hf : f (middle lo hi) = true
      · rw [ite_eq_left hf]
        have := ih (middle lo hi + 1) hi
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (Nat.sub_lt_sub_left hl (Nat.lt_succ_of_le h1)) hn)) hm
        refine ⟨fun k _ hk => ?_, this.2⟩
        by_cases hkm : k ≤ middle lo hi
        · exact hm k _ hkm h2 hf
        · exact this.1 k (Nat.lt_of_not_le hkm) hk
      · rw [ite_eq_right hf]
        have := ih lo (middle lo hi)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (Nat.sub_lt_sub_right h1 h2) hn))
          (fun i j hij hj => hm i j hij (Nat.lt_trans hj h2))
        refine ⟨this.1, fun k hk hk2 => ?_⟩
        by_cases hkm : k < middle lo hi
        · exact this.2 k hk hkm
        · cases hfk : f k with
          | false => rfl
          | true => exact absurd (hm _ k (Nat.le_of_not_lt hkm) hk2 hfk) hf
    · rw [ite_eq_right hl]
      exact ⟨fun k h3 h4 => absurd h4 (Nat.not_lt_of_le h3),
        fun k h3 h4 => absurd (Nat.lt_of_le_of_lt h3 h4) hl⟩

theorem middle_shift (c lo hi : Nat) :
    middle (c + lo) (c + hi) = c + middle lo hi := by
  simp only [middle, Nat.add_sub_add_left, Nat.add_assoc]

theorem search_shift (f : Nat → Bool) (c : Nat) : ∀ (n lo hi : Nat),
    hi - lo ≤ n →
      search f (c + lo) (c + hi) = c + search (fun k => f (c + k)) lo hi := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn
    have e := Nat.not_lt_of_le (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn))
    rw [search, search.eq_1 (fun k => f (c + k)), ite_eq_right e,
      ite_eq_right fun h => e (Nat.lt_of_add_lt_add_left h)]
  | succ n ih =>
    intro lo hi hn
    rw [search, search.eq_1 (fun k => f (c + k))]
    by_cases hl : lo < hi
    · have h1 := le_middle lo hi
      have h2 := middle_lt hl
      rw [ite_eq_left hl, ite_eq_left (Nat.add_lt_add_left hl c), middle_shift]
      by_cases hf : f (c + middle lo hi) = true
      · rw [ite_eq_left hf, ite_eq_left hf, Nat.add_assoc]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left hl (Nat.lt_succ_of_le h1)) hn))
      · rw [ite_eq_right hf, ite_eq_right hf]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_right h1 h2) hn))
    · rw [ite_eq_right hl,
        ite_eq_right fun h => hl (Nat.lt_of_add_lt_add_left h)]

/-! ## Merging keeps the items -/

section Merge
variable {α : Type} (before : α → α → Bool)

theorem halves_perm {l1 l2 r1 r2 a b : List α} (ha : a.Perm (l1 ++ r1))
    (hb : b.Perm (l2 ++ r2)) :
    (a ++ b).Perm ((l1 ++ l2) ++ (r1 ++ r2)) := by
  refine (ha.append hb).trans ?_
  rw [List.append_assoc, List.append_assoc, ← List.append_assoc r1,
    ← List.append_assoc l2]
  exact (List.perm_append_comm.append_right _).append_left _

omit before in
theorem add_comm_lt {a b c d : Nat} (h : a + b < c + d) : b + a < d + c :=
  Nat.add_comm a b ▸ Nat.add_comm c d ▸ h

/-- Proves a property of `merge` from its four outcomes. `ends` is the answer
about the ends of the runs, `cut` describes the cut of a longer run. -/
theorem merge_cases {motive : List α → List α → List α → Prop}
    (join : ∀ l r, asks before (item r 0) (item l (l.length - 1)) = false →
      motive l r (l ++ r))
    (swap : ∀ x y, before y x = true → motive [x] [y] [y, x])
    (right : ∀ l r i j, i < l.length →
      j = search (fun k => asks before (item r k) (item l i)) 0 r.length →
      motive (l.take i) (r.take j) (merge before (l.take i) (r.take j)) →
      motive (l.drop i) (r.drop j) (merge before (l.drop i) (r.drop j)) →
      motive l r (merge before (l.take i) (r.take j) ++
        merge before (l.drop i) (r.drop j)))
    (left : ∀ l r i j, j < r.length →
      i = search (fun k => !asks before (item r j) (item l k)) 0 l.length →
      motive (l.take i) (r.take j) (merge before (l.take i) (r.take j)) →
      motive (l.drop i) (r.drop j) (merge before (l.drop i) (r.drop j)) →
      motive l r (merge before (l.take i) (r.take j) ++
        merge before (l.drop i) (r.drop j))) :
    ∀ (n : Nat) (l r : List α), l.length + r.length ≤ n →
      motive l r (merge before l r) := by
  intro n
  induction n with
  | zero =>
    intro l r hn
    have e : asks before (item r 0) (item l (l.length - 1)) ≠ true := fun h =>
      Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (asks_true h).1
        (Nat.le_trans (Nat.le_add_left _ _) hn))
    rw [merge, dite_eq_right e]
    exact join l r (Bool.eq_false_iff.mpr e)
  | succ n ih =>
    intro l r hn
    rw [merge]
    by_cases h : asks before (item r 0) (item l (l.length - 1)) = true
    · rw [dite_eq_left h]
      have hr := (asks_true h).1
      have hl := Nat.zero_lt_of_lt (asks_true h).2
      have small : ∀ {a b : List α},
          a.length + b.length < l.length + r.length →
            motive a b (merge before a b) := fun hab =>
        ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hn))
      by_cases h1 : l.length = 1 ∧ r.length = 1
      · rw [dite_eq_left h1]
        match l, r, h1 with
        | [x], [y], _ => exact swap x y h
      · rw [dite_eq_right h1]
        by_cases h2 : r.length < l.length
        · rw [dite_eq_left h2]
          have h3 := half_pos (Nat.lt_of_le_of_lt hr h2)
          have h4 := halves_lt (l := l) (r := r)
            (j := search (fun k => asks before (item r k)
              (item l (l.length / 2))) 0 r.length) h3 (half_lt hl)
          exact right l r _ _ (half_lt hl) rfl (small h4.1) (small h4.2)
        · rw [dite_eq_right h2]
          have h3 := half_pos (right_two hl hr h1 h2)
          have h4 := halves_lt (l := r) (r := l)
            (j := search (fun k => !asks before (item r (r.length / 2))
              (item l k)) 0 l.length) h3 (half_lt hr)
          exact left l r _ _ (half_lt hr) rfl (small (add_comm_lt h4.1))
            (small (add_comm_lt h4.2))
    · rw [dite_eq_right h]
      exact join l r (Bool.eq_false_iff.mpr h)

theorem merge_perm (l r : List α) : (merge before l r).Perm (l ++ r) := by
  refine merge_cases before (motive := fun l r m => m.Perm (l ++ r))
    (fun _ _ _ => .refl _) (fun x y _ => .swap x y []) ?_ ?_ _ l r
    (Nat.le_refl _)
  · intro l r i j _ _ h1 h2
    have := halves_perm h1 h2
    rwa [List.take_append_drop, List.take_append_drop] at this
  · intro l r i j _ _ h1 h2
    have := halves_perm h1 h2
    rwa [List.take_append_drop, List.take_append_drop] at this

theorem merge_length (l r : List α) :
    (merge before l r).length = l.length + r.length := by
  rw [(merge_perm before l r).length_eq, List.length_append]

theorem pass_split (width : Nat) (xs : List α) : xs =
    (xs.take width ++ (xs.drop width).take width) ++
      xs.drop (width + width) := by
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

/-- Proves a property of `mergePass` from one merge and the rest of the list. -/
theorem mergePass_cases {motive : List α → List α → Prop} (width : Nat)
    (hw : 0 < width) (short : ∀ xs, xs.length ≤ width → motive xs xs)
    (step : ∀ xs, width < xs.length →
      motive (xs.drop (width + width))
        (mergePass before width (xs.drop (width + width))) →
      motive xs (merge before (xs.take width) ((xs.drop width).take width) ++
        mergePass before width (xs.drop (width + width)))) :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n →
      motive xs (mergePass before width xs) := by
  have hw0 : width ≠ 0 := Nat.ne_of_gt hw
  intro n
  induction n with
  | zero =>
    intro xs hn
    have h := Nat.le_trans hn (Nat.zero_le width)
    rw [mergePass, dite_eq_left (Or.inl h)]
    exact short xs h
  | succ n ih =>
    intro xs hn
    rw [mergePass]
    by_cases h : xs.length ≤ width
    · rw [dite_eq_left (Or.inl h)]
      exact short xs h
    · rw [dite_eq_right fun e => e.elim h hw0]
      have h1 := Nat.lt_of_not_le h
      refine step xs h1 (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ?_ hn)))
      rw [List.length_drop]
      exact Nat.sub_lt (Nat.zero_lt_of_lt h1) (Nat.add_pos_left hw _)

theorem mergePass_perm {width : Nat} (hw : 0 < width) (xs : List α) :
    (mergePass before width xs).Perm xs := by
  refine mergePass_cases before (motive := fun xs ys => ys.Perm xs) width hw
    (fun _ _ => .refl _) (fun xs _ ih => ?_) _ xs (Nat.le_refl _)
  have := (merge_perm before (xs.take width)
    ((xs.drop width).take width)).append ih
  rwa [← pass_split] at this

/-- Proves a property of `mergeFrom` that every pass keeps. -/
theorem mergeFrom_cases {motive : Nat → List α → List α → Prop} (len : Nat)
    (stop : ∀ width xs, 0 < width → len ≤ width → motive width xs xs)
    (step : ∀ width xs ys, 0 < width → width < len →
      motive (width + width) (mergePass before width xs) ys →
      motive width xs ys) :
    ∀ (n width : Nat), len - width ≤ n → 0 < width → ∀ xs,
      motive width xs (mergeFrom before len width xs) := by
  intro n
  induction n with
  | zero =>
    intro width hn hw xs
    have h := Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn)
    rw [mergeFrom, dite_eq_left (Or.inl h)]
    exact stop width xs hw h
  | succ n ih =>
    intro width hn hw xs
    rw [mergeFrom]
    by_cases h : len ≤ width
    · rw [dite_eq_left (Or.inl h)]
      exact stop width xs hw h
    · rw [dite_eq_right fun e => e.elim h (Nat.ne_of_gt hw)]
      have h1 := Nat.lt_of_not_le h
      refine step width xs _ hw h1 (ih _ (Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le ?_ hn)) (Nat.add_pos_left hw _) _)
      exact Nat.sub_lt_sub_left h1 (Nat.lt_add_of_pos_left hw)

/-- The sorted list holds the same items, whatever the comparison answers. -/
theorem sort_perm (xs : List α) : (sort before xs).Perm xs :=
  mergeFrom_cases before (motive := fun _ xs ys => ys.Perm xs) xs.length
    (fun _ _ _ _ => .refl _)
    (fun _ xs _ hw _ ih => ih.trans (mergePass_perm before hw xs))
    _ 1 (Nat.le_refl _) (by decide) xs

end Merge

/-! ## Order and stability -/

section Order
variable {α : Type} {before : α → α → Bool}

/-- What a comparison of keys gives: no two items go before each other, and
"does not go before" is transitive. -/
structure Strict (before : α → α → Bool) : Prop where
  asymm : ∀ {x y}, before x y = true → before y x = false
  trans : ∀ {x y z}, before x y = false → before y z = false →
    before x z = false

/-- `x` may stand to the left of `y`. -/
def Le (before : α → α → Bool) (x y : α) : Prop := before y x = false

def Sorted (before : α → α → Bool) (xs : List α) : Prop :=
  xs.Pairwise (Le before)

/-- The items whose keys are equal to the key of `c`. -/
def same (before : α → α → Bool) (c x : α) : Bool :=
  !before c x && !before x c

theorem le_trans' (hs : Strict before) {x y z : α} (h1 : Le before x y)
    (h2 : Le before y z) : Le before x z := hs.trans h2 h1

theorem le_refl' (hs : Strict before) (x : α) : Le before x x := by
  cases h : before x x with
  | false => exact h
  | true => exact hs.asymm h

theorem lt_of_lt_of_le' (hs : Strict before) {x y z : α}
    (h1 : before x y = true) (h2 : Le before y z) : before x z = true := by
  cases h : before x z with
  | true => rfl
  | false => exact absurd (hs.trans h h2) (by rw [h1]; exact Bool.noConfusion)

theorem lt_of_le_of_lt' (hs : Strict before) {x y z : α}
    (h1 : Le before x y) (h2 : before y z = true) : before x z = true := by
  cases h : before x z with
  | true => rfl
  | false => exact absurd (hs.trans h1 h) (by rw [h2]; exact Bool.noConfusion)

theorem not_same_of_lt (hs : Strict before) {c x y : α}
    (h : before x y = true) (hx : same before c x = true) :
    same before c y = false := by
  simp only [same, Bool.and_eq_true, Bool.not_eq_true'] at hx
  have := lt_of_le_of_lt' hs (x := c) hx.2 h
  simp only [same, this, Bool.not_true, Bool.false_and]

/-- What the cut of a merge guarantees: nothing in the left half goes after the
right half, and an item that changes sides goes strictly before the items it
passes. -/
structure Cut (before : α → α → Bool) (l1 l2 r1 r2 : List α) : Prop where
  low : ∀ x, x ∈ l1 ++ r1 → ∀ y, y ∈ l2 ++ r2 → Le before x y
  pass : ∀ x, x ∈ r1 → ∀ y, y ∈ l2 → before x y = true

theorem asks_items {o1 o2 : Option α} {x y : α} (h1 : o1 = some x)
    (h2 : o2 = some y) : asks before o1 o2 = before x y := by
  rw [h1, h2]; rfl

theorem cut_right (hs : Strict before) {l r : List α} (hl : Sorted before l)
    (hr : Sorted before r) {i j : Nat} (hi : i < l.length)
    (hj : j = search (fun k => asks before (item r k) (item l i)) 0 r.length) :
    Cut before (l.take i) (l.drop i) (r.take j) (r.drop j) := by
  obtain ⟨p, hp⟩ := item_exists l hi
  have hjr : j ≤ r.length := hj ▸ search_le _ _
  have spec := search_spec (fun k => asks before (item r k) (item l i))
    r.length 0 r.length (Nat.le_refl _) (by
      intro a b hab hb hfb
      obtain ⟨y, hy⟩ := item_exists r hb
      obtain ⟨x, hx⟩ := item_exists r (Nat.lt_of_le_of_lt hab hb)
      rw [asks_items hy hp] at hfb
      rw [asks_items hx hp]
      rcases Nat.lt_or_eq_of_le hab with h | h
      · exact lt_of_le_of_lt' hs (pairwise_item hr h hx hy) hfb
      · subst h; rw [hx] at hy; cases hy; exact hfb)
  rw [← hj] at spec
  have hr1 : ∀ x, x ∈ r.take j → before x p = true := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_take_item hx
    have := spec.1 k (Nat.zero_le _) hk
    rwa [asks_items e hp] at this
  have hr2 : ∀ x, x ∈ r.drop j → Le before p x := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_drop_item hx
    have := spec.2 k hk (item_lt e)
    rwa [asks_items e hp] at this
  have hl1 : ∀ x, x ∈ l.take i → Le before x p := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_take_item hx
    exact pairwise_item hl hk e hp
  have hl2 : ∀ x, x ∈ l.drop i → Le before p x := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_drop_item hx
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact pairwise_item hl h hp e
    · subst h; rw [hp] at e; cases e; exact le_refl' hs p
  refine ⟨fun x hx y hy => le_trans' hs (y := p) ?_ ?_, fun x hx y hy =>
    lt_of_lt_of_le' hs (hr1 x hx) (hl2 y hy)⟩
  · exact (List.mem_append.mp hx).elim (hl1 x) fun h => hs.asymm (hr1 x h)
  · exact (List.mem_append.mp hy).elim (hl2 y) (hr2 y)

theorem cut_left (hs : Strict before) {l r : List α} (hl : Sorted before l)
    (hr : Sorted before r) {i j : Nat} (hj : j < r.length)
    (hi : i = search (fun k => !asks before (item r j) (item l k)) 0
      l.length) :
    Cut before (l.take i) (l.drop i) (r.take j) (r.drop j) := by
  obtain ⟨p, hp⟩ := item_exists r hj
  have spec := search_spec (fun k => !asks before (item r j) (item l k))
    l.length 0 l.length (Nat.le_refl _) (by
      intro a b hab hb hfb
      obtain ⟨y, hy⟩ := item_exists l hb
      obtain ⟨x, hx⟩ := item_exists l (Nat.lt_of_le_of_lt hab hb)
      rw [asks_items hp hy, Bool.not_eq_true'] at hfb
      rw [asks_items hp hx, Bool.not_eq_true']
      rcases Nat.lt_or_eq_of_le hab with h | h
      · exact hs.trans hfb (pairwise_item hl h hx hy)
      · subst h; rw [hx] at hy; cases hy; exact hfb)
  rw [← hi] at spec
  have hl1 : ∀ x, x ∈ l.take i → Le before x p := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_take_item hx
    have := spec.1 k (Nat.zero_le _) hk
    rwa [asks_items hp e, Bool.not_eq_true'] at this
  have hl2 : ∀ x, x ∈ l.drop i → before p x = true := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_drop_item hx
    have := spec.2 k hk (item_lt e)
    rwa [asks_items hp e, Bool.not_eq_false'] at this
  have hr1 : ∀ x, x ∈ r.take j → Le before x p := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_take_item hx
    exact pairwise_item hr hk e hp
  have hr2 : ∀ x, x ∈ r.drop j → Le before p x := fun x hx => by
    obtain ⟨k, hk, e⟩ := mem_drop_item hx
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact pairwise_item hr h hp e
    · subst h; rw [hp] at e; cases e; exact le_refl' hs p
  refine ⟨fun x hx y hy => le_trans' hs (y := p) ?_ ?_, fun x hx y hy =>
    lt_of_le_of_lt' hs (hr1 x hx) (hl2 y hy)⟩
  · exact (List.mem_append.mp hx).elim (hl1 x) (hr1 x)
  · exact (List.mem_append.mp hy).elim (fun h => hs.asymm (hl2 y h)) (hr2 y)

theorem filter_swap (p : α → Bool) (xs ys : List α)
    (h : ∀ x, x ∈ xs → ∀ y, y ∈ ys → p x = true → p y = false) :
    xs.filter p ++ ys.filter p = ys.filter p ++ xs.filter p := by
  cases hx : xs.filter p with
  | nil => rw [List.nil_append, List.append_nil]
  | cons x _ =>
    cases hy : ys.filter p with
    | nil => rw [List.nil_append, List.append_nil]
    | cons y _ =>
      have h1 := List.mem_filter.mp (hx ▸ List.Mem.head _ : x ∈ xs.filter p)
      have h2 := List.mem_filter.mp (hy ▸ List.Mem.head _ : y ∈ ys.filter p)
      exact absurd h2.2 (by rw [h x h1.1 y h2.1 h1.2]; exact Bool.noConfusion)

/-- A merge of sorted runs is sorted and keeps equal items in their order. -/
theorem merge_good (hs : Strict before) (l r : List α) :
    Sorted before l → Sorted before r →
      Sorted before (merge before l r) ∧
        ∀ c, (merge before l r).filter (same before c) =
          (l ++ r).filter (same before c) := by
  have step : ∀ (l r : List α) (i j : Nat),
      (Sorted before l → Sorted before r →
        Cut before (l.take i) (l.drop i) (r.take j) (r.drop j)) →
      (Sorted before (l.take i) → Sorted before (r.take j) →
        Sorted before (merge before (l.take i) (r.take j)) ∧
          ∀ c, (merge before (l.take i) (r.take j)).filter (same before c) =
            (l.take i ++ r.take j).filter (same before c)) →
      (Sorted before (l.drop i) → Sorted before (r.drop j) →
        Sorted before (merge before (l.drop i) (r.drop j)) ∧
          ∀ c, (merge before (l.drop i) (r.drop j)).filter (same before c) =
            (l.drop i ++ r.drop j).filter (same before c)) →
      Sorted before l → Sorted before r →
        Sorted before (merge before (l.take i) (r.take j) ++
          merge before (l.drop i) (r.drop j)) ∧
        ∀ c, (merge before (l.take i) (r.take j) ++
          merge before (l.drop i) (r.drop j)).filter (same before c) =
            (l ++ r).filter (same before c) := by
    intro l r i j hcut h1 h2 hl hr
    have cut := hcut hl hr
    have g1 := h1 (hl.sublist (List.take_sublist _ _))
      (hr.sublist (List.take_sublist _ _))
    have g2 := h2 (hl.sublist (List.drop_sublist _ _))
      (hr.sublist (List.drop_sublist _ _))
    refine ⟨List.pairwise_append.mpr ⟨g1.1, g2.1, fun x hx y hy =>
      cut.low x ((merge_perm before _ _).mem_iff.mp hx) y
        ((merge_perm before _ _).mem_iff.mp hy)⟩, fun c => ?_⟩
    have e : l ++ r = (l.take i ++ l.drop i) ++ (r.take j ++ r.drop j) := by
      rw [List.take_append_drop, List.take_append_drop]
    have sw := filter_swap (same before c) (r.take j) (l.drop i)
      fun x hx y hy hsame => not_same_of_lt hs (cut.pass x hx y hy) hsame
    rw [e]
    simp only [List.filter_append, g1.2 c, g2.2 c, List.append_assoc]
    rw [← List.append_assoc (List.filter _ (r.take j)), sw, List.append_assoc]
  refine merge_cases before (motive := fun l r m =>
    Sorted before l → Sorted before r → Sorted before m ∧
      ∀ c, m.filter (same before c) = (l ++ r).filter (same before c))
    ?_ ?_ ?_ ?_ _ l r (Nat.le_refl _)
  · intro l r h hl hr
    refine ⟨List.pairwise_append.mpr ⟨hl, hr, fun x hx y hy => ?_⟩,
      fun _ => rfl⟩
    obtain ⟨a, ha, ea⟩ := mem_take_item (j := l.length)
      (by rw [List.take_length]; exact hx)
    obtain ⟨b, _, eb⟩ := mem_drop_item (j := 0) (xs := r) hy
    have hlast : l.length - 1 < l.length :=
      Nat.sub_lt (Nat.zero_lt_of_lt ha) (by decide)
    obtain ⟨u, hu⟩ := item_exists l hlast
    obtain ⟨v, hv⟩ := item_exists r (Nat.zero_lt_of_lt (item_lt eb))
    rw [asks_items hv hu] at h
    have h1 : Le before x u := by
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ha) with g | g
      · exact pairwise_item hl g ea hu
      · subst g; rw [hu] at ea; cases ea; exact le_refl' hs _
    have h2 : Le before v y := by
      cases b with
      | zero =>
        rw [hv] at eb; cases eb; exact le_refl' hs _
      | succ b => exact pairwise_item hr (Nat.succ_pos b) hv eb
    exact le_trans' hs h1 (le_trans' hs h h2)
  · intro x y h _ _
    refine ⟨.cons (fun z hz => ?_) (.cons (fun _ hz => nomatch hz) .nil),
      fun c => ?_⟩
    · cases hz with
      | head => exact hs.asymm h
      | tail _ hz => exact nomatch hz
    · change ([y] ++ [x]).filter _ = _
      rw [List.filter_append, List.filter_append]
      exact filter_swap (same before c) [y] [x] fun a ha b hb hsame => by
        cases ha with
        | head =>
          cases hb with
          | head => exact not_same_of_lt hs h hsame
          | tail _ hb => exact nomatch hb
        | tail _ ha => exact nomatch ha
  · intro l r i j hi hj h1 h2
    exact step l r i j (fun hl hr => cut_right hs hl hr hi hj) h1 h2
  · intro l r i j hj hi h1 h2
    exact step l r i j (fun hl hr => cut_left hs hl hr hj hi) h1 h2

/-- Sorted runs of `width` items; the last one may be shorter. -/
inductive Runs (before : α → α → Bool) (width : Nat) : List α → Prop
  | last {xs} : xs.length ≤ width → Sorted before xs → Runs before width xs
  | more {run rest} : run.length = width → Sorted before run →
      Runs before width rest → Runs before width (run ++ rest)

theorem runs_one : ∀ xs : List α, Runs before 1 xs
  | [] => .last (Nat.zero_le _) .nil
  | x :: xs => .more (run := [x]) rfl
      (.cons (fun _ h => nomatch h) .nil) (runs_one xs)

theorem runs_first {width : Nat} {xs : List α} (h : Runs before width xs) :
    Sorted before (xs.take width) ∧ Runs before width (xs.drop width) := by
  cases h with
  | last hl hs =>
    rw [List.take_of_length_le hl, List.drop_of_length_le hl]
    exact ⟨hs, .last (Nat.zero_le _) .nil⟩
  | more hl hs hr =>
    rw [List.take_left' hl, List.drop_left' hl]
    exact ⟨hs, hr⟩

theorem runs_sorted {width : Nat} {xs : List α} (h : Runs before width xs)
    (hl : xs.length ≤ width) : Sorted before xs := by
  have := (runs_first h).1
  rwa [List.take_of_length_le hl] at this

theorem mergePass_good (hs : Strict before) {width : Nat} (hw : 0 < width)
    (xs : List α) (h : Runs before width xs) :
    Runs before (width + width) (mergePass before width xs) ∧
      ∀ c, (mergePass before width xs).filter (same before c) =
        xs.filter (same before c) := by
  revert h
  refine mergePass_cases before (motive := fun xs ys => Runs before width xs →
    Runs before (width + width) ys ∧
      ∀ c, ys.filter (same before c) = xs.filter (same before c))
    width hw (fun xs hx h => ?_) (fun xs hx ih h => ?_) _ xs (Nat.le_refl _)
  · exact ⟨.last (Nat.le_trans hx (Nat.le_add_left _ _)) (runs_sorted h hx),
      fun _ => rfl⟩
  · have f1 := runs_first h
    have f2 := runs_first f1.2
    have good := merge_good hs _ _ f1.1 f2.1
    have h3 := f2.2
    rw [List.drop_drop] at h3
    have rest := ih h3
    refine ⟨?_, fun c => ?_⟩
    · have l1 : (xs.take width).length = width := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hx)]
      by_cases h4 : width ≤ (xs.drop width).length
      · refine .more ?_ good.1 rest.1
        rw [merge_length, l1, List.length_take, Nat.min_eq_left h4]
      · have h5 := Nat.le_of_lt (Nat.lt_of_not_le h4)
        have e : xs.drop (width + width) = [] := by
          rw [← List.drop_drop, List.drop_of_length_le h5]
        have e2 : mergePass before width ([] : List α) = [] := by
          rw [mergePass]
          exact dite_eq_left (Or.inl (Nat.zero_le width))
        rw [e, e2, List.append_nil]
        refine .last ?_ good.1
        rw [merge_length, l1]
        refine Nat.add_le_add_left ?_ _
        rw [List.length_take]
        exact Nat.min_le_left _ _
    · conv => rhs; rw [pass_split width xs]
      rw [List.filter_append, List.filter_append _ (xs.drop _), good.2 c,
        rest.2 c]

theorem sort_good (hs : Strict before) (xs : List α) :
    Sorted before (sort before xs) ∧
      ∀ c, (sort before xs).filter (same before c) =
        xs.filter (same before c) :=
  mergeFrom_cases before (motive := fun width ys zs => ys.length = xs.length →
      Runs before width ys → Sorted before zs ∧
        ∀ c, zs.filter (same before c) = ys.filter (same before c)) xs.length
    (fun _ _ _ hw hy h => ⟨runs_sorted h (hy ▸ hw), fun _ => rfl⟩)
    (fun _ ys _ hw _ ih hy h => by
      have good := mergePass_good hs hw ys h
      have := ih ((mergePass_perm before hw ys).length_eq.trans hy) good.1
      exact ⟨this.1, fun c => (this.2 c).trans (good.2 c)⟩)
    _ 1 (Nat.le_refl _) (by decide) xs rfl (runs_one xs)

/-- The result is sorted. -/
theorem sort_sorted (hs : Strict before) (xs : List α) :
    Sorted before (sort before xs) := (sort_good hs xs).1

/-- Items with equal keys keep their order. -/
theorem sort_stable (hs : Strict before) (xs : List α) (c : α) :
    (sort before xs).filter (same before c) = xs.filter (same before c) :=
  (sort_good hs xs).2 c

theorem ascending_strict (key : α → Int) : Strict (ascending key) where
  asymm h := decide_eq_false (Int.not_lt_of_ge
    (Int.le_of_lt (of_decide_eq_true h)))
  trans h1 h2 := decide_eq_false (Int.not_lt_of_ge (Int.le_trans
    (Int.le_of_not_gt (of_decide_eq_false h2))
    (Int.le_of_not_gt (of_decide_eq_false h1))))

theorem descending_strict (key : α → Int) : Strict (descending key) where
  asymm h := decide_eq_false (Int.not_lt_of_ge
    (Int.le_of_lt (of_decide_eq_true h)))
  trans h1 h2 := decide_eq_false (Int.not_lt_of_ge (Int.le_trans
    (Int.le_of_not_gt (of_decide_eq_false h1))
    (Int.le_of_not_gt (of_decide_eq_false h2))))

end Order

/-! ## The machine computes `sort` -/

section Machine
variable {α : Type} (before : α → α → Bool)

/-- The machine goes from one state to another in some number of turns. -/
inductive Steps : Config α → Config α → Prop
  | refl (c) : Steps c c
  | turn {c d} : Steps (tick before c) d → Steps c d

variable {before}

theorem Steps.trans {a b c : Config α} (h1 : Steps before a b)
    (h2 : Steps before b c) : Steps before a c := by
  induction h1 with
  | refl => exact h2
  | turn _ ih => exact .turn (ih h2)

theorem Steps.one (c : Config α) : Steps before c (tick before c) :=
  .turn (.refl _)

theorem rotate_blocks (a b c d : List α) :
    rotate ⟨a.length, a.length + b.length, a.length + b.length + c.length⟩
      (a ++ (b ++ (c ++ d))) = a ++ (c ++ (b ++ d)) := by
  have e1 : (a ++ (b ++ (c ++ d))).take a.length = a := List.take_left' rfl
  have e2 : (a ++ (b ++ (c ++ d))).take (a.length + b.length) = a ++ b := by
    rw [← List.append_assoc]
    exact List.take_left' List.length_append
  have e3 : a ++ (b ++ (c ++ d)) = (a ++ b ++ c) ++ d := by
    rw [List.append_assoc, List.append_assoc]
  have l3 : (a ++ b ++ c).length = a.length + b.length + c.length := by
    rw [List.length_append, List.length_append]
  have e4 : (a ++ (b ++ (c ++ d))).take (a.length + b.length + c.length) =
      a ++ b ++ c := by rw [e3]; exact List.take_left' l3
  have e5 : (a ++ (b ++ (c ++ d))).drop (a.length + b.length + c.length) =
      d := by rw [e3]; exact List.drop_left' l3
  simp only [rotate, e1, e2, e4, e5]
  rw [List.drop_left' List.length_append, List.drop_left' rfl]

/-- The search in the right run, turn by turn. -/
theorem search_right (q : Queue) (p : Part) (xs : List α) :
    ∀ (n lo hi : Nat), hi - lo ≤ n → lo < hi →
      Steps before ((q, .right p lo hi), xs)
        (turn (split q p (p.a + (p.m - p.a) / 2)
          (search (fun k => asks before (item xs k)
            (item xs (p.a + (p.m - p.a) / 2))) lo hi)) xs) := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn h
    exact absurd h (Nat.not_lt_of_le
      (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn)))
  | succ n ih =>
    intro lo hi hn h
    have h1 := le_middle lo hi
    have h2 := middle_lt h
    refine .turn ?_
    rw [search, ite_eq_left h]
    simp only [tick, settle, answer, ask]
    by_cases hf : asks before (item xs (middle lo hi))
        (item xs (p.a + (p.m - p.a) / 2)) = true
    · simp only [hf, ite_true]
      by_cases h3 : middle lo hi + 1 < hi
      · rw [ite_eq_left h3]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left h (Nat.lt_succ_of_le h1)) hn)) h3
      · rw [ite_eq_right h3, search, ite_eq_right h3]
        exact .refl _
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false]
      by_cases h3 : lo < middle lo hi
      · rw [ite_eq_left h3]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_right h1 h2) hn)) h3
      · rw [ite_eq_right h3, search, ite_eq_right h3]
        exact .refl _

/-- The search in the left run, turn by turn. -/
theorem search_left (q : Queue) (p : Part) (xs : List α) :
    ∀ (n lo hi : Nat), hi - lo ≤ n → lo < hi →
      Steps before ((q, .left p lo hi), xs)
        (turn (split q p
          (search (fun k => !asks before (item xs (p.m + (p.b - p.m) / 2))
            (item xs k)) lo hi) (p.m + (p.b - p.m) / 2)) xs) := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn h
    exact absurd h (Nat.not_lt_of_le
      (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn)))
  | succ n ih =>
    intro lo hi hn h
    have h1 := le_middle lo hi
    have h2 := middle_lt h
    refine .turn ?_
    rw [search, ite_eq_left h]
    simp only [tick, settle, answer, ask]
    by_cases hf : asks before (item xs (p.m + (p.b - p.m) / 2))
        (item xs (middle lo hi)) = true
    · simp only [hf, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases h3 : lo < middle lo hi
      · rw [ite_eq_left h3]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_right h1 h2) hn)) h3
      · rw [ite_eq_right h3, search, ite_eq_right h3]
        exact .refl _
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ite_false,
        Bool.not_false, ite_true]
      by_cases h3 : middle lo hi + 1 < hi
      · rw [ite_eq_left h3]
        exact ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left h (Nat.lt_succ_of_le h1)) hn)) h3
      · rw [ite_eq_right h3, search, ite_eq_right h3]
        exact .refl _

/-- The blocks `l` and `r` that stand after `pre`. -/
def partOf (pre l r : List α) : Part :=
  ⟨pre.length, pre.length + l.length, pre.length + l.length + r.length⟩

def waiting (q : Queue) (ps : List Part) : Queue :=
  ⟨q.len, q.width, q.next, ps⟩

/-- The machine merges `l` with `r` in place and goes on with the queue. -/
def Merges (before : α → α → Bool) (l r : List α) : Prop :=
  ∀ (pre post : List α) (q : Queue) (ps : List Part),
    Steps before
      (proceed (waiting q (partOf pre l r :: ps)), pre ++ (l ++ (r ++ post)))
      (proceed (waiting q ps), pre ++ (merge before l r ++ post))

theorem proceed_skip (q : Queue) (p : Part) (ps : List Part)
    (h : ¬(p.a < p.m ∧ p.m < p.b)) :
    proceed (waiting q (p :: ps)) = proceed (waiting q ps) := by
  simp only [proceed, waiting, popLive, ite_eq_right h, nextPair]
  cases popLive ps <;> rfl

theorem merges_empty (l r : List α) (h : l.length = 0 ∨ r.length = 0) :
    Merges before l r := by
  intro pre post q ps
  have hp : ¬((partOf pre l r).a < (partOf pre l r).m ∧
      (partOf pre l r).m < (partOf pre l r).b) := by
    intro ⟨h1, h2⟩
    rcases h with h | h
    · exact Nat.lt_irrefl _ (by simpa only [partOf, h, Nat.add_zero] using h1)
    · exact Nat.lt_irrefl _ (by simpa only [partOf, h, Nat.add_zero] using h2)
  have e : merge before l r = l ++ r := by
    rw [merge, dite_eq_right]
    intro ha
    rcases h with h | h
    · exact Nat.not_lt_zero _ (h ▸ (asks_true ha).2)
    · exact Nat.not_lt_zero _ (h ▸ (asks_true ha).1)
  rw [proceed_skip q _ ps hp, e, List.append_assoc]
  exact .refl _

/-- After a cut the machine merges both halves, in either order. -/
theorem split_steps {l1 l2 r1 r2 : List α} (h1 : Merges before l1 r1)
    (h2 : Merges before l2 r2) (pre post : List α) (q : Queue)
    {i j : Nat} (hi : l1.length = i) (hj : r1.length = j) :
    Steps before
      (turn (split q (partOf pre (l1 ++ l2) (r1 ++ r2)) (pre.length + i)
          (pre.length + (l1 ++ l2).length + j))
        (pre ++ ((l1 ++ l2) ++ ((r1 ++ r2) ++ post))))
      (proceed q,
        pre ++ ((merge before l1 r1 ++ merge before l2 r2) ++ post)) := by
  subst hi; subst hj
  have low : (⟨pre.length, pre.length + l1.length,
      pre.length + l1.length + r1.length⟩ : Part) = partOf pre l1 r1 := rfl
  have eq_high : ∀ mid : List α, mid.length = l1.length + r1.length →
      (⟨pre.length + l1.length + r1.length,
        pre.length + (l1.length + l2.length) + r1.length,
        pre.length + (l1.length + l2.length) + (r1.length + r2.length)⟩ : Part)
        = partOf (pre ++ mid) l2 r2 := by
    intro mid hm
    simp only [partOf, List.length_append, hm, Part.mk.injEq]
    refine ⟨Nat.add_assoc _ _ _, ?_, ?_⟩ <;>
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have swapped : rotate ⟨pre.length + l1.length,
      pre.length + (l1.length + l2.length),
      pre.length + (l1.length + l2.length) + r1.length⟩
        (pre ++ ((l1 ++ l2) ++ ((r1 ++ r2) ++ post))) =
      pre ++ (l1 ++ (r1 ++ (l2 ++ (r2 ++ post)))) := by
    have := rotate_blocks (pre ++ l1) l2 r1 (r2 ++ post)
    simpa only [List.length_append, List.append_assoc, Nat.add_assoc] using this
  simp only [turn, split, partOf, List.length_append, Nat.add_sub_cancel_left,
    swapped]
  by_cases h : pre.length + l1.length + r1.length - pre.length ≤
      pre.length + (l1.length + l2.length) + (r1.length + r2.length) -
        (pre.length + l1.length + r1.length)
  · rw [ite_eq_left h]
    change Steps before (proceed (waiting q _), _) (proceed (waiting q q.pending), _)
    have s1 := h1 pre (l2 ++ (r2 ++ post)) q
      (partOf (pre ++ merge before l1 r1) l2 r2 :: q.pending)
    have s2 := h2 (pre ++ merge before l1 r1) post q q.pending
    rw [low, eq_high _ (merge_length before l1 r1)]
    refine s1.trans ?_
    simpa only [List.append_assoc] using s2
  · rw [ite_eq_right h]
    change Steps before (proceed (waiting q _), _) (proceed (waiting q q.pending), _)
    have s2 := h2 (pre ++ (l1 ++ r1)) post q (partOf pre l1 r1 :: q.pending)
    have s1 := h1 pre (merge before l2 r2 ++ post) q q.pending
    rw [low, eq_high _ List.length_append]
    refine Steps.trans ?_ (by simpa only [List.append_assoc] using s1)
    simpa only [List.append_assoc] using s2

theorem item_shift (pre l r post : List α) (k : Nat) :
    (k < l.length → item (pre ++ (l ++ (r ++ post))) (pre.length + k) =
      item l k) ∧
    (k < r.length → item (pre ++ (l ++ (r ++ post)))
      (pre.length + l.length + k) = item r k) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [item_append_right, item_append_left _ _ h]
  · rw [Nat.add_assoc, item_append_right, item_append_right,
      item_append_left _ _ h]

theorem search_congr {f g : Nat → Bool} : ∀ (n lo hi : Nat), hi - lo ≤ n →
    (∀ k, k < hi → f k = g k) → search f lo hi = search g lo hi := by
  intro n
  induction n with
  | zero =>
    intro lo hi hn _
    have e := Nat.not_lt_of_le (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hn))
    rw [search, ite_eq_right e, search, ite_eq_right e]
  | succ n ih =>
    intro lo hi hn he
    by_cases h : lo < hi
    · have h1 := le_middle lo hi
      have h2 := middle_lt h
      rw [search, ite_eq_left h, search.eq_1 g, ite_eq_left h, he _ h2,
        ih _ hi (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_left h (Nat.lt_succ_of_le h1)) hn)) he,
        ih lo _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
          (Nat.sub_lt_sub_right h1 h2) hn))
          fun k hk => he k (Nat.lt_trans hk h2)]
    · rw [search, ite_eq_right h, search, ite_eq_right h]

theorem merges (l r : List α) : Merges before l r := by
  suffices H : ∀ (n : Nat) (l r : List α), l.length + r.length ≤ n →
      Merges before l r from H _ l r (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l r hn
    exact merges_empty l r (.inl (Nat.le_zero.mp
      (Nat.le_trans (Nat.le_add_right _ _) hn)))
  | succ n ih =>
    intro l r hn
    rcases Nat.eq_zero_or_pos l.length with hl | hl
    · exact merges_empty l r (.inl hl)
    rcases Nat.eq_zero_or_pos r.length with hr | hr
    · exact merges_empty l r (.inr hr)
    intro pre post q ps
    have small : ∀ {a b : List α},
        a.length + b.length < l.length + r.length → Merges before a b :=
      fun hab => ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hab hn))
    have live : proceed (waiting q (partOf pre l r :: ps)) =
        (waiting q ps, .edge (partOf pre l r)) := by
      have : (partOf pre l r).a < (partOf pre l r).m ∧
          (partOf pre l r).m < (partOf pre l r).b :=
        ⟨Nat.lt_add_of_pos_right hl, Nat.lt_add_of_pos_right hr⟩
      simp only [proceed, waiting, popLive, ite_eq_left this]
    rw [live]
    refine .turn ?_
    have hlast : l.length - 1 < l.length := Nat.sub_lt hl (by decide)
    have ends : answer before (.edge (partOf pre l r))
        (pre ++ (l ++ (r ++ post))) =
          asks before (item r 0) (item l (l.length - 1)) := by
      simp only [answer, ask, partOf]
      rw [Nat.add_sub_assoc hl, (item_shift pre l r post _).1 hlast]
      have := (item_shift pre l r post 0).2 hr
      rw [Nat.add_zero] at this
      rw [this]
    simp only [tick, ends, settle]
    rw [merge]
    by_cases h : asks before (item r 0) (item l (l.length - 1)) = true
    · rw [ite_eq_left h, dite_eq_left h]
      have sl : (partOf pre l r).m - (partOf pre l r).a = l.length :=
        Nat.add_sub_cancel_left _ _
      have sr : (partOf pre l r).b - (partOf pre l r).m = r.length :=
        Nat.add_sub_cancel_left _ _
      rw [sl, sr]
      by_cases h1 : l.length = 1 ∧ r.length = 1
      · rw [ite_eq_left h1, dite_eq_left h1]
        simp only [turn, partOf, rotate_blocks, List.append_assoc]
        exact .refl _
      · rw [ite_eq_right h1, dite_eq_right h1]
        by_cases h2 : r.length < l.length
        · rw [ite_eq_left h2, dite_eq_left h2]
          have h3 := half_pos (Nat.lt_of_le_of_lt hr h2)
          have h5 := half_lt hl
          have h4 := halves_lt (l := l) (r := r)
            (j := search (fun k => asks before (item r k)
              (item l (l.length / 2))) 0 r.length) h3 h5
          have run := search_right (before := before) (waiting q ps)
            (partOf pre l r) (pre ++ (l ++ (r ++ post))) _
            (partOf pre l r).m (partOf pre l r).b (Nat.le_refl _)
            (Nat.lt_add_of_pos_right hr)
          refine run.trans ?_
          rw [sl]
          have place : search (fun k => asks before
              (item (pre ++ (l ++ (r ++ post))) k)
              (item (pre ++ (l ++ (r ++ post)))
                ((partOf pre l r).a + l.length / 2)))
              (partOf pre l r).m (partOf pre l r).b =
            pre.length + l.length + search (fun k => asks before (item r k)
              (item l (l.length / 2))) 0 r.length := by
            have := search_shift (fun k => asks before
              (item (pre ++ (l ++ (r ++ post))) k)
              (item (pre ++ (l ++ (r ++ post)))
                ((partOf pre l r).a + l.length / 2)))
              (pre.length + l.length) r.length 0 r.length (Nat.le_refl _)
            refine Eq.trans this ?_
            congr 1
            refine search_congr _ _ _ (Nat.le_refl _) fun k hk => ?_
            simp only [partOf]
            rw [(item_shift pre l r post _).1 h5,
              (item_shift pre l r post _).2 hk]
          rw [place]
          have := split_steps (small h4.1) (small h4.2) pre post
            (waiting q ps)
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h5)])
            (by rw [List.length_take, Nat.min_eq_left (search_le _ _)])
          rwa [List.take_append_drop, List.take_append_drop] at this
        · rw [ite_eq_right h2, dite_eq_right h2]
          have h3 := half_pos (right_two hl hr h1 h2)
          have h5 := half_lt hr
          have h4 := halves_lt (l := r) (r := l)
            (j := search (fun k => !asks before (item r (r.length / 2))
              (item l k)) 0 l.length) h3 h5
          have run := search_left (before := before) (waiting q ps)
            (partOf pre l r) (pre ++ (l ++ (r ++ post))) _
            (partOf pre l r).a (partOf pre l r).m (Nat.le_refl _)
            (Nat.lt_add_of_pos_right hl)
          refine run.trans ?_
          rw [sr]
          have place : search (fun k => !asks before
              (item (pre ++ (l ++ (r ++ post)))
                ((partOf pre l r).m + r.length / 2))
              (item (pre ++ (l ++ (r ++ post))) k))
              (partOf pre l r).a (partOf pre l r).m =
            pre.length + search (fun k => !asks before
              (item r (r.length / 2)) (item l k)) 0 l.length := by
            have := search_shift (fun k => !asks before
              (item (pre ++ (l ++ (r ++ post)))
                ((partOf pre l r).m + r.length / 2))
              (item (pre ++ (l ++ (r ++ post))) k))
              pre.length l.length 0 l.length (Nat.le_refl _)
            refine Eq.trans this ?_
            congr 1
            refine search_congr _ _ _ (Nat.le_refl _) fun k hk => ?_
            simp only [partOf]
            rw [(item_shift pre l r post _).2 h5,
              (item_shift pre l r post _).1 hk]
          rw [place]
          have := split_steps (small (add_comm_lt h4.1))
            (small (add_comm_lt h4.2)) pre post
            (waiting q ps)
            (by rw [List.length_take, Nat.min_eq_left (search_le _ _)])
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h5)])
          rwa [List.take_append_drop, List.take_append_drop] at this
    · rw [ite_eq_right h, dite_eq_right h, List.append_assoc]
      exact .refl _

/-- One pass over the runs that start at `pre.length`. -/
theorem pass_steps (len width : Nat) (hw : 0 < width) (h : width < len) :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → ∀ pre : List α,
      pre.length + xs.length = len →
        Steps before (proceed ⟨len, width, pre.length, []⟩, pre ++ xs)
          (proceed ⟨len, width + width, 0, []⟩,
            pre ++ mergePass before width xs) := by
  intro n xs hn
  refine mergePass_cases before (motive := fun xs ys => ∀ pre : List α,
    pre.length + xs.length = len →
      Steps before (proceed ⟨len, width, pre.length, []⟩, pre ++ xs)
        (proceed ⟨len, width + width, 0, []⟩, pre ++ ys)) width hw ?_ ?_ n xs hn
  · intro xs hx pre hl
    have h1 : ¬pre.length + width < len := by
      rw [← hl]
      exact Nat.not_lt_of_le (Nat.add_le_add_left hx _)
    have e : proceed ⟨len, width, pre.length, []⟩ =
        proceed ⟨len, width + width, 0, []⟩ := by
      simp only [proceed, popLive, nextPair, ite_eq_right h1,
        ite_eq_right (Nat.not_le_of_lt h), Nat.zero_add]
      by_cases h2 : len ≤ width + width
      · simp only [ite_eq_left h2]
      · simp only [ite_eq_right h2, ite_eq_left (Nat.lt_of_not_le h2),
          Nat.add_assoc]
    rw [e]
    exact .refl _
  · intro xs hx ih pre hl
    have l1 : (xs.take width).length = width := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hx)]
    have h1 : pre.length + width < len := by
      rw [← hl]; exact Nat.add_lt_add_left hx _
    have end_eq : min (pre.length + width + width) len =
        pre.length + width + ((xs.drop width).take width).length := by
      rw [List.length_take, List.length_drop, ← Nat.add_min_add_left, ← hl,
        Nat.add_assoc pre.length width (xs.length - width),
        Nat.add_sub_of_le (Nat.le_of_lt hx)]
    have hr : 0 < ((xs.drop width).take width).length := by
      rw [List.length_take, List.length_drop]
      exact Nat.lt_min.mpr ⟨hw, Nat.sub_pos_of_lt hx⟩
    let b := pre.length + width + ((xs.drop width).take width).length
    have first : proceed ⟨len, width, pre.length, []⟩ =
        proceed (waiting ⟨len, width, b, []⟩
          [partOf pre (xs.take width) ((xs.drop width).take width)]) := by
      have live : pre.length < pre.length + width ∧ pre.length + width < b :=
        ⟨Nat.lt_add_of_pos_right hw, Nat.lt_add_of_pos_right hr⟩
      simp only [proceed, popLive, nextPair, waiting, partOf, l1,
        ite_eq_right (Nat.not_le_of_lt h), ite_eq_left h1, end_eq,
        ite_eq_left live, b]
    have run := merges (before := before) (xs.take width)
      ((xs.drop width).take width) pre (xs.drop (width + width))
      ⟨len, width, b, []⟩ []
    have rest := ih (pre ++ merge before (xs.take width)
      ((xs.drop width).take width)) (by
        rw [List.length_append, merge_length, l1, ← hl, Nat.add_assoc]
        congr 1
        conv => rhs; rw [pass_split width xs]
        rw [List.length_append, List.length_append, l1])
    have lb : (pre ++ merge before (xs.take width)
        ((xs.drop width).take width)).length = b := by
      rw [List.length_append, merge_length, l1, ← Nat.add_assoc]
    rw [lb] at rest
    rw [first]
    have whole : pre ++ xs = pre ++ (xs.take width ++
        ((xs.drop width).take width ++ xs.drop (width + width))) := by
      conv => lhs; rw [pass_split width xs]
      rw [List.append_assoc]
    rw [whole]
    refine run.trans ?_
    simp only [List.append_assoc] at rest ⊢
    exact rest

/-- State of the machine after the whole list is sorted. -/
def finished (len : Nat) : Queue × Phase := (⟨len, len, 0, []⟩, .idle)

/-- Whatever the comparison answers, the machine stops, and the list is then
exactly `sort before xs`. -/
theorem machine_sorts (xs : List α) :
    Steps before (start xs.length, xs) (finished xs.length, sort before xs) := by
  refine mergeFrom_cases before (motive := fun width ys zs =>
    ys.length = xs.length →
      Steps before (proceed ⟨xs.length, width, 0, []⟩, ys)
        (finished xs.length, zs)) xs.length ?_ ?_ _ 1 (Nat.le_refl _)
    (by decide) xs rfl
  · intro width ys _ h _
    have e : proceed ⟨xs.length, width, 0, []⟩ = finished xs.length := by
      simp only [proceed, popLive, nextPair, ite_eq_left h, finished]
    rw [e]
    exact .refl _
  · intro width ys zs hw h ih hy
    have pass := pass_steps (before := before) xs.length width hw h _ ys
      (Nat.le_refl _) [] (by rw [List.length_nil, Nat.zero_add]; exact hy)
    exact pass.trans (ih ((mergePass_perm before hw ys).length_eq.trans hy))

end Machine

/-! ## Safety for any answers

Nothing here knows what the answers mean: the comparison may contradict itself.
-/

section Safety

/-- `[a, m)` and `[m, b)` lie inside a list of `len` items. -/
def Inside (len : Nat) (p : Part) : Prop := p.a ≤ p.m ∧ p.m ≤ p.b ∧ p.b ≤ len

def Live (p : Part) : Prop := p.a < p.m ∧ p.m < p.b

/-- Every waiting merge lies inside the list, and each further one doubles the
room that the ones before it take. -/
def Fits (len : Nat) : List Part → Prop
  | [] => True
  | p :: rest =>
    Inside len p ∧ (p.b - p.a) * 2 ^ rest.length ≤ len ∧ Fits len rest

/-- What holds between two questions. -/
def Good (len : Nat) (c : Queue × Phase) : Prop :=
  c.1.len = len ∧
    match c.2 with
    | .idle => c.1.pending = []
    | .edge p => Live p ∧ Fits len (p :: c.1.pending)
    | .right p lo hi =>
      (Live p ∧ Fits len (p :: c.1.pending)) ∧ p.m ≤ lo ∧ lo < hi ∧ hi ≤ p.b
    | .left p lo hi =>
      (Live p ∧ Fits len (p :: c.1.pending)) ∧ p.a ≤ lo ∧ lo < hi ∧ hi ≤ p.m

theorem popLive_good (len : Nat) : ∀ {ps : List Part}, Fits len ps →
    ∀ {p : Part} {rest : List Part}, popLive ps = some (p, rest) →
      Live p ∧ Fits len (p :: rest)
  | [], _, _, _, e => nomatch e
  | q :: qs, h, p, rest, e => by
    by_cases live : q.a < q.m ∧ q.m < q.b
    · rw [popLive, ite_eq_left live] at e
      cases e
      exact ⟨live, h⟩
    · rw [popLive, ite_eq_right live] at e
      exact popLive_good len h.2.2 e

theorem fits_one {len : Nat} {p : Part} (h : Inside len p) : Fits len [p] :=
  ⟨h, by
    rw [List.length_nil, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (Nat.sub_le _ _) h.2.2, trivial⟩

theorem nextPair_good {q q' : Queue} {p : Part} (hw : 0 < q.width)
    (e : nextPair q = some (p, q')) :
    q'.len = q.len ∧ q'.pending = [] ∧ 0 < q'.width ∧ Live p ∧
      Inside q.len p := by
  by_cases h : q.len ≤ q.width
  · rw [nextPair, ite_eq_left h] at e; exact nomatch e
  rw [nextPair, ite_eq_right h] at e
  by_cases h1 : q.next + q.width < q.len
  · rw [ite_eq_left h1] at e
    cases e
    have lt : q.next + q.width < min (q.next + q.width + q.width) q.len :=
      Nat.lt_min.mpr ⟨Nat.lt_add_of_pos_right hw, h1⟩
    exact ⟨rfl, rfl, hw, ⟨Nat.lt_add_of_pos_right hw, lt⟩,
      Nat.le_add_right _ _, Nat.le_of_lt lt, Nat.min_le_right _ _⟩
  · rw [ite_eq_right h1] at e
    have hw2 : 0 < q.width + q.width := Nat.add_pos_left hw _
    by_cases h2 : q.len ≤ q.width + q.width
    · simp only [ite_eq_left h2] at e; exact nomatch e
    · simp only [ite_eq_right h2] at e
      cases e
      have lt : q.width + q.width <
          min (q.width + q.width + (q.width + q.width)) q.len :=
        Nat.lt_min.mpr ⟨Nat.lt_add_of_pos_right hw2, Nat.lt_of_not_le h2⟩
      exact ⟨rfl, rfl, hw2, ⟨hw2, lt⟩, Nat.zero_le _, Nat.le_of_lt lt,
        Nat.min_le_right _ _⟩

/-- `Good` with a width that grows. -/
def Running (len : Nat) (c : Queue × Phase) : Prop :=
  Good len c ∧ (0 < c.1.width ∨ len = 0)

theorem proceed_good {len : Nat} {q : Queue} (hl : q.len = len)
    (hw : 0 < q.width ∨ len = 0) (h : Fits len q.pending) :
    Running len (proceed q) := by
  cases e : popLive q.pending with
  | some r =>
    obtain ⟨p, rest⟩ := r
    simp only [proceed, e]
    exact ⟨⟨hl, popLive_good len h e⟩, hw⟩
  | none =>
    cases e2 : nextPair q with
    | none =>
      simp only [proceed, e, e2]
      exact ⟨⟨hl, rfl⟩, (Nat.eq_zero_or_pos q.len).symm.imp id (hl ▸ ·)⟩
    | some r =>
      obtain ⟨p, q'⟩ := r
      simp only [proceed, e, e2]
      have hw' : 0 < q.width := hw.elim id fun z => by
        refine Nat.pos_of_ne_zero fun _ => ?_
        rw [nextPair, ite_eq_left (by rw [hl, z]; exact Nat.zero_le _)] at e2
        exact nomatch e2
      obtain ⟨g1, g2, g3, g4, g5⟩ := nextPair_good hw' e2
      refine ⟨⟨g1.trans hl, g4, ?_⟩, .inl g3⟩
      change Fits len (p :: q'.pending)
      rw [g2]
      exact fits_one (hl ▸ g5)

theorem start_good (len : Nat) : Running len (start len) :=
  proceed_good rfl (.inl Nat.one_pos) trivial

theorem double_le {x y s : Nat} (h : x ≤ y) (e : x + y ≤ s) : x * 2 ≤ s := by
  rw [Nat.mul_two]
  exact Nat.le_trans (Nat.add_le_add_left h x) e

/-- The smaller half goes in front, so the queue stays short. -/
theorem fits_halves {len : Nat} {x y p : Part} {rest : List Part}
    (hx : Inside len x) (hy : Inside len y) (h : Fits len (p :: rest))
    (hs : (x.b - x.a) + (y.b - y.a) ≤ p.b - p.a)
    (hle : x.b - x.a ≤ y.b - y.a) : Fits len (x :: y :: rest) := by
  refine ⟨hx, ?_, hy, ?_, h.2.2⟩
  · rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2,
      ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (double_le hle hs)) h.2.1
  · exact Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_add_left _ _) hs)) h.2.1

theorem split_good {len : Nat} {q : Queue} {p : Part} {lo hi : Nat}
    (hl : q.len = len) (hw : 0 < q.width ∨ len = 0)
    (h : Fits len (p :: q.pending)) (h1 : p.a ≤ lo) (h2 : lo ≤ p.m)
    (h3 : p.m ≤ hi) (h4 : hi ≤ p.b) :
    (∀ s, (split q p lo hi).1 = some s → Inside len s) ∧
      Running len (split q p lo hi).2 := by
  have m1 : lo ≤ lo + (hi - p.m) := Nat.le_add_right _ _
  have m2 : lo + (hi - p.m) ≤ hi :=
    Nat.le_trans (Nat.add_le_add_right h2 _)
      (Nat.le_of_eq (Nat.add_sub_of_le h3))
  have hb : p.b ≤ len := h.1.2.2
  have hx : Inside len ⟨p.a, lo, lo + (hi - p.m)⟩ :=
    ⟨h1, m1, Nat.le_trans m2 (Nat.le_trans h4 hb)⟩
  have hy : Inside len ⟨lo + (hi - p.m), hi, p.b⟩ := ⟨m2, h4, hb⟩
  have sum : (lo + (hi - p.m) - p.a) + (p.b - (lo + (hi - p.m))) ≤
      p.b - p.a := by
    refine Nat.le_sub_of_add_le ?_
    rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_trans h1 m1),
      Nat.add_sub_of_le (Nat.le_trans m2 h4)]
    exact Nat.le_refl _
  constructor
  · intro s e
    cases e
    exact ⟨h2, h3, Nat.le_trans h4 hb⟩
  · refine proceed_good (q := ⟨q.len, q.width, q.next, _⟩) hl hw ?_
    by_cases c : lo + (hi - p.m) - p.a ≤ p.b - (lo + (hi - p.m))
    · simp only [ite_eq_left c]
      exact fits_halves hx hy h sum c
    · simp only [ite_eq_right c]
      exact fits_halves hy hx h (Nat.add_comm _ _ ▸ sum)
        (Nat.le_of_lt (Nat.lt_of_not_le c))

theorem half_in {x y : Nat} (h : x < y) :
    x ≤ x + (y - x) / 2 ∧ x + (y - x) / 2 < y :=
  ⟨le_middle x y, middle_lt h⟩

/-- One answer, whatever it is, keeps the machine good and swaps only blocks
inside the list. -/
theorem settle_good {len : Nat} {q : Queue} {phase : Phase} (before : Bool)
    (h : Running len (q, phase)) :
    (∀ s, (settle q phase before).1 = some s → Inside len s) ∧
      Running len (settle q phase before).2 := by
  obtain ⟨⟨hl, h⟩, hw⟩ := h
  change q.len = len at hl
  change 0 < q.width ∨ len = 0 at hw
  cases phase with
  | idle =>
    change q.pending = [] at h
    exact ⟨fun _ e => (nomatch e), proceed_good hl hw (h ▸ trivial)⟩
  | edge p =>
    have next := proceed_good hl hw h.2.2.2
    cases before with
    | false => exact ⟨fun _ e => (nomatch e), next⟩
    | true =>
      simp only [settle, ite_true]
      by_cases c : p.m - p.a = 1 ∧ p.b - p.m = 1
      · rw [ite_eq_left c]
        exact ⟨fun s e => by cases e; exact h.2.1, next⟩
      rw [ite_eq_right c]
      by_cases c2 : p.b - p.m < p.m - p.a
      · rw [ite_eq_left c2]
        exact ⟨fun _ e => (nomatch e),
          ⟨hl, h, Nat.le_refl _, h.1.2, Nat.le_refl _⟩, hw⟩
      · rw [ite_eq_right c2]
        exact ⟨fun _ e => (nomatch e),
          ⟨hl, h, Nat.le_refl _, h.1.1, Nat.le_refl _⟩, hw⟩
  | right p lo hi =>
    obtain ⟨g, h1, h2, h3⟩ := h
    have cut := half_in g.1.1
    have lt := middle_lt h2
    have le := le_middle lo hi
    have bounds : ∀ lo' hi' : Nat, p.m ≤ lo' → lo' ≤ hi' → hi' ≤ p.b →
        let r := if lo' < hi' then (none, (q, Phase.right p lo' hi'))
          else split q p (p.a + (p.m - p.a) / 2) lo'
        (∀ s, r.1 = some s → Inside len s) ∧ Running len r.2 := by
      intro lo' hi' g1 g2 g3
      by_cases c : lo' < hi'
      · simp only [ite_eq_left c]
        exact ⟨fun _ e => (nomatch e), ⟨hl, g, g1, c, g3⟩, hw⟩
      · simp only [ite_eq_right c]
        exact split_good hl hw g.2 cut.1 (Nat.le_of_lt cut.2) g1
          (Nat.le_trans g2 g3)
    cases before with
    | true => exact bounds _ _ (Nat.le_succ_of_le (Nat.le_trans h1 le)) lt h3
    | false => exact bounds _ _ h1 le (Nat.le_trans (Nat.le_of_lt lt) h3)
  | left p lo hi =>
    obtain ⟨g, h1, h2, h3⟩ := h
    have cut := half_in g.1.2
    have lt := middle_lt h2
    have le := le_middle lo hi
    have bounds : ∀ lo' hi' : Nat, p.a ≤ lo' → lo' ≤ hi' → hi' ≤ p.m →
        let r := if lo' < hi' then (none, (q, Phase.left p lo' hi'))
          else split q p lo' (p.m + (p.b - p.m) / 2)
        (∀ s, r.1 = some s → Inside len s) ∧ Running len r.2 := by
      intro lo' hi' g1 g2 g3
      by_cases c : lo' < hi'
      · simp only [ite_eq_left c]
        exact ⟨fun _ e => (nomatch e), ⟨hl, g, g1, c, g3⟩, hw⟩
      · simp only [ite_eq_right c]
        exact split_good hl hw g.2 g1 (Nat.le_trans g2 g3) cut.1
          (Nat.le_of_lt cut.2)
    cases before with
    | true => exact bounds _ _ h1 le (Nat.le_trans (Nat.le_of_lt lt) h3)
    | false => exact bounds _ _ (Nat.le_succ_of_le (Nat.le_trans h1 le)) lt h3

/-- The state after a list of answers. -/
def run (c : Queue × Phase) : List Bool → Queue × Phase
  | [] => c
  | before :: rest => run (settle c.1 c.2 before).2 rest

theorem run_good {len : Nat} : ∀ (answers : List Bool) {c : Queue × Phase},
    Running len c → Running len (run c answers)
  | [], _, h => h
  | before :: rest, _, h => run_good rest (settle_good before h).2

/-- Both items of a question are in the list, for any answers before it. -/
theorem question_in_range (len : Nat) (answers : List Bool) {x y : Nat}
    (e : ask (run (start len) answers).2 = some (x, y)) :
    x < len ∧ y < len := by
  have good := (run_good answers (start_good len)).1
  generalize run (start len) answers = c at e good
  obtain ⟨q, phase⟩ := c
  obtain ⟨_, h⟩ := good
  cases phase with
  | idle => exact nomatch e
  | edge p =>
    cases e
    have lt := Nat.lt_of_lt_of_le h.1.2 h.2.1.2.2
    exact ⟨lt, Nat.lt_of_le_of_lt (Nat.sub_le _ _) lt⟩
  | right p lo hi =>
    cases e
    obtain ⟨g, _, h2, h3⟩ := h
    have hb := g.2.1.2.2
    exact ⟨Nat.lt_of_lt_of_le (middle_lt h2) (Nat.le_trans h3 hb),
      Nat.lt_trans (half_in g.1.1).2 (Nat.lt_of_lt_of_le g.1.2 hb)⟩
  | left p lo hi =>
    cases e
    obtain ⟨g, _, h2, h3⟩ := h
    have hb := g.2.1.2.2
    exact ⟨Nat.lt_of_lt_of_le (half_in g.1.2).2 hb,
      Nat.lt_of_lt_of_le (middle_lt h2)
        (Nat.le_trans h3 (Nat.le_trans (Nat.le_of_lt g.1.2) hb))⟩

/-- A swap touches only the list, for any answers before it. -/
theorem swap_in_range (len : Nat) (answers : List Bool) (before : Bool)
    {p : Part}
    (e : (settle (run (start len) answers).1 (run (start len) answers).2
      before).1 = some p) : p.a ≤ p.m ∧ p.m ≤ p.b ∧ p.b ≤ len :=
  (settle_good before (run_good answers (start_good len))).1 p e

/-- The merge in work has at least two items, so `n` waiting ones need a list of
`2 ^ (n + 1)` items. -/
theorem live_room {len : Nat} {p : Part} {rest : List Part} (hl : Live p)
    (h : Fits len (p :: rest)) : 2 ^ (rest.length + 1) ≤ len := by
  have two : 2 ≤ p.b - p.a :=
    Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 2 p.a))
      (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hl.1) hl.2)))
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ two) h.2.1

/-- The runtime keeps 64 places for waiting merges. A split adds two to the ones
that wait, and that is never more than 64. -/
theorem pending_fits (len : Nat) (small : len < 2 ^ 64) (answers : List Bool) :
    (run (start len) answers).1.pending.length + 2 ≤ 64 := by
  have good := (run_good answers (start_good len)).1
  generalize run (start len) answers = c at good
  obtain ⟨q, phase⟩ := c
  obtain ⟨_, h⟩ := good
  have fits : ∀ {p : Part}, Live p → Fits len (p :: q.pending) →
      q.pending.length + 2 ≤ 64 := fun hl hf =>
    Nat.succ_le_of_lt (Nat.lt_of_not_le fun long =>
      Nat.not_lt_of_le (Nat.le_trans (Nat.pow_le_pow_right (by decide) long)
        (live_room hl hf)) small)
  cases phase with
  | idle =>
    change q.pending = [] at h
    change q.pending.length + 2 ≤ 64
    rw [h]
    decide
  | edge p => exact fits h.1 h.2
  | right p lo hi => exact fits h.1.1 h.1.2
  | left p lo hi => exact fits h.1.1 h.1.2

end Safety

end Formal.Proofs.Sort
