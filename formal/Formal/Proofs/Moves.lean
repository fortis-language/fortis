import Formal.Spec.Moves

namespace Formal.Proofs.Moves

open Formal.Moves

/-! ### Prefix and field-path overlap helpers -/

private theorem isPrefix_append_right (p q : FieldPath) :
    isPrefix p (p ++ q) = true := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simpa [isPrefix] using ih

private theorem isPrefix_iff_exists_append (p q : FieldPath) :
    isPrefix p q = true ↔ ∃ t : FieldPath, q = p ++ t := by
  induction p generalizing q with
  | nil =>
    constructor
    · intro _
      exact ⟨q, by simp⟩
    · intro _
      rfl
  | cons x xs ih =>
    constructor
    · intro h
      cases q with
      | nil => simp [isPrefix] at h
      | cons y ys =>
        simp only [isPrefix, Bool.and_eq_true_iff, decide_eq_true_eq] at h
        obtain ⟨t, ht⟩ := (ih ys).mp h.2
        refine ⟨t, ?_⟩
        rw [ht, h.1]
        rfl
    · rintro ⟨t, rfl⟩
      exact isPrefix_append_right (x :: xs) t

private theorem isPrefix_trans {a b c : FieldPath}
    (hab : isPrefix a b = true) (hbc : isPrefix b c = true) :
    isPrefix a c = true := by
  rcases (isPrefix_iff_exists_append a b).mp hab with ⟨t1, rfl⟩
  rcases (isPrefix_iff_exists_append (a ++ t1) c).mp hbc with ⟨t2, rfl⟩
  rw [isPrefix_iff_exists_append]
  exact ⟨t1 ++ t2, by simp [List.append_assoc]⟩

private theorem isPrefix_length_le {p q : FieldPath}
    (h : isPrefix p q = true) : p.length ≤ q.length := by
  rcases (isPrefix_iff_exists_append p q).mp h with ⟨t, rfl⟩
  simp

private theorem isPrefix_self (p : FieldPath) : isPrefix p p = true := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simpa [isPrefix] using ih

private theorem isPrefix_of_length_eq {p q : FieldPath}
    (h : isPrefix p q = true) (hlen : p.length = q.length) : p = q := by
  rcases (isPrefix_iff_exists_append p q).mp h with ⟨t, rfl⟩
  simp only [List.length_append] at hlen
  have ht : t = [] := by
    cases t with
    | nil => rfl
    | cons z zs =>
      have hpos : 0 < (z :: zs).length := Nat.zero_lt_succ zs.length
      have hlt : p.length < p.length + (z :: zs).length :=
        Nat.lt_add_of_pos_right hpos
      rw [← hlen] at hlt
      exact False.elim (Nat.lt_irrefl p.length hlt)
  rw [ht, List.append_nil]

private theorem isPrefix_of_common_le {a b c : FieldPath}
    (ha : isPrefix a c = true) (hb : isPrefix b c = true)
    (hle : a.length ≤ b.length) : isPrefix a b = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hle
      exact False.elim (Nat.not_succ_le_zero xs.length hle)
    | cons y ys =>
      cases c with
      | nil => simp [isPrefix] at ha
      | cons z zs =>
        simp only [isPrefix, Bool.and_eq_true_iff, decide_eq_true_eq] at ha hb
        have hxz : x = z := ha.1
        have hyz : y = z := hb.1
        subst hxz
        subst hyz
        simp only [List.length_cons] at hle
        have hle' : xs.length ≤ ys.length := Nat.le_of_succ_le_succ hle
        have hxs := ih ha.2 hb.2 hle'
        simpa [isPrefix] using hxs

private theorem isPrefix_comparable {a b c : FieldPath}
    (ha : isPrefix a c = true) (hb : isPrefix b c = true) :
    isPrefix a b = true ∨ isPrefix b a = true := by
  by_cases hle : a.length ≤ b.length
  · exact Or.inl (isPrefix_of_common_le ha hb hle)
  · have hle' : b.length ≤ a.length := Nat.le_of_not_le hle
    exact Or.inr (isPrefix_of_common_le hb ha hle')

private theorem fieldPathsOverlap_eq_prefix_or (a b : FieldPath) :
    fieldPathsOverlap a b = (isPrefix a b || isPrefix b a) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        simp [fieldPathsOverlap, isPrefix, ih ys]
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp [fieldPathsOverlap, isPrefix, hxy, hyx]

private theorem fieldPathsOverlap_prefix_left {a b q : FieldPath}
    (hpre : isPrefix a b = true)
    (hov : fieldPathsOverlap b q = true) :
    fieldPathsOverlap a q = true := by
  rw [fieldPathsOverlap_eq_prefix_or] at hov ⊢
  have hov' : isPrefix b q = true ∨ isPrefix q b = true :=
    Bool.or_eq_true_iff.mp hov
  rcases hov' with hbq | hqb
  · exact Bool.or_eq_true_iff.mpr (Or.inl (isPrefix_trans hpre hbq))
  · rcases isPrefix_comparable hpre hqb with haq | hqa
    · exact Bool.or_eq_true_iff.mpr (Or.inl haq)
    · exact Bool.or_eq_true_iff.mpr (Or.inr hqa)

/-! ### Required theorems: field paths -/

theorem fieldPathsOverlap_refl (a : FieldPath) :
    fieldPathsOverlap a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp [fieldPathsOverlap, ih]

theorem fieldPathsOverlap_symm (a b : FieldPath) :
    fieldPathsOverlap a b = fieldPathsOverlap b a := by
  rw [fieldPathsOverlap_eq_prefix_or a b, fieldPathsOverlap_eq_prefix_or b a,
    Bool.or_comm]

theorem fieldPathsOverlap_nil_left (b : FieldPath) :
    fieldPathsOverlap [] b = true := rfl

theorem fieldPathsOverlap_iff_prefix (a b : FieldPath) :
    fieldPathsOverlap a b = true ↔
      isPrefix a b = true ∨ isPrefix b a = true := by
  rw [fieldPathsOverlap_eq_prefix_or a b]
  exact Bool.or_eq_true_iff

/-! ### Required theorems: moved sets and assignment -/

private theorem isBlocked_iff (s : MovedSet) (q : FieldPath) :
    isBlocked s q = true ↔
      ∃ m, m ∈ s ∧ fieldPathsOverlap m q = true := by
  simp [isBlocked, List.any_eq_true]

private theorem blocked_filter_eq_of_overlap_false (s : MovedSet)
    (p q : FieldPath) (ho : fieldPathsOverlap p q = false) :
    isBlocked (s.filter (fun old => !isPrefix p old)) q = isBlocked s q := by
  apply Bool.eq_iff_iff.mpr
  rw [isBlocked_iff, isBlocked_iff]
  constructor
  · rintro ⟨m, hm, hmq⟩
    exact ⟨m, (List.mem_filter.mp hm).1, hmq⟩
  · rintro ⟨m, hm, hmq⟩
    refine ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hmq⟩
    cases hpre : isPrefix p m with
    | true =>
      have htrue : fieldPathsOverlap p q = true :=
        fieldPathsOverlap_prefix_left hpre hmq
      rw [ho] at htrue
      contradiction
    | false => rfl

private theorem isBlocked_append_singleton (xs : MovedSet)
    (p q : FieldPath) :
    isBlocked (xs ++ [p]) q =
      (isBlocked xs q || fieldPathsOverlap p q) := by
  apply Bool.eq_iff_iff.mpr
  rw [isBlocked_iff, Bool.or_eq_true_iff, isBlocked_iff]
  constructor
  · rintro ⟨m, hm, hmq⟩
    rcases List.mem_append.mp hm with hxs | hsingle
    · exact Or.inl ⟨m, hxs, hmq⟩
    · have hm_eq : m = p := List.mem_singleton.mp hsingle
      exact Or.inr (by rw [hm_eq] at hmq; exact hmq)
  · rintro (⟨m, hm, hmq⟩ | hp)
    · exact ⟨m, List.mem_append.mpr (Or.inl hm), hmq⟩
    · exact ⟨p, List.mem_append.mpr (Or.inr (by simp)), hp⟩

private theorem isBlocked_recordMoved (s : MovedSet) (p q : FieldPath) :
    isBlocked (recordMoved s p) q =
      (isBlocked s q || fieldPathsOverlap p q) := by
  cases ho : fieldPathsOverlap p q with
  | true =>
    rw [Bool.or_true]
    unfold recordMoved
    cases hdup : s.any (fun old => decide (old = p)) with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hdup
      have hxp' : x = p := of_decide_eq_true hxp
      subst hxp'
      exact (isBlocked_iff s q).mpr ⟨x, hx, ho⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hanc : (s.filter (fun old => !isPrefix p old)).any
          (fun old => isPrefix old p) with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨a, ha, hap⟩ := List.any_eq_true.mp hanc
        exact (isBlocked_iff (s.filter (fun old => !isPrefix p old)) q).mpr
          ⟨a, ha, fieldPathsOverlap_prefix_left hap ho⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [isBlocked_append_singleton]
        simp [ho]
  | false =>
    rw [Bool.or_false]
    unfold recordMoved
    cases hdup : s.any (fun old => decide (old = p)) with
    | true =>
      simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hanc : (s.filter (fun old => !isPrefix p old)).any
          (fun old => isPrefix old p) with
      | true =>
        simp only [↓reduceIte]
        exact blocked_filter_eq_of_overlap_false s p q ho
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [isBlocked_append_singleton,
          blocked_filter_eq_of_overlap_false s p q ho]
        simp [ho]

theorem recordMoved_preserves_antichain (s : MovedSet) (p : FieldPath)
    (hs : Antichain s) : Antichain (recordMoved s p) := by
  unfold Antichain at hs ⊢
  unfold recordMoved
  cases hdup : s.any (fun old => decide (old = p)) with
  | true =>
    simp only [↓reduceIte]
    exact hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkept_pair : (s.filter (fun old => !isPrefix p old)).Pairwise
        (fun a b => (!isPrefix a b && !isPrefix b a) = true) :=
      List.Pairwise.filter (fun old => !isPrefix p old) hs
    cases hanc : (s.filter (fun old => !isPrefix p old)).any
        (fun old => isPrefix old p) with
    | true =>
      simp only [↓reduceIte]
      exact hkept_pair
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_append]
      refine ⟨hkept_pair, ?_, ?_⟩
      · simp
      · intro a ha b hb
        have hb' : b = p := List.mem_singleton.mp hb
        subst b
        have ha_mem := List.mem_filter.mp ha
        have hpa_false : isPrefix p a = false := by
          simpa using ha_mem.2
        have hap_false : isPrefix a p = false := by
          cases hap : isPrefix a p with
          | false => rfl
          | true =>
            have hany : (s.filter (fun old => !isPrefix p old)).any
                (fun old => isPrefix old p) = true :=
              List.any_eq_true.mpr ⟨a, ha, hap⟩
            rw [hanc] at hany
            contradiction
        simp [hpa_false, hap_false]

theorem recordMoved_blocks_inserted (s : MovedSet) (p : FieldPath) :
    isBlocked (recordMoved s p) p = true := by
  rw [isBlocked_recordMoved, fieldPathsOverlap_refl, Bool.or_true]

theorem recordMoved_monotone_blocked (s : MovedSet) (p q : FieldPath)
    (h : isBlocked s q = true) :
    isBlocked (recordMoved s p) q = true := by
  rw [isBlocked_recordMoved, h]
  rfl

private theorem antichain_nil_mem_eq {s : MovedSet} (hs : Antichain s)
    (hmem : [] ∈ s) : s = [[]] := by
  induction s with
  | nil => simp at hmem
  | cons a rest ih =>
    have hcons := List.pairwise_cons.mp hs
    rcases hcons with ⟨hrel, hrest⟩
    rcases List.mem_cons.mp hmem with ha | hnilrest
    · have ha' : a = [] := ha.symm
      subst ha'
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons b bs =>
          have hR := hrel b (List.mem_cons_self ..)
          simp [isPrefix] at hR
      simp [hrest_nil]
    · have hR := hrel [] hnilrest
      simp [isPrefix] at hR

private theorem filter_nil_prefix (s : MovedSet) :
    s.filter (fun old => !isPrefix [] old) = [] := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons]
    exact ih

theorem recordWhole_eq_singleton (s : MovedSet) (hs : Antichain s) :
    recordWhole s = [[]] := by
  unfold recordWhole recordMoved
  cases hdup : s.any (fun old => decide (old = [])) with
  | true =>
    simp only [↓reduceIte]
    have hmem : [] ∈ s := by
      obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hdup
      have hx' : x = [] := of_decide_eq_true hxp
      subst hx'
      exact hx
    exact antichain_nil_mem_eq hs hmem
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [filter_nil_prefix s]
    rfl

private theorem foldl_recordMoved_antichain (src dst : MovedSet)
    (hs : Antichain dst) :
    Antichain (List.foldl (fun acc m => recordMoved acc m) dst src) := by
  induction src generalizing dst with
  | nil => simpa using hs
  | cons m rest ih =>
    simp only [List.foldl_cons]
    exact ih (recordMoved dst m) (recordMoved_preserves_antichain dst m hs)

theorem mergeMoved_preserves_antichain (a b : MovedSet)
    (ha : Antichain a) (_hb : Antichain b) :
    Antichain (mergeMoved a b) := by
  unfold mergeMoved
  exact foldl_recordMoved_antichain b a ha

private theorem foldl_recordMoved_blocked (src dst : MovedSet)
    (q : FieldPath) :
    isBlocked (List.foldl (fun acc m => recordMoved acc m) dst src) q =
      (isBlocked dst q || isBlocked src q) := by
  induction src generalizing dst with
  | nil =>
    simp [isBlocked]
  | cons m rest ih =>
    simp only [List.foldl_cons]
    rw [ih (recordMoved dst m), isBlocked_recordMoved]
    have hcons : isBlocked (m :: rest) q =
        (fieldPathsOverlap m q || isBlocked rest q) := by
      simp [isBlocked, List.any_cons]
    rw [hcons, Bool.or_assoc]

theorem mergeMoved_blocked_iff (a b : MovedSet) (p : FieldPath) :
    isBlocked (mergeMoved a b) p =
      (isBlocked a p || isBlocked b p) := by
  unfold mergeMoved
  exact foldl_recordMoved_blocked b a p

theorem assignField_whole_clears (s : MovedSet) :
    assignField s [] false = some [] := by
  unfold assignField
  simp

theorem assignField_ancestor_moved_none (s : MovedSet) (p m : FieldPath)
    (hm : m ∈ s) (hlen : m.length < p.length)
    (hpre : isPrefix m p = true) :
    assignField s p false = none := by
  unfold assignField
  have hp_ne : p ≠ [] := by
    intro hp
    subst hp
    simp at hlen
  have hdec : decide (p = []) = false := decide_eq_false hp_ne
  have hany :
      List.any s (fun x => decide (x.length < p.length) && isPrefix x p) =
      true := by
    apply List.any_eq_true.mpr
    exact ⟨m, hm, by simp [hlen, hpre]⟩
  simp [hdec, hany]

theorem assignField_restores_field (s : MovedSet) (p : FieldPath)
    (s' : MovedSet) (h : assignField s p false = some s') :
    isBlocked s' p = false := by
  unfold assignField at h
  split at h
  · rename_i hfirst
    have hdec : decide (p = []) = true :=
      (Bool.and_eq_true_iff.mp hfirst).1
    have hp_nil : p = [] := of_decide_eq_true hdec
    have hs' : s' = [] := by
      injection h with hs
      exact hs.symm
    rw [hp_nil, hs']
    rfl
  · rename_i hfirst
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · simp at h
    · rename_i hsecond
      have hs' : s' = s.filter (fun m => !isPrefix p m) := by
        injection h with hs
        exact hs.symm
      subst hs'
      have hany_false :
          List.any s (fun m => decide (m.length < p.length) &&
            isPrefix m p) = false :=
        Bool.eq_false_iff.mpr hsecond
      rw [isBlocked]
      apply List.any_eq_false.mpr
      intro m hm
      intro hov
      have hm_mem := List.mem_filter.mp hm
      have hp_not_m : isPrefix p m = false := by
        simpa using hm_mem.2
      have hm_p : isPrefix m p = true := by
        rcases (fieldPathsOverlap_iff_prefix m p).mp hov with hmp | hpm
        · exact hmp
        · rw [hp_not_m] at hpm
          contradiction
      have hforall := List.any_eq_false.mp hany_false
      have hnot_lt : ¬ m.length < p.length := by
        intro hlt
        have hcond : (decide (m.length < p.length) && isPrefix m p) = true := by
          simp [hlt, hm_p]
        exact hforall m hm_mem.1 hcond
      have hm_len := isPrefix_length_le hm_p
      have hp_len : p.length ≤ m.length := Nat.le_of_not_lt hnot_lt
      have heq_len : m.length = p.length := Nat.le_antisymm hm_len hp_len
      have hm_eq : m = p := isPrefix_of_length_eq hm_p heq_len
      rw [hm_eq, isPrefix_self] at hp_not_m
      contradiction

/-! ### Required theorems: loan path overlap -/

theorem pathsOverlap_refl (a : List PathStep) :
    pathsOverlap a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | field f => simp [pathsOverlap, ih]
    | number n => simp [pathsOverlap]
    | computed => simp [pathsOverlap]

theorem pathsOverlap_symm (a b : List PathStep) :
    pathsOverlap a b = pathsOverlap b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp [pathsOverlap]
  | cons x xs ih =>
    cases b with
    | nil => simp [pathsOverlap]
    | cons y ys =>
      cases x with
      | field fa =>
        cases y with
        | field fb =>
          by_cases h : fa = fb
          · subst h
            simp [pathsOverlap, ih ys]
          · have h' : fb ≠ fa := fun hh => h hh.symm
            simp [pathsOverlap, h, h']
        | number _ => simp [pathsOverlap]
        | computed => simp [pathsOverlap]
      | number _ =>
        cases y <;> simp [pathsOverlap]
      | computed =>
        cases y <;> simp [pathsOverlap]

theorem pathsOverlap_distinct_fields_false (f1 f2 : Nat) (h : f1 ≠ f2) :
    pathsOverlap [.field f1] [.field f2] = false := by
  simp [pathsOverlap, h]

theorem sibling_field_not_blocked_witness :
    isBlocked (recordMoved [] [0]) [1] = false ∧
      isBlocked (recordMoved [] [0]) [0] = true ∧
      isBlocked (recordMoved [] [0]) [0, 2] = true := by
  decide

theorem parent_absorbs_child_witness :
    recordMoved [[0, 1], [2]] [0] = [[2], [0]] := by
  decide

theorem pathsOverlap_indices_conservative_witness :
    pathsOverlap [.number 0] [.number 1] = true := by
  rfl

/-! ### Required theorems: fault views -/

private theorem pathsOverlap_append_left (p q : List PathStep) :
    pathsOverlap (p ++ q) p = true := by
  induction p with
  | nil =>
    cases q <;> rfl
  | cons x xs ih =>
    cases x with
    | field f => simp [pathsOverlap, ih]
    | number n => simp [pathsOverlap]
    | computed => simp [pathsOverlap]

theorem undo_hits_every_element (p q : List PathStep) :
    loanConflicts false (p ++ q) p .write = true := by
  simp [loanConflicts, pathsOverlap_append_left]

theorem carrier_projection_keeps_conflict (l : List PathStep) (s : PathStep) :
    projectLoan true l s = l := by
  rfl

private theorem mayLeave_cons (r : Root) (rs : List Root) :
    mayLeave (r :: rs) = ((r == .reference) && mayLeave rs) := by
  rfl

theorem mayLeave_append (a b : List Root) :
    mayLeave (a ++ b) = (mayLeave a && mayLeave b) := by
  induction a with
  | nil => simp [mayLeave]
  | cons x xs ih =>
    simp only [List.cons_append, mayLeave_cons, ih, Bool.and_assoc]

theorem owner_never_leaves (rs : List Root) (h : Root.owner ∈ rs) :
    mayLeave rs = false := by
  induction rs with
  | nil => cases h
  | cons r rest ih =>
    cases h with
    | head =>
      rw [mayLeave_cons]
      rfl
    | tail _ hrest =>
      have hr : mayLeave rest = false := ih hrest
      cases r with
      | reference =>
        rw [mayLeave_cons, hr]
        rfl
      | owner =>
        rw [mayLeave_cons]
        rfl

end Formal.Proofs.Moves
