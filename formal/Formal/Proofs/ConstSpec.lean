import Formal.Spec.ConstSpec

namespace Formal.Proofs.ConstSpec

open Formal.ConstSpec

/-! ## Constant dependency order -/

private theorem all_eq_true_iff {α : Type} (p : α → Bool) (l : List α) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.mem_cons] at ⊢
      constructor
      · rintro ⟨ha, hrest⟩ x (rfl | hx)
        · exact ha
        · exact (ih.mp hrest) x hx
      · intro h
        exact ⟨h a (Or.inl rfl),
          ih.mpr (fun x hx => h x (Or.inr hx))⟩

theorem constOrderValid_iff (c : ConstDecl) :
    constOrderValid c = true ↔ ∀ d ∈ c.deps, d < c.idx := by
  unfold constOrderValid
  rw [all_eq_true_iff]
  constructor
  · intro h d hd
    exact of_decide_eq_true (h d hd)
  · intro h d hd
    exact decide_eq_true (h d hd)

theorem constAllowed_iff (c : ConstDecl) :
    constAllowed c = true ↔
      constOrderValid c = true ∧ c.usesNonPure = false ∧
        c.usesNonConstName = false := by
  unfold constAllowed
  cases constOrderValid c <;> cases c.usesNonPure <;>
    cases c.usesNonConstName <;> simp_all

theorem const_dep_strict_decrease (env : List ConstDecl)
    (hvalid : EnvOrderValid env) {a b : Nat}
    (h : ReachableDep env a b) : b < a := by
  induction h with
  | direct hc hd =>
      exact (constOrderValid_iff _).mp (hvalid _ hc) _ hd
  | @trans c mid _d hc hm _hrest ih =>
      have hmid : mid < c.idx :=
        (constOrderValid_iff _).mp (hvalid _ hc) _ hm
      exact Nat.lt_trans ih hmid

theorem const_deps_acyclic (env : List ConstDecl)
    (hvalid : EnvOrderValid env) (i : Nat) :
    ¬ ReachableDep env i i := by
  intro h
  exact Nat.lt_irrefl i (const_dep_strict_decrease env hvalid h)

theorem constOrderValid_false_of_dep_ge (c : ConstDecl) {d : Nat}
    (hd : d ∈ c.deps) (hge : c.idx ≤ d) : constOrderValid c = false := by
  cases h : constOrderValid c with
  | false => rfl
  | true =>
      have hlt := (constOrderValid_iff c).mp h d hd
      exact absurd hlt (Nat.not_lt_of_le hge)

theorem const_self_ref_rejected (c : ConstDecl)
    (hself : c.idx ∈ c.deps) : constAllowed c = false := by
  have horder : constOrderValid c = false :=
    constOrderValid_false_of_dep_ge c hself (Nat.le_refl c.idx)
  simp [constAllowed, horder]

theorem const_forward_ref_rejected (c : ConstDecl) {d : Nat}
    (hd : d ∈ c.deps) (hge : c.idx ≤ d) : constAllowed c = false := by
  have horder : constOrderValid c = false :=
    constOrderValid_false_of_dep_ge c hd hge
  simp [constAllowed, horder]

theorem const_non_pure_rejected (c : ConstDecl)
    (hpure : c.usesNonPure = true) : constAllowed c = false := by
  simp [constAllowed, hpure]

theorem const_non_const_name_rejected (c : ConstDecl)
    (hname : c.usesNonConstName = true) : constAllowed c = false := by
  simp [constAllowed, hname]

private def validDecl : ConstDecl :=
  { idx := 2, deps := [0, 1],
    usesNonPure := false, usesNonConstName := false }

theorem const_order_valid_witness :
    constOrderValid validDecl = true ∧ constAllowed validDecl = true := by
  decide

/-! ## Specialization table invariants -/

theorem insertSpec_mem_iff (tbl : SpecTable) (k x : SpecKey) :
    x ∈ insertSpec tbl k ↔ x = k ∨ x ∈ tbl := by
  induction tbl with
  | nil => simp [insertSpec]
  | cons h t ih =>
      by_cases hk : h = k
      · subst h
        simp [insertSpec]
      · simp [insertSpec, hk, List.mem_cons, ih, or_left_comm]

theorem insertSpec_contains_self (tbl : SpecTable) (k : SpecKey) :
    k ∈ insertSpec tbl k :=
  (insertSpec_mem_iff tbl k k).mpr (Or.inl rfl)

theorem insertSpec_eq_self_of_mem (tbl : SpecTable) (k : SpecKey)
    (hk : k ∈ tbl) : insertSpec tbl k = tbl := by
  induction tbl with
  | nil => cases hk
  | cons h t ih =>
      by_cases heq : h = k
      · simp [insertSpec, heq]
      · have hkt : k ∈ t := by
          simp only [List.mem_cons] at hk
          cases hk with
          | inl hkeq => exact absurd hkeq.symm heq
          | inr hmem => exact hmem
        simp [insertSpec, heq, ih hkt]

theorem insertSpec_preserves_nodup (tbl : SpecTable) (k : SpecKey)
    (h : tbl.Nodup) : (insertSpec tbl k).Nodup := by
  induction tbl with
  | nil => simp [insertSpec]
  | cons hd tl ih =>
      have hnd := List.nodup_cons.mp h
      by_cases heq : hd = k
      · rw [show insertSpec (hd :: tl) k = hd :: tl by
          simp [insertSpec, heq]]
        exact h
      · have hred : insertSpec (hd :: tl) k = hd :: insertSpec tl k := by
          simp [insertSpec, heq]
        rw [hred]
        refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
        intro hmem
        have hmem' : hd = k ∨ hd ∈ tl :=
          (insertSpec_mem_iff tl k hd).mp hmem
        cases hmem' with
        | inl hdk => exact heq hdk
        | inr hdtl => exact hnd.1 hdtl

theorem insertSpec_idempotent (tbl : SpecTable) (k : SpecKey) :
    insertSpec (insertSpec tbl k) k = insertSpec tbl k :=
  insertSpec_eq_self_of_mem (insertSpec tbl k) k
    (insertSpec_contains_self tbl k)

theorem insertSpec_monotone_mem (tbl : SpecTable) (k x : SpecKey)
    (hx : x ∈ tbl) : x ∈ insertSpec tbl k :=
  (insertSpec_mem_iff tbl k x).mpr (Or.inr hx)

theorem mergeSpecs_mem_iff (a b : SpecTable) (x : SpecKey) :
    x ∈ mergeSpecs a b ↔ x ∈ a ∨ x ∈ b := by
  unfold mergeSpecs
  induction b generalizing a with
  | nil => simp
  | cons k ks ih =>
      simp only [List.foldl_cons, ih, insertSpec_mem_iff]
      constructor
      · intro h
        rcases h with (hxk | hxa) | hks
        · exact Or.inr (by simp [hxk])
        · exact Or.inl hxa
        · exact Or.inr (List.mem_cons_of_mem k hks)
      · intro h
        rcases h with hxa | hks
        · exact Or.inl (Or.inr hxa)
        · cases hks with
          | head => exact Or.inl (Or.inl rfl)
          | tail _ hks' => exact Or.inr hks'

theorem mergeSpecs_preserves_nodup (a b : SpecTable)
    (ha : a.Nodup) : (mergeSpecs a b).Nodup := by
  unfold mergeSpecs
  induction b generalizing a with
  | nil => exact ha
  | cons k ks ih =>
      simp only [List.foldl_cons]
      exact ih (insertSpec a k)
        (insertSpec_preserves_nodup a k ha)

theorem mergeSpecs_monotone_left (a b : SpecTable) (x : SpecKey)
    (hx : x ∈ a) : x ∈ mergeSpecs a b :=
  (mergeSpecs_mem_iff a b x).mpr (Or.inl hx)

theorem mergeSpecs_monotone_right (a b : SpecTable) (x : SpecKey)
    (hx : x ∈ b) : x ∈ mergeSpecs a b :=
  (mergeSpecs_mem_iff a b x).mpr (Or.inr hx)

private theorem foldl_insertSpec_of_subset (b a : SpecTable)
    (h : ∀ x ∈ b, x ∈ a) :
    b.foldl (fun acc k => insertSpec acc k) a = a := by
  induction b generalizing a with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.foldl_cons]
      have hk : k ∈ a := h k (by simp)
      have hins : insertSpec a k = a := insertSpec_eq_self_of_mem a k hk
      rw [hins]
      exact ih a (fun x hx => h x (by simp [hx]))

theorem mergeSpecs_self (a : SpecTable) : mergeSpecs a a = a :=
  foldl_insertSpec_of_subset a a (fun _ hx => hx)

private def keyA : SpecKey := { fnId := 1, args := [7] }
private def keyB : SpecKey := { fnId := 1, args := [8] }

theorem spec_dedup_witness :
    insertSpec (insertSpec ([] : SpecTable) keyA) keyA = [keyA] ∧
    insertSpec (insertSpec ([] : SpecTable) keyA) keyB = [keyA, keyB] ∧
    (insertSpec (insertSpec ([] : SpecTable) keyA) keyA).length = 1 := by
  decide

private theorem mem_foldl_merge (next : SpecKey → SpecTable)
    (l : List SpecKey) (a : SpecTable) (x : SpecKey) :
    x ∈ l.foldl (fun acc k => mergeSpecs acc (next k)) a ↔
      x ∈ a ∨ ∃ k ∈ l, x ∈ next k := by
  induction l generalizing a with
  | nil => simp
  | cons k ks ih =>
      simp only [List.foldl_cons, ih, mergeSpecs_mem_iff]
      constructor
      · rintro ((hxa | hk) | ⟨j, hj, hjx⟩)
        · exact Or.inl hxa
        · exact Or.inr ⟨k, List.mem_cons_self .., hk⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem k hj, hjx⟩
      · rintro (hxa | ⟨j, hj, hjx⟩)
        · exact Or.inl (Or.inl hxa)
        · cases hj with
          | head => exact Or.inl (Or.inr hjx)
          | tail _ hj' => exact Or.inr ⟨j, hj', hjx⟩

theorem expandStep_mem_iff (next : SpecKey → SpecTable)
    (tbl : SpecTable) (x : SpecKey) :
    x ∈ expandStep next tbl ↔ x ∈ tbl ∨ ∃ k ∈ tbl, x ∈ next k := by
  unfold expandStep
  exact mem_foldl_merge next tbl tbl x

theorem expandStep_preserves_nodup (next : SpecKey → SpecTable)
    (tbl : SpecTable) (h : tbl.Nodup) :
    (expandStep next tbl).Nodup := by
  unfold expandStep
  suffices ∀ (l : List SpecKey) (a : SpecTable), a.Nodup →
      (l.foldl (fun acc k => mergeSpecs acc (next k)) a).Nodup by
    exact this tbl tbl h
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons k ks ih =>
      intro a ha
      simp only [List.foldl_cons]
      exact ih (mergeSpecs a (next k))
        (mergeSpecs_preserves_nodup a (next k) ha)

theorem expandStep_extensive (next : SpecKey → SpecTable)
    (tbl : SpecTable) (x : SpecKey) (hx : x ∈ tbl) :
    x ∈ expandStep next tbl :=
  (expandStep_mem_iff next tbl x).mpr (Or.inl hx)

theorem expandStep_monotone (next : SpecKey → SpecTable)
    (a b : SpecTable) (hsub : ∀ x ∈ a, x ∈ b)
    (x : SpecKey) (hx : x ∈ expandStep next a) :
    x ∈ expandStep next b := by
  rw [expandStep_mem_iff] at hx ⊢
  cases hx with
  | inl h => exact Or.inl (hsub x h)
  | inr h =>
      obtain ⟨k, hk, hkx⟩ := h
      exact Or.inr ⟨k, hsub k hk, hkx⟩

theorem expandFuel_preserves_nodup (next : SpecKey → SpecTable)
    (fuel : Nat) (tbl : SpecTable) (h : tbl.Nodup) :
    (expandFuel next fuel tbl).Nodup := by
  induction fuel generalizing tbl with
  | zero => exact h
  | succ fuel ih =>
      by_cases hstep : expandStep next tbl = tbl
      · simpa [expandFuel, hstep] using h
      · simpa [expandFuel, hstep] using
          ih (expandStep next tbl)
            (expandStep_preserves_nodup next tbl h)

theorem expandFuel_extensive (next : SpecKey → SpecTable)
    (fuel : Nat) (tbl : SpecTable) (x : SpecKey) (hx : x ∈ tbl) :
    x ∈ expandFuel next fuel tbl := by
  induction fuel generalizing tbl with
  | zero => exact hx
  | succ fuel ih =>
      by_cases hstep : expandStep next tbl = tbl
      · simpa [expandFuel, hstep] using hx
      · simpa [expandFuel, hstep] using
          ih (expandStep next tbl)
            (expandStep_extensive next tbl x hx)

theorem expandFuel_fixed (next : SpecKey → SpecTable)
    (fuel : Nat) (tbl : SpecTable)
    (hfix : expandStep next tbl = tbl) :
    expandFuel next fuel tbl = tbl := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      simp [expandFuel, hfix]

theorem expandFuel_reaches_fixpoint_of_eq (next : SpecKey → SpecTable)
    (fuel : Nat) (tbl : SpecTable)
    (h : expandFuel next fuel (expandStep next tbl) = expandFuel next fuel tbl) :
    expandFuel next (fuel + 1) tbl = expandFuel next fuel tbl := by
  by_cases hstep : expandStep next tbl = tbl
  · rw [expandFuel_fixed next (fuel + 1) tbl hstep, expandFuel_fixed next fuel tbl hstep]
  · simp [expandFuel, hstep, h]

theorem insertSpec_length_le (tbl : SpecTable) (k : SpecKey) :
    (insertSpec tbl k).length ≤ tbl.length + 1 := by
  induction tbl with
  | nil => exact Nat.le_refl 1
  | cons hd tl ih =>
      unfold insertSpec
      split
      · exact Nat.le_succ (tl.length + 1)
      · exact Nat.succ_le_succ ih

theorem insertSpec_length_of_not_mem (tbl : SpecTable) (k : SpecKey)
    (hnot : k ∉ tbl) : (insertSpec tbl k).length = tbl.length + 1 := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
      have hne : hd ≠ k := fun h => hnot (by simp [h])
      have hnot' : k ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
      simp [insertSpec, hne, ih hnot']

private theorem memSpec_iff (tbl : SpecTable) (k : SpecKey) :
    memSpec tbl k = true ↔ k ∈ tbl := by
  unfold memSpec
  induction tbl with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun he => Or.inl he.symm) Or.inr,
             fun h => h.elim (fun he => Or.inl he.symm) Or.inr⟩

private theorem memSpec_false_iff (tbl : SpecTable) (k : SpecKey) :
    memSpec tbl k = false ↔ k ∉ tbl := by
  cases h : memSpec tbl k with
  | false =>
      constructor
      · intro _ hmem
        have ht := (memSpec_iff tbl k).mpr hmem
        rw [h] at ht
        cases ht
      · intro _; rfl
  | true =>
      constructor
      · intro hc; cases hc
      · intro hnot
        exact absurd ((memSpec_iff tbl k).mp h) hnot

theorem stepSpec_duplicate_skipped (st : SpecState) (item : WorkItem)
    (hmem : item.fullKey ∈ st.checked) :
    stepSpec st item = .skipped st := by
  have hm : memSpec st.checked item.fullKey = true := (memSpec_iff _ _).mpr hmem
  simp [stepSpec, hm]

theorem stepSpec_limit_seen_rejects (st : SpecState) (item : WorkItem)
    (hnot : item.fullKey ∉ st.checked)
    (hseen : st.seen.length ≥ maxSpecializations) :
    stepSpec st item = .limitReached := by
  have hm : memSpec st.checked item.fullKey = false := (memSpec_false_iff _ _).mpr hnot
  have hcond : (decide (st.seen.length ≥ maxSpecializations) ||
      decide ((insertSpec st.checked item.fullKey).length > maxSpecializations)) = true := by
    simp [hseen]
  simp [stepSpec, hm, hcond]

theorem stepSpec_limit_checked_rejects (st : SpecState) (item : WorkItem)
    (hnot : item.fullKey ∉ st.checked)
    (hchk : st.checked.length ≥ maxSpecializations) :
    stepSpec st item = .limitReached := by
  have hm : memSpec st.checked item.fullKey = false := (memSpec_false_iff _ _).mpr hnot
  have hlen : (insertSpec st.checked item.fullKey).length = st.checked.length + 1 :=
    insertSpec_length_of_not_mem st.checked item.fullKey hnot
  have hgt : (insertSpec st.checked item.fullKey).length > maxSpecializations := by
    rw [hlen]
    exact Nat.lt_succ_of_le hchk
  have hcond : (decide (st.seen.length ≥ maxSpecializations) ||
      decide ((insertSpec st.checked item.fullKey).length > maxSpecializations)) = true := by
    simp [hgt]
  simp [stepSpec, hm, hcond]

theorem stepSpec_accepted_preserves_nodup (st st' : SpecState) (item : WorkItem)
    (hseen : st.seen.Nodup) (hchk : st.checked.Nodup)
    (hacc : stepSpec st item = .accepted st') :
    st'.seen.Nodup ∧ st'.checked.Nodup := by
  unfold stepSpec at hacc
  cases hm : memSpec st.checked item.fullKey with
  | true => simp [hm] at hacc
  | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hacc
      split at hacc
      · cases hacc
      · cases hacc
        exact ⟨insertSpec_preserves_nodup st.seen item.copyKey hseen,
          insertSpec_preserves_nodup st.checked item.fullKey hchk⟩

theorem stepSpec_accepted_preserves_bound (st st' : SpecState) (item : WorkItem)
    (hle : st.seen.length ≤ st.checked.length)
    (hacc : stepSpec st item = .accepted st') :
    st'.seen.length ≤ st'.checked.length ∧
    st'.seen.length ≤ maxSpecializations ∧
    st'.checked.length ≤ maxSpecializations := by
  unfold stepSpec at hacc
  cases hm : memSpec st.checked item.fullKey with
  | true => simp [hm] at hacc
  | false =>
      have hnot : item.fullKey ∉ st.checked := (memSpec_false_iff _ _).mp hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hacc
      split at hacc
      · cases hacc
      · rename_i hnotlim
        cases hacc
        have hchkLen : (insertSpec st.checked item.fullKey).length = st.checked.length + 1 :=
          insertSpec_length_of_not_mem st.checked item.fullKey hnot
        have hseenLe : (insertSpec st.seen item.copyKey).length ≤ st.seen.length + 1 :=
          insertSpec_length_le st.seen item.copyKey
        have hnotChk : ¬ ((insertSpec st.checked item.fullKey).length > maxSpecializations) := by
          intro h
          exact hnotlim (by simp [h])
        have hchkBound : (insertSpec st.checked item.fullKey).length ≤ maxSpecializations :=
          Nat.le_of_not_lt hnotChk
        have hseenLeChk :
            (insertSpec st.seen item.copyKey).length ≤
              (insertSpec st.checked item.fullKey).length := by
          rw [hchkLen]
          exact Nat.le_trans hseenLe (Nat.succ_le_succ hle)
        exact ⟨hseenLeChk, Nat.le_trans hseenLeChk hchkBound, hchkBound⟩

private def fullState256 : SpecState :=
  let keys := (List.range maxSpecializations).map (fun i => ({ fnId := 1, args := [i] } : SpecKey))
  { seen := keys, checked := keys }

private def freshItem256 : WorkItem :=
  { copyKey := { fnId := 1, args := [maxSpecializations] },
    fullKey := { fnId := 1, args := [maxSpecializations] } }

theorem stepSpec_limit_witness :
    stepSpec fullState256 freshItem256 = .limitReached ∧
    stepSpec { seen := [], checked := [] } freshItem256 =
      .accepted { seen := [freshItem256.copyKey], checked := [freshItem256.fullKey] } := by
  constructor
  · apply stepSpec_limit_seen_rejects
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨i, hi, heq⟩
      have hlt : i < maxSpecializations := List.mem_range.mp hi
      have harg : [i] = [maxSpecializations] := congrArg SpecKey.args heq
      have hval : i = maxSpecializations := (List.cons.inj harg).1
      rw [hval] at hlt
      exact Nat.lt_irrefl maxSpecializations hlt
    · show ((List.range maxSpecializations).map _).length ≥ maxSpecializations
      rw [List.length_map, List.length_range]
      exact Nat.le_refl maxSpecializations
  · decide

/-! ## Visibility levels -/

theorem canSee_iff (v : Vis) (site : AccessSite) :
    canSee v site = true ↔
      v.isPublic = true ∨ outside v site = false := by
  unfold canSee
  simp only [Bool.or_eq_true, Bool.not_eq_true']

theorem pub_visible_everywhere (site : AccessSite) :
    canSee .pub site = true := by
  cases site <;> decide

theorem sameModule_sees_all (v : Vis) :
    canSee v .sameModule = true := by
  cases v <;> decide

theorem private_visible_in_same_module :
    canSee .priv .sameModule = true := by
  decide

theorem priv_hidden_outside_module :
    canSee .priv .external = false ∧
    canSee .priv .sameModuleScenarioEntry = false ∧
    canSee .priv .sameModuleScenarioImported = false := by
  decide

/-- `visibility.rs` has no `pkg` level (`fortis_tree::Vis` is `Public | Private |
Unspecified`). `Unspecified` is the only intermediate level; as a non-public
visibility it is hidden from another file and from scenarios of imported files. -/
theorem pkg_hidden_externally :
    canSee .unspecified .external = false := by
  decide

theorem unspecified_visible_in_entry_scenario :
    canSee .unspecified .sameModuleScenarioEntry = true := by
  decide

theorem unspecified_hidden_in_imported_scenario :
    canSee .unspecified .sameModuleScenarioImported = false := by
  decide

theorem canSee_monotone {a b : Vis} {site : AccessSite}
    (hle : a.le b = true) (h : canSee a site = true) :
    canSee b site = true := by
  revert hle h
  cases a <;> cases b <;> cases site <;> decide

theorem visibility_monotone_witness :
    canSee .priv .external = false ∧
    canSee .unspecified .external = false ∧
    canSee .pub .external = true ∧
    canSee .priv .sameModule = true ∧
    canSee .unspecified .sameModuleScenarioEntry = true ∧
    Vis.le .priv .unspecified = true ∧
    Vis.le .unspecified .pub = true := by
  decide

private def cellField : FieldDecl :=
  { vis := .unspecified, isCellField := true }

theorem cell_field_hidden_externally :
    cellField.isCellField = true ∧
    cellField.visibleAt .external = false := by
  decide

end Formal.Proofs.ConstSpec
