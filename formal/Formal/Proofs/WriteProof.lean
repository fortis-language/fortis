import Formal.Spec.WriteProof

namespace Formal.Proofs.WriteProof

open Formal.WriteProof

/-! ## Helper lemmas (constructive, 0 Classical.choice) -/

private theorem insertNat_mem_iff (xs : List Nat) (n x : Nat) :
    x ∈ insertNat xs n ↔ x = n ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons hd tl ih =>
      unfold insertNat
      split
      · rename_i heq
        subst heq
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Or.inr h2)),
               fun h => h.elim (fun h1 => Or.inl h1) (fun h2 => h2)⟩
      · simp only [List.mem_cons, ih]
        constructor
        · intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
              cases h2 with
              | inl h3 => exact Or.inl h3
              | inr h4 => exact Or.inr (Or.inr h4)
        · intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
              cases h2 with
              | inl h3 => exact Or.inl h3
              | inr h4 => exact Or.inr (Or.inr h4)

private theorem unionNat_mem_left (a b : List Nat) {x : Nat} (hx : x ∈ a) :
    x ∈ unionNat a b := by
  unfold unionNat
  induction b generalizing a with
  | nil => exact hx
  | cons k ks ih =>
      simp only [List.foldl_cons]
      exact ih (insertNat a k) ((insertNat_mem_iff a k x).mpr (Or.inr hx))

private theorem unionNat_mem_right (a b : List Nat) {x : Nat} (hx : x ∈ b) :
    x ∈ unionNat a b := by
  unfold unionNat
  induction b generalizing a with
  | nil => cases hx
  | cons k ks ih =>
      simp only [List.foldl_cons]
      cases hx with
      | head =>
          exact unionNat_mem_left (insertNat a x) ks
            ((insertNat_mem_iff a x x).mpr (Or.inl rfl))
      | tail _ hks =>
          exact ih (insertNat a k) hks

private theorem all_eq_true_iff {α : Type} (p : α → Bool) (l : List α) :
    l.all p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨ha, hrest⟩ x (rfl | hx)
        · exact ha
        · exact (ih.mp hrest) x hx
      · intro h
        exact ⟨h a (Or.inl rfl), ih.mpr (fun x hx => h x (Or.inr hx))⟩

/-! ## WriteAnalysis theorems -/

theorem origin_owned_not_external (id : Nat) :
    (Origin.owned id).isExternal = false := rfl

theorem origin_borrowed_is_external (idx : Nat) :
    (Origin.borrowedParam idx).isExternal = true ∧
    Origin.borrowedReceiver.isExternal = true := ⟨rfl, rfl⟩

theorem origin_unknown_is_external :
    Origin.unknownExternal.isExternal = true := rfl

theorem summary_le_refl (s : WriteSummary) : WriteSummary.le s s :=
  ⟨fun _ h => h, fun h => h, fun h => h⟩

theorem summary_le_trans {a b c : WriteSummary}
    (hab : WriteSummary.le a b) (hbc : WriteSummary.le b c) :
    WriteSummary.le a c :=
  ⟨fun i h => hbc.1 i (hab.1 i h),
   fun h => hbc.2.1 (hab.2.1 h),
   fun h => hbc.2.2 (hab.2.2 h)⟩

theorem join_le_left (a b : WriteSummary) :
    WriteSummary.le a (WriteSummary.join a b) := by
  refine ⟨fun i hi => unionNat_mem_left a.writtenParams b.writtenParams hi, ?_, ?_⟩
  · intro h; simp [WriteSummary.join, h]
  · intro h; simp [WriteSummary.join, h]

theorem join_le_right (a b : WriteSummary) :
    WriteSummary.le b (WriteSummary.join a b) := by
  refine ⟨fun i hi => unionNat_mem_right a.writtenParams b.writtenParams hi, ?_, ?_⟩
  · intro h; simp [WriteSummary.join, h]
  · intro h; simp [WriteSummary.join, h]

private theorem recordWriteOrigins_extensive (s : WriteSummary) (os : OriginSet) :
    WriteSummary.le s (recordWriteOrigins s os) := by
  unfold recordWriteOrigins
  induction os generalizing s with
  | nil => exact summary_le_refl s
  | cons o rest ih =>
      simp only [List.foldl_cons]
      have hstep : WriteSummary.le s
          (match o with
           | .owned _ => s
           | .borrowedParam i => { s with writtenParams := insertNat s.writtenParams i }
           | .borrowedReceiver => { s with writesReceiver := true }
           | .unknownExternal => { s with unknownExternal := true }) := by
        cases o with
        | owned _ => exact summary_le_refl s
        | borrowedParam i =>
            exact ⟨fun x hx => (insertNat_mem_iff s.writtenParams i x).mpr (Or.inr hx),
                   fun h => h, fun h => h⟩
        | borrowedReceiver => exact ⟨fun _ h => h, fun _ => rfl, fun h => h⟩
        | unknownExternal => exact ⟨fun _ h => h, fun h => h, fun _ => rfl⟩
      exact summary_le_trans hstep (ih _)

private theorem applyCall_extensive (summaries : List WriteSummary)
    (acc : WriteSummary) (c : CallSite) :
    WriteSummary.le acc (applyCall summaries acc c) := by
  unfold applyCall
  cases hcal : c.callee with
  | none => exact ⟨fun _ h => h, fun h => h, fun _ => rfl⟩
  | some cid =>
      dsimp
      let calleeSum := listGetD summaries cid WriteSummary.empty
      let acc1 := calleeSum.writtenParams.foldl
        (fun s pIdx => recordWriteOrigins s (listGetD c.argOrigins pIdx [])) acc
      let acc2 :=
        if calleeSum.writesReceiver then
          match c.recvOrigins with
          | some os => recordWriteOrigins acc1 os
          | none => acc1
        else acc1
      have h1 : WriteSummary.le acc acc1 := by
        show WriteSummary.le acc (calleeSum.writtenParams.foldl
          (fun s pIdx => recordWriteOrigins s (listGetD c.argOrigins pIdx [])) acc)
        generalize calleeSum.writtenParams = ps
        induction ps generalizing acc with
        | nil => exact summary_le_refl acc
        | cons p rest ih =>
            simp only [List.foldl_cons]
            exact summary_le_trans
              (recordWriteOrigins_extensive acc (listGetD c.argOrigins p []))
              (ih _)
      have h2 : WriteSummary.le acc1 acc2 := by
        show WriteSummary.le acc1
          (if calleeSum.writesReceiver then
            match c.recvOrigins with
            | some os => recordWriteOrigins acc1 os
            | none => acc1
          else acc1)
        cases calleeSum.writesReceiver with
        | false => exact summary_le_refl acc1
        | true =>
            cases c.recvOrigins with
            | none => exact summary_le_refl acc1
            | some os => exact recordWriteOrigins_extensive acc1 os
      have h3 : WriteSummary.le acc2
          (if calleeSum.unknownExternal then
            { acc2 with unknownExternal := true }
          else acc2) := by
        cases calleeSum.unknownExternal with
        | false => exact summary_le_refl acc2
        | true => exact ⟨fun _ h => h, fun h => h, fun _ => rfl⟩
      exact summary_le_trans h1 (summary_le_trans h2 h3)

private theorem foldl_applyCall_extensive (summaries : List WriteSummary)
    (calls : List CallSite) (acc : WriteSummary) :
    WriteSummary.le acc (calls.foldl (applyCall summaries) acc) := by
  induction calls generalizing acc with
  | nil => exact summary_le_refl acc
  | cons c rest ih =>
      simp only [List.foldl_cons]
      exact summary_le_trans (applyCall_extensive summaries acc c) (ih _)

theorem propagateOne_extensive (summaries : List WriteSummary)
    (cur : WriteSummary) (b : FnBody) :
    WriteSummary.le cur (propagateOne summaries cur b) :=
  summary_le_trans (join_le_left cur b.direct)
    (foldl_applyCall_extensive summaries b.calls (WriteSummary.join cur b.direct))

theorem propagateOne_includes_direct (summaries : List WriteSummary)
    (cur : WriteSummary) (b : FnBody) :
    WriteSummary.le b.direct (propagateOne summaries cur b) :=
  summary_le_trans (join_le_right cur b.direct)
    (foldl_applyCall_extensive summaries b.calls (WriteSummary.join cur b.direct))

theorem failClosedUnknown_writes_external (summaries : List WriteSummary)
    (acc : WriteSummary) (recv : Option OriginSet) (args : List OriginSet) :
    (applyCall summaries acc { callee := none, recvOrigins := recv, argOrigins := args }).unknownExternal = true :=
  rfl

theorem originOrUnknown_none_is_external :
    originOrUnknown none = [.unknownExternal] := rfl

theorem localOwned_not_external_write (s : WriteSummary) (id : Nat) :
    recordWriteOrigins s [.owned id] = s := rfl

theorem pureAllows_iff (s : WriteSummary) (paramIsMutRef : Nat → Bool) :
    pureAllows s paramIsMutRef = true ↔
      s.unknownExternal = false ∧
      s.writesReceiver = false ∧
      ∀ i ∈ s.writtenParams, paramIsMutRef i = false := by
  unfold pureAllows
  cases h1 : s.unknownExternal <;> cases h2 : s.writesReceiver
  · simp only [Bool.not_false, Bool.true_and, true_and]
    rw [all_eq_true_iff]
    constructor
    · intro h i hi
      have hb := h i hi
      cases hm : paramIsMutRef i with
      | false => rfl
      | true => rw [hm] at hb; cases hb
    · intro h i hi
      rw [h i hi]; rfl
  · simp
  · simp
  · simp

/-! ## Conditional writes and the R1 signature boundary -/

theorem hasWrite_bit20_not_bit0 :
    hasWrite writeBit = true ∧ hasWrite 1 = false := by
  decide

theorem conditional_discharge_sound (subst : EffectSubst) (acc : WriteSummary)
    (d : ConditionalDemand) (hmay : d.mayWrite = true)
    (hsub : ∃ mask, subst d.param = some mask ∧ hasWrite mask = true) :
    (dischargeDemand subst acc d).unknownExternal = true := by
  rcases hsub with ⟨mask, hsm, hw⟩
  simp [dischargeDemand, hmay, hsm, hw]

theorem conditional_unresolved_fail_closed (subst : EffectSubst) (acc : WriteSummary)
    (d : ConditionalDemand) (hmay : d.mayWrite = true)
    (hsub : subst d.param = none) :
    (dischargeDemand subst acc d).unknownExternal = true := by
  simp [dischargeDemand, hmay, hsub]

private theorem listGetD_ge {α : Type} :
    ∀ (xs : List α) (i : Nat) (d : α), xs.length ≤ i → listGetD xs i d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => by cases h
  | _ :: xs, i + 1, d, h => listGetD_ge xs i d (Nat.le_of_succ_le_succ h)

theorem r1_foreign_call_independent_of_local_summaries
    (s1 s2 : List WriteSummary) (sigs : List Signature) (subst : EffectSubst)
    (acc : WriteSummary) (c : CallSite) :
    applyCallWithBoundary true s1 sigs subst acc c =
      applyCallWithBoundary true s2 sigs subst acc c := rfl

theorem r1_foreign_unknown_fail_closed (sigs : List Signature) (cid : Nat)
    (subst : EffectSubst) (acc : WriteSummary) (c : CallSite)
    (hcal : c.callee = some cid) (h : sigs.length ≤ cid) :
    (applyForeignCall sigs subst acc c).unknownExternal = true := by
  simp only [applyForeignCall, hcal, summaryOfSignature]
  rw [listGetD_ge sigs cid Signature.unknown h]
  simp [Signature.unknown, applyCall, listGetD]

theorem boundaryOrigins_external (os : OriginSet) :
    (boundaryOrigins os).any Origin.isExternal = true := by
  unfold boundaryOrigins
  split
  · assumption
  · rfl

/-- A declared mutable parameter is written across the boundary even when the
argument is a local place and the substituted `(E)` cannot write; a call that
passes the place by ownership is not. -/
theorem r1_declared_mut_param_witness :
    let subst : EffectSubst := fun i => if i = 0 then some 0 else none
    let call : CallSite := { callee := some 0, recvOrigins := none, argOrigins := [[.owned 0]] }
    let demand : ConditionalDemand := { param := 0, mayWrite := true }
    pureAllows (applyForeignCall [{ writtenParams := [0], demands := [demand] }] subst
      WriteSummary.empty call) (fun _ => false) = false ∧
    pureAllows (applyForeignCall [{ demands := [demand] }] subst
      WriteSummary.empty call) (fun _ => false) = true := by
  decide

private def fnLeaf : FnBody :=
  { direct := { writtenParams := [0], writesReceiver := false, unknownExternal := false },
    calls := [] }

private def fnMid : FnBody :=
  { direct := WriteSummary.empty,
    calls := [{ callee := some 0, recvOrigins := none, argOrigins := [[.borrowedParam 1]] }] }

private def fnRecA : FnBody :=
  { direct := WriteSummary.empty,
    calls := [{ callee := some 1, recvOrigins := none, argOrigins := [[.borrowedParam 0]] }] }

private def fnRecB : FnBody :=
  { direct := { writtenParams := [0], writesReceiver := false, unknownExternal := false },
    calls := [{ callee := some 0, recvOrigins := none, argOrigins := [[.borrowedParam 0]] }] }

theorem call_chain_and_mutual_recursion_write_witness :
    let chain := propagateFuel [fnLeaf, fnMid] 3 [WriteSummary.empty, WriteSummary.empty]
    let mutualRun := propagateFuel [fnRecA, fnRecB] 3 [WriteSummary.empty, WriteSummary.empty]
    (listGetD chain 1 WriteSummary.empty).writtenParams = [1] ∧
    (listGetD mutualRun 0 WriteSummary.empty).writtenParams = [0] ∧
    pureAllows (listGetD mutualRun 0 WriteSummary.empty) (fun i => decide (i = 0)) = false := by
  decide

/-! ## ProofLifetimes theorems -/

private theorem enclosesFuel_refl (t : ScopeTree) (fuel s : Nat) :
    enclosesFuel t fuel s s = true := by
  cases fuel with
  | zero => simp [enclosesFuel]
  | succ f => simp [enclosesFuel]

private theorem enclosesFuel_mono (t : ScopeTree) {f1 f2 : Nat} (hle : f1 ≤ f2)
    (outer inner : Nat) (h : enclosesFuel t f1 outer inner = true) :
    enclosesFuel t f2 outer inner = true := by
  induction f1 generalizing f2 inner with
  | zero =>
      simp only [enclosesFuel, decide_eq_true_eq] at h
      subst h
      exact enclosesFuel_refl t f2 outer
  | succ k ih =>
      cases f2 with
      | zero => cases hle
      | succ k2 =>
          unfold enclosesFuel at h ⊢
          split at h
          · rename_i heq
            simp [heq]
          · rename_i hne
            simp only [hne, ↓reduceIte]
            cases hp : parentOf t inner with
            | none => rw [hp] at h; cases h
            | some p =>
                rw [hp] at h
                exact ih (Nat.le_of_succ_le_succ hle) p h

private theorem enclosesFuel_le_of_wf (t : ScopeTree) (hwf : ScopeWF t)
    (fuel outer inner : Nat) (hin : inner < t.parent.size)
    (h : enclosesFuel t fuel outer inner = true) :
    outer ≤ inner := by
  induction fuel generalizing inner with
  | zero =>
      simp only [enclosesFuel, decide_eq_true_eq] at h
      subst h
      exact Nat.le_refl outer
  | succ k ih =>
      unfold enclosesFuel at h
      split at h
      · rename_i heq
        subst heq
        exact Nat.le_refl outer
      · cases hp : parentOf t inner with
        | none => rw [hp] at h; cases h
        | some p =>
            rw [hp] at h
            unfold parentOf at hp
            cases hget : t.parent[inner]? with
            | none => rw [hget] at hp; cases hp
            | some mp =>
                rw [hget] at hp
                have hpEq : mp = some p := hp
                rw [hpEq] at hget
                have hlt : p < inner := hwf inner hin p hget
                have hpin : p < t.parent.size := Nat.lt_trans hlt hin
                exact Nat.le_trans (ih p hpin h) (Nat.le_of_lt hlt)

private theorem enclosesFuel_enough_of_wf (t : ScopeTree) (hwf : ScopeWF t)
    (fuel outer inner : Nat) (hin : inner < t.parent.size)
    (h : enclosesFuel t fuel outer inner = true) :
    enclosesFuel t inner outer inner = true := by
  induction fuel generalizing inner with
  | zero =>
      simp only [enclosesFuel, decide_eq_true_eq] at h
      subst h
      exact enclosesFuel_refl t outer outer
  | succ k ih =>
      unfold enclosesFuel at h
      split at h
      · rename_i heq
        subst heq
        exact enclosesFuel_refl t outer outer
      · rename_i hne
        cases hp : parentOf t inner with
        | none => rw [hp] at h; cases h
        | some p =>
            rw [hp] at h
            unfold parentOf at hp
            cases hget : t.parent[inner]? with
            | none => rw [hget] at hp; cases hp
            | some mp =>
                rw [hget] at hp
                have hpEq : mp = some p := hp
                rw [hpEq] at hget
                have hlt : p < inner := hwf inner hin p hget
                have hpin : p < t.parent.size := Nat.lt_trans hlt hin
                have hrec := ih p hpin h
                cases inner with
                | zero => cases hlt
                | succ m =>
                    have hpm : p ≤ m := Nat.le_of_lt_succ hlt
                    unfold enclosesFuel
                    simp only [hne, ↓reduceIte]
                    have hp' : parentOf t (m + 1) = some p := by
                      unfold parentOf
                      rw [hget]
                    rw [hp']
                    exact enclosesFuel_mono t hpm outer p hrec

private theorem enclosesFuel_trans_step (t : ScopeTree)
    (f1 f2 a b c : Nat)
    (h1 : enclosesFuel t f1 a b = true)
    (h2 : enclosesFuel t f2 b c = true) :
    enclosesFuel t (f1 + f2) a c = true := by
  induction f2 generalizing c with
  | zero =>
      simp only [enclosesFuel, decide_eq_true_eq] at h2
      subst h2
      exact h1
  | succ k ih =>
      unfold enclosesFuel at h2
      split at h2
      · rename_i heq
        subst heq
        exact enclosesFuel_mono t (Nat.le_add_right f1 (k + 1)) a b h1
      · cases hp : parentOf t c with
        | none => rw [hp] at h2; cases h2
        | some p =>
            rw [hp] at h2
            change enclosesFuel t ((f1 + k) + 1) a c = true
            unfold enclosesFuel
            split
            · rfl
            · rw [hp]
              exact ih p h2

theorem encloses_refl (t : ScopeTree) (s : Nat) :
    encloses t s s = true :=
  enclosesFuel_refl t t.parent.size s

theorem encloses_parent (t : ScopeTree)
    {s p : Nat} (hs : s < t.parent.size) (hp : parentOf t s = some p) :
    encloses t p s = true := by
  unfold encloses
  cases hsize : t.parent.size with
  | zero => rw [hsize] at hs; cases hs
  | succ m =>
      unfold enclosesFuel
      split
      · rfl
      · rw [hp]
        exact enclosesFuel_refl t m p

theorem encloses_trans (t : ScopeTree) (hwf : ScopeWF t)
    {a b c : Nat} (hc : c < t.parent.size)
    (hab : encloses t a b = true) (hbc : encloses t b c = true) :
    encloses t a c = true := by
  have hsum := enclosesFuel_trans_step t t.parent.size t.parent.size a b c hab hbc
  have htight := enclosesFuel_enough_of_wf t hwf (t.parent.size + t.parent.size) a c hc hsum
  exact enclosesFuel_mono t (Nat.le_of_lt hc) a c htight

theorem encloses_antisymm (t : ScopeTree) (hwf : ScopeWF t)
    {a b : Nat} (ha : a < t.parent.size) (hb : b < t.parent.size)
    (hab : encloses t a b = true) (hba : encloses t b a = true) :
    a = b := by
  have h1 : a ≤ b := enclosesFuel_le_of_wf t hwf t.parent.size a b hb hab
  have h2 : b ≤ a := enclosesFuel_le_of_wf t hwf t.parent.size b a ha hba
  exact Nat.le_antisymm h1 h2

theorem globalConst_always_allowed (t : ScopeTree) (rootScope : Nat) :
    invariantRefAllowed t rootScope .globalConst = true := rfl

theorem enumSymbol_always_allowed (t : ScopeTree) (rootScope : Nat) :
    invariantRefAllowed t rootScope .enumSymbol = true := rfl

theorem temporary_always_allowed (t : ScopeTree) (rootScope : Nat) :
    invariantRefAllowed t rootScope .temporary = true := rfl

theorem same_scope_allowed (t : ScopeTree) (rootScope : Nat) :
    invariantRefAllowed t rootScope (.lexical rootScope) = true :=
  encloses_refl t rootScope

theorem inner_scope_rejected (t : ScopeTree) (hwf : ScopeWF t)
    {rootScope innerScope : Nat}
    (hroot : rootScope < t.parent.size)
    (hgt : rootScope < innerScope) :
    invariantRefAllowed t rootScope (.lexical innerScope) = false := by
  cases h : invariantRefAllowed t rootScope (.lexical innerScope) with
  | false => rfl
  | true =>
      have hle : innerScope ≤ rootScope :=
        enclosesFuel_le_of_wf t hwf t.parent.size innerScope rootScope hroot h
      exact absurd hgt (Nat.not_lt_of_ge hle)

theorem shadow_inner_scope_rejected (t : ScopeTree) (hwf : ScopeWF t)
    {rootScope innerScope : Nat}
    (hroot : rootScope < t.parent.size)
    (hinner : innerScope < t.parent.size)
    (hpar : parentOf t innerScope = some rootScope) :
    invariantRefAllowed t rootScope (.lexical innerScope) = false := by
  unfold parentOf at hpar
  cases hget : t.parent[innerScope]? with
  | none => rw [hget] at hpar; cases hpar
  | some mp =>
      rw [hget] at hpar
      have hpEq : mp = some rootScope := hpar
      rw [hpEq] at hget
      have hlt : rootScope < innerScope := hwf innerScope hinner rootScope hget
      exact inner_scope_rejected t hwf hroot hlt

theorem invariantValid_iff (t : ScopeTree) (rootScope : Nat)
    (refs : List BindingScope) :
    invariantValid t rootScope refs = true ↔
      ∀ b ∈ refs, invariantRefAllowed t rootScope b = true :=
  all_eq_true_iff (invariantRefAllowed t rootScope) refs

private def scenarioTree : ScopeTree :=
  -- 0 = module, 1 = scenario root, 2 = inner if/arena block
  { parent := #[none, some 0, some 1] }

theorem nested_arena_and_root_invariant_witness :
    invariantValid scenarioTree 1 [.globalConst, .enumSymbol, .temporary, .lexical 0, .lexical 1] = true ∧
    invariantRefAllowed scenarioTree 1 (.lexical 2) = false ∧
    invariantValid scenarioTree 1 [.lexical 1, .lexical 2] = false := by
  decide

end Formal.Proofs.WriteProof
