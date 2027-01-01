import Formal.Spec.Capabilities

set_option backward.match.sparseCases false

/-!
Proofs for `Formal.Capabilities`:
- Capability ordering and substitution soundness (`capabilities.rs:1-4`)
- Substitution functor laws
- Structural invariants for `copyable`, `equatable`, `ordered`, `refIssue`, and `ptrAllowed`
- Honest caveat for `fnTy true .cell` between `capabilities.rs:449` and `lib.rs:15925`
-/

namespace Formal.Proofs.Capabilities

open Formal.Capabilities

/-- Any closed ordered type is equatable. -/
theorem ordered_implies_equatable_closed (ty : Ty) (env : Nat → Caps)
    (_hClosed : ty.isClosed = true)
    (hOrd : ty.isOrdered = true) :
    ty.hasCapability .equatable env = true := by
  cases ty <;> simp [Ty.isOrdered, Ty.hasCapability, Ty.isEquatable] at hOrd ⊢

mutual
private theorem isEquatable_subst_sound (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (ty : Ty) → ty.isEquatable env = true →
    (ty.subst sub).isEquatable env' = true
  | .int, _ => by simp [Ty.subst, Ty.isEquatable]
  | .float, _ => by simp [Ty.subst, Ty.isEquatable]
  | .bool, _ => by simp [Ty.subst, Ty.isEquatable]
  | .char, _ => by simp [Ty.subst, Ty.isEquatable]
  | .str, _ => by simp [Ty.subst, Ty.isEquatable]
  | .decimal, _ => by simp [Ty.subst, Ty.isEquatable]
  | .range, _ => by simp [Ty.subst, Ty.isEquatable]
  | .resource, _ => by simp [Ty.subst, Ty.isEquatable]
  | .addr, _ => by simp [Ty.subst, Ty.isEquatable]
  | .span _, _ => by simp [Ty.subst, Ty.isEquatable]
  | .mutSpan _, _ => by simp [Ty.subst, Ty.isEquatable]
  | .unit, hEq => by simp [Ty.isEquatable] at hEq
  | .arena, hEq => by simp [Ty.isEquatable] at hEq
  | .cause, hEq => by simp [Ty.isEquatable] at hEq
  | .ref _, hEq => by simp [Ty.isEquatable] at hEq
  | .mutRef _, hEq => by simp [Ty.isEquatable] at hEq
  | .ptr _, hEq => by simp [Ty.isEquatable] at hEq
  | .mutPtr _, hEq => by simp [Ty.isEquatable] at hEq
  | .fnTy _ _ _, hEq => by simp [Ty.isEquatable] at hEq
  | .cell, hEq => by simp [Ty.isEquatable] at hEq
  | .var id, hEq => by
    simpa [Ty.subst, Ty.hasCapability] using
      hSub id .equatable (by simpa [Ty.isEquatable] using hEq)
  | .list t, hEq => by
    simpa only [Ty.subst, Ty.isEquatable] using
      isEquatable_subst_sound env env' sub hSub t (by simpa only [Ty.isEquatable] using hEq)
  | .opt t faults, hEq => by
    simp only [Ty.isEquatable, Bool.and_eq_true] at hEq
    simp only [Ty.subst, Ty.isEquatable, Bool.and_eq_true]
    exact ⟨isEquatable_subst_sound env env' sub hSub t hEq.1,
      isEquatable_subst_sound_list env env' sub hSub faults hEq.2⟩
  | .map _ k v, hEq => by
    simp only [Ty.isEquatable, Bool.and_eq_true] at hEq
    simp only [Ty.subst, Ty.isEquatable, Bool.and_eq_true]
    exact ⟨isEquatable_subst_sound env env' sub hSub k hEq.1,
      isEquatable_subst_sound env env' sub hSub v hEq.2⟩
  | .record fs, hEq => by
    simpa only [Ty.subst, Ty.isEquatable] using
      isEquatable_subst_sound_list env env' sub hSub fs hEq

private theorem isEquatable_subst_sound_list (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (fs : List Ty) → Ty.isEquatableList env fs = true →
    Ty.isEquatableList env' (Ty.substList sub fs) = true
  | [], _ => rfl
  | f :: fs, h => by
    simp only [Ty.isEquatableList, Bool.and_eq_true] at h
    simp only [Ty.substList, Ty.isEquatableList, Bool.and_eq_true]
    exact ⟨isEquatable_subst_sound env env' sub hSub f h.1,
      isEquatable_subst_sound_list env env' sub hSub fs h.2⟩
end

mutual
private theorem isCopyable_subst_sound (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (ty : Ty) → ty.isCopyable env = true →
    (ty.subst sub).isCopyable env' = true
  | .int, _ => by simp [Ty.subst, Ty.isCopyable]
  | .float, _ => by simp [Ty.subst, Ty.isCopyable]
  | .bool, _ => by simp [Ty.subst, Ty.isCopyable]
  | .char, _ => by simp [Ty.subst, Ty.isCopyable]
  | .decimal, _ => by simp [Ty.subst, Ty.isCopyable]
  | .range, _ => by simp [Ty.subst, Ty.isCopyable]
  | .resource, _ => by simp [Ty.subst, Ty.isCopyable]
  | .addr, _ => by simp [Ty.subst, Ty.isCopyable]
  | .str, hCopy => by simp [Ty.isCopyable] at hCopy
  | .unit, hCopy => by simp [Ty.isCopyable] at hCopy
  | .arena, hCopy => by simp [Ty.isCopyable] at hCopy
  | .cause, hCopy => by simp [Ty.isCopyable] at hCopy
  | .list _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .map _ _ _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .ref _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .mutRef _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .ptr _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .mutPtr _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .span _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .mutSpan _, hCopy => by simp [Ty.isCopyable] at hCopy
  | .cell, hCopy => by simp [Ty.isCopyable] at hCopy
  | .fnTy nc _ _, hCopy => by simpa [Ty.subst, Ty.isCopyable] using hCopy
  | .opt t faults, hCopy => by
    simp only [Ty.isCopyable, Bool.and_eq_true] at hCopy
    simp only [Ty.subst, Ty.isCopyable, Bool.and_eq_true]
    exact ⟨isCopyable_subst_sound env env' sub hSub t hCopy.1,
      isCopyable_subst_sound_list env env' sub hSub faults hCopy.2⟩
  | .var id, hCopy => by
    simpa [Ty.subst, Ty.hasCapability] using
      hSub id .copyable (by simpa [Ty.isCopyable] using hCopy)
  | .record fs, hCopy => by
    simpa only [Ty.subst, Ty.isCopyable] using
      isCopyable_subst_sound_list env env' sub hSub fs hCopy

private theorem isCopyable_subst_sound_list (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (fs : List Ty) → Ty.isCopyableList env fs = true →
    Ty.isCopyableList env' (Ty.substList sub fs) = true
  | [], _ => rfl
  | f :: fs, h => by
    simp only [Ty.isCopyableList, Bool.and_eq_true] at h
    simp only [Ty.substList, Ty.isCopyableList, Bool.and_eq_true]
    exact ⟨isCopyable_subst_sound env env' sub hSub f h.1,
      isCopyable_subst_sound_list env env' sub hSub fs h.2⟩
end

mutual
private theorem isPrintable_subst_sound (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (ty : Ty) → ty.isPrintable env = true →
    (ty.subst sub).isPrintable env' = true
  | .int, _ => by simp [Ty.subst, Ty.isPrintable]
  | .float, _ => by simp [Ty.subst, Ty.isPrintable]
  | .bool, _ => by simp [Ty.subst, Ty.isPrintable]
  | .char, _ => by simp [Ty.subst, Ty.isPrintable]
  | .str, _ => by simp [Ty.subst, Ty.isPrintable]
  | .decimal, _ => by simp [Ty.subst, Ty.isPrintable]
  | .range, _ => by simp [Ty.subst, Ty.isPrintable]
  | .cause, _ => by simp [Ty.subst, Ty.isPrintable]
  | .resource, _ => by simp [Ty.subst, Ty.isPrintable]
  | .fnTy _ _ _, _ => by simp [Ty.subst, Ty.isPrintable]
  | .addr, _ => by simp [Ty.subst, Ty.isPrintable]
  | .unit, hPr => by simp [Ty.isPrintable] at hPr
  | .arena, hPr => by simp [Ty.isPrintable] at hPr
  | .opt _ _, hPr => by simp [Ty.isPrintable] at hPr
  | .ptr _, hPr => by simp [Ty.isPrintable] at hPr
  | .mutPtr _, hPr => by simp [Ty.isPrintable] at hPr
  | .span _, hPr => by simp [Ty.isPrintable] at hPr
  | .mutSpan _, hPr => by simp [Ty.isPrintable] at hPr
  | .cell, hPr => by simp [Ty.isPrintable] at hPr
  | .var id, hPr => by
    simpa [Ty.subst, Ty.hasCapability] using
      hSub id .printable (by simpa [Ty.isPrintable] using hPr)
  | .list t, hPr => by
    simpa only [Ty.subst, Ty.isPrintable] using
      isPrintable_subst_sound env env' sub hSub t (by simpa only [Ty.isPrintable] using hPr)
  | .ref t, hPr => by
    simpa only [Ty.subst, Ty.isPrintable] using
      isPrintable_subst_sound env env' sub hSub t (by simpa only [Ty.isPrintable] using hPr)
  | .map _ k v, hPr => by
    simp only [Ty.isPrintable, Bool.and_eq_true] at hPr
    simp only [Ty.subst, Ty.isPrintable, Bool.and_eq_true]
    exact ⟨isPrintable_subst_sound env env' sub hSub k hPr.1,
      isPrintable_subst_sound env env' sub hSub v hPr.2⟩
  | .mutRef inner, hPr => by
    simp only [Ty.isPrintable, Ty.isMutRefPrintableHead, Bool.and_eq_true] at hPr
    simp only [Ty.subst, Ty.isPrintable, Bool.and_eq_true]
    refine ⟨?_, isPrintable_subst_sound env env' sub hSub inner hPr.2⟩
    cases inner <;> simp_all [Ty.isMutRefPrintableHead, Ty.subst]
  | .record fs, hPr => by
    simpa only [Ty.subst, Ty.isPrintable] using
      isPrintable_subst_sound_list env env' sub hSub fs hPr

private theorem isPrintable_subst_sound_list (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true) :
    (fs : List Ty) → Ty.isPrintableList env fs = true →
    Ty.isPrintableList env' (Ty.substList sub fs) = true
  | [], _ => rfl
  | f :: fs, h => by
    simp only [Ty.isPrintableList, Bool.and_eq_true] at h
    simp only [Ty.substList, Ty.isPrintableList, Bool.and_eq_true]
    exact ⟨isPrintable_subst_sound env env' sub hSub f h.1,
      isPrintable_subst_sound_list env env' sub hSub fs h.2⟩
end

/-- Main soundness theorem (`capabilities.rs:1-4`): substituting types that satisfy
every capability declared in `env` preserves every capability that held before
substitution. -/
theorem hasCapability_subst_sound (ty : Ty) (cap : Capability)
    (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true)
    (hCap : ty.hasCapability cap env = true) :
    (ty.subst sub).hasCapability cap env' = true := by
  cases cap with
  | ordered =>
    cases ty with
    | int | float | char | str | decimal =>
      simp [Ty.subst, Ty.hasCapability, Ty.isOrdered]
    | var id =>
      simpa only [Ty.subst] using hSub id .ordered hCap
    | bool | unit | range | arena | cause | resource | list _ | map _ _ _ | opt _ _ | record _
    | ref _ | mutRef _ | ptr _ | mutPtr _ | span _ | mutSpan _ | fnTy _ _ _ | cell | addr =>
      simp [Ty.hasCapability, Ty.isOrdered] at hCap
  | equatable =>
    exact isEquatable_subst_sound env env' sub hSub ty hCap
  | copyable =>
    exact isCopyable_subst_sound env env' sub hSub ty hCap
  | printable =>
    exact isPrintable_subst_sound env env' sub hSub ty hCap

mutual
private theorem subst_id_aux : (ty : Ty) → ty.subst Ty.var = ty
  | .int | .float | .bool | .char | .str | .decimal | .unit | .range | .arena
  | .cause | .resource | .cell | .addr => rfl
  | .var _ => rfl
  | .list t | .ref t | .mutRef t | .ptr t | .mutPtr t | .span t | .mutSpan t => by
    simp [Ty.subst, subst_id_aux t]
  | .map _ k v => by simp [Ty.subst, subst_id_aux k, subst_id_aux v]
  | .opt t fs => by
    simp only [Ty.subst, subst_id_aux t, substList_id_aux fs]
  | .record fs => by
    simp only [Ty.subst, substList_id_aux fs]
  | .fnTy _ ps ret => by
    simp only [Ty.subst, subst_id_aux ret, substList_id_aux ps]

private theorem substList_id_aux : (fs : List Ty) → Ty.substList Ty.var fs = fs
  | [] => rfl
  | t :: ts => by simp only [Ty.substList, subst_id_aux t, substList_id_aux ts]
end

/-- Identity substitution leaves every type unchanged. -/
theorem subst_id (ty : Ty) : ty.subst Ty.var = ty := subst_id_aux ty

mutual
private theorem subst_comp_aux (s1 s2 : Nat → Ty) : (ty : Ty) →
    (ty.subst s1).subst s2 = ty.subst (fun v => (s1 v).subst s2)
  | .int | .float | .bool | .char | .str | .decimal | .unit | .range | .arena
  | .cause | .resource | .cell | .addr | .var _ => rfl
  | .list t | .ref t | .mutRef t | .ptr t | .mutPtr t | .span t | .mutSpan t => by
    simp [Ty.subst, subst_comp_aux s1 s2 t]
  | .map _ k v => by
    simp [Ty.subst, subst_comp_aux s1 s2 k, subst_comp_aux s1 s2 v]
  | .opt t fs => by
    simp only [Ty.subst, subst_comp_aux s1 s2 t, substList_comp_aux s1 s2 fs]
  | .record fs => by
    simp only [Ty.subst, substList_comp_aux s1 s2 fs]
  | .fnTy _ ps ret => by
    simp only [Ty.subst, subst_comp_aux s1 s2 ret, substList_comp_aux s1 s2 ps]

private theorem substList_comp_aux (s1 s2 : Nat → Ty) : (fs : List Ty) →
    Ty.substList s2 (Ty.substList s1 fs) =
      Ty.substList (fun v => (s1 v).subst s2) fs
  | [] => rfl
  | t :: ts => by
    simp only [Ty.substList, subst_comp_aux s1 s2 t, substList_comp_aux s1 s2 ts]
end

/-- Substitution commutes with composition. -/
theorem subst_comp (ty : Ty) (s1 s2 : Nat → Ty) :
    (ty.subst s1).subst s2 = ty.subst (fun v => (s1 v).subst s2) :=
  subst_comp_aux s1 s2 ty

mutual
private theorem copyable_not_holdsCell_aux (env : Nat → Caps) : (ty : Ty) →
    ty.isClosed = true → ty.holdsFn = false →
    ty.hasCapability .copyable env = true → ty.holdsCell = false
  | .int, _, _, _ => by simp [Ty.holdsCell]
  | .float, _, _, _ => by simp [Ty.holdsCell]
  | .bool, _, _, _ => by simp [Ty.holdsCell]
  | .char, _, _, _ => by simp [Ty.holdsCell]
  | .decimal, _, _, _ => by simp [Ty.holdsCell]
  | .range, _, _, _ => by simp [Ty.holdsCell]
  | .resource, _, _, _ => by simp [Ty.holdsCell]
  | .addr, _, _, _ => by simp [Ty.holdsCell]
  | .str, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .unit, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .arena, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .cause, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .list _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .map _ _ _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .ref _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .mutRef _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .ptr _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .mutPtr _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .span _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .mutSpan _, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .cell, _, _, hCopy => by simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | .var _, hClosed, _, _ => by simp [Ty.isClosed] at hClosed
  | .fnTy _ _ _, _, hNoFn, _ => by simp [Ty.holdsFn] at hNoFn
  | .record _, _, _, _ => by simp [Ty.holdsCell]
  | .opt t fs, hClosed, hNoFn, hCopy => by
    simp only [Ty.isClosed, Bool.and_eq_true] at hClosed
    simp only [Ty.holdsFn, Bool.or_eq_false_iff, Bool.not_eq_true] at hNoFn
    simp only [Ty.hasCapability, Ty.isCopyable, Bool.and_eq_true] at hCopy
    simp only [Ty.holdsCell, Bool.or_eq_false_iff, Bool.not_eq_true]
    refine ⟨?_, ?_⟩
    · exact copyable_not_holdsCell_aux env t hClosed.1 hNoFn.1 hCopy.1
    · exact copyable_not_holdsCell_aux_list env fs hClosed.2 hNoFn.2 hCopy.2

private theorem copyable_not_holdsCell_aux_list (env : Nat → Caps) : (fs : List Ty) →
    Ty.isClosedList fs = true → Ty.holdsFnList fs = false →
    Ty.isCopyableList env fs = true → Ty.holdsCellList fs = false
  | [], _, _, _ => by simp [Ty.holdsCellList]
  | f :: fs, hClosed, hNoFn, hCopy => by
    simp only [Ty.isClosedList, Bool.and_eq_true] at hClosed
    simp only [Ty.holdsFnList, Bool.or_eq_false_iff, Bool.not_eq_true] at hNoFn
    simp only [Ty.isCopyableList, Bool.and_eq_true] at hCopy
    simp only [Ty.holdsCellList, Bool.or_eq_false_iff, Bool.not_eq_true]
    refine ⟨?_, ?_⟩
    · exact copyable_not_holdsCell_aux env f hClosed.1 hNoFn.1 hCopy.1
    · exact copyable_not_holdsCell_aux_list env fs hClosed.2 hNoFn.2 hCopy.2
end

/-- A closed, function-free `copyable` type never holds a `Cell` owner.
The `holdsFn = false` precondition excludes `no_capture` function pointers whose
return type mentions `Cell` (see `fn_noCapture_copyable_holdsCell_caveat`). -/
theorem copyable_not_holdsCell_closed (ty : Ty) (env : Nat → Caps)
    (hClosed : ty.isClosed = true)
    (hNoFn : ty.holdsFn = false)
    (hCopy : ty.hasCapability .copyable env = true) :
    ty.holdsCell = false :=
  copyable_not_holdsCell_aux env ty hClosed hNoFn hCopy

/-- A `no_capture` function pointer returning `Cell` is `copyable` under
`capabilities.rs:449`, while `holds_cell` (`lib.rs:15925`) recurses into its
signature and returns `true` (disallowed separately by cell placement at `lib.rs:16154`). -/
theorem fn_noCapture_copyable_holdsCell_caveat (env : Nat → Caps) :
    (Ty.fnTy true [] .cell).hasCapability .copyable env = true ∧
      (Ty.fnTy true [] .cell).holdsCell = true :=
  by simp [Ty.hasCapability, Ty.isCopyable, Ty.holdsCell]

/-- Capturing closures are never `copyable`. -/
theorem copyable_not_holdsFn_capturing (params : List Ty) (ret : Ty) (env : Nat → Caps) :
    (Ty.fnTy false params ret).hasCapability .copyable env = false :=
  by simp [Ty.hasCapability, Ty.isCopyable]

/-- Functions are never `equatable`. -/
theorem fn_never_equatable (nc : Bool) (params : List Ty) (ret : Ty) (env : Nat → Caps) :
    (Ty.fnTy nc params ret).hasCapability .equatable env = false :=
  by simp [Ty.hasCapability, Ty.isEquatable]

/-- Functions are never `ordered`. -/
theorem fn_never_ordered (nc : Bool) (params : List Ty) (ret : Ty) :
    (Ty.fnTy nc params ret).isOrdered = false :=
  rfl

/-- `Ref<int>` is rejected because `int` is copied by reading. -/
theorem refIssue_rejects_scalar : refIssue .int = some .copied :=
  by simp [refIssue, isFnHead, Ty.unwrapOptional, Ty.holdsRef, Ty.holdsPtr, Ty.holdsCell, Ty.movesWhole]

private theorem isEquatableList_true_iff (env : Nat → Caps) : (fs : List Ty) →
    Ty.isEquatableList env fs = true ↔ ∀ f ∈ fs, Ty.isEquatable env f = true
  | [] => by simp [Ty.isEquatableList]
  | f :: fs => by
    simp only [Ty.isEquatableList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [isEquatableList_true_iff env fs]

private theorem isCopyableList_true_iff (env : Nat → Caps) : (fs : List Ty) →
    Ty.isCopyableList env fs = true ↔ ∀ f ∈ fs, Ty.isCopyable env f = true
  | [] => by simp [Ty.isCopyableList]
  | f :: fs => by
    simp only [Ty.isCopyableList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [isCopyableList_true_iff env fs]

private theorem holdsCellList_of_mem {p : Ty} : (params : List Ty) →
    p ∈ params → p.holdsCell = true → Ty.holdsCellList params = true
  | [], hmem, _ => by simp at hmem
  | q :: qs, hmem, hc => by
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl h => subst h; simp [Ty.holdsCellList, hc]
    | inr h => simp only [Ty.holdsCellList, Bool.or_eq_true]; exact Or.inr (holdsCellList_of_mem qs h hc)

/-- `Ref<Cell>` is rejected because it targets a cell owner. -/
theorem refIssue_rejects_cell : refIssue .cell = some .cellOwner :=
  by simp [refIssue, isFnHead, Ty.unwrapOptional, Ty.holdsRef, Ty.holdsPtr, Ty.holdsCell]

/-- `Ref<*int>` is rejected because it targets a pointer. -/
theorem refIssue_rejects_ptr : refIssue (.ptr .int) = some .pointer :=
  by simp [refIssue, isFnHead, Ty.unwrapOptional, Ty.holdsRef, Ty.holdsPtr]

/-- `Ref<List<int>>` is allowed. -/
theorem refIssue_allows_list : refIssue (.list .int) = none :=
  by simp [refIssue, isFnHead, Ty.unwrapOptional, Ty.holdsRef, Ty.holdsPtr, Ty.holdsCell, Ty.movesWhole]

/-- Nested raw pointers are rejected. -/
theorem ptrAllowed_rejects_nested_ptr :
    ptrAllowed (.ptr .int) = false ∧ ptrAllowed (.mutPtr .int) = false :=
  by simp [ptrAllowed, Ty.holdsPtr]

/-- Pointers to references and functions are rejected. -/
theorem ptrAllowed_rejects_ref_and_fn :
    ptrAllowed (.ref (.list .int)) = false ∧ ptrAllowed (.fnTy true [] .int) = false :=
  by simp [ptrAllowed, isFnHead, Ty.unwrapOptional, Ty.holdsRef]

/-- Witness: `~List<T>` with `<T: equatable>` preserves `equatable` under `T ↦ int`. -/
theorem capabilities_subst_witness :
    let env : Nat → Caps := fun
      | 0 => (Caps.none).withCap .equatable
      | _ => Caps.none
    let env' : Nat → Caps := fun _ => Caps.none
    let sub : Nat → Ty := fun _ => .int
    let ty : Ty := .opt (.list (.var 0)) []
    ty.hasCapability .equatable env = true ∧
      (ty.subst sub).hasCapability .equatable env' = true := by
  constructor
  · simp [Ty.hasCapability, Ty.isEquatable, Ty.isEquatableList, Caps.has, Caps.withCap,
      Caps.elaborate, Caps.none]
  apply hasCapability_subst_sound (.opt (.list (.var 0)) []) .equatable
    (fun | 0 => (Caps.none).withCap .equatable | _ => Caps.none)
    (fun _ => Caps.none)
    (fun _ => .int)
  · intro v c h
    cases v with
    | zero =>
      cases c <;> simp [Caps.has, Caps.withCap, Caps.elaborate, Caps.none,
        Ty.hasCapability, Ty.isEquatable] at h ⊢
    | succ _ =>
      cases c <;> simp [Caps.has, Caps.none] at h
  · simp [Ty.hasCapability, Ty.isEquatable, Ty.isEquatableList, Caps.has, Caps.withCap,
      Caps.elaborate, Caps.none]

theorem fn_parameter_can_hold_cell (params : List Ty) (ret : Ty) (nc : Bool)
    (p : Ty) (hp : p ∈ params) (hc : p.holdsCell = true) :
    (Ty.fnTy nc params ret).holdsCell = true := by
  simp only [Ty.holdsCell, Bool.or_eq_true]
  exact Or.inl (holdsCellList_of_mem params hp hc)

theorem named_fault_requires_equatable_and_copyable (t : Ty) (faults : List Ty)
    (env : Nat → Caps) :
    ((Ty.opt t faults).isEquatable env = true ↔
      t.isEquatable env = true ∧ ∀ f ∈ faults, f.isEquatable env = true) ∧
    ((Ty.opt t faults).isCopyable env = true ↔
      t.isCopyable env = true ∧ ∀ f ∈ faults, f.isCopyable env = true) := by
  simp [Ty.isEquatable, Ty.isCopyable, isEquatableList_true_iff, isCopyableList_true_iff]

theorem refIssue_rejects_function (nc : Bool) (params : List Ty) (ret : Ty) (faults : List Ty) :
    refIssue (.opt (.fnTy nc params ret) faults) = some .function := by
  simp [refIssue, isFnHead, Ty.unwrapOptional]

end Formal.Proofs.Capabilities
