import Formal.Spec.Capabilities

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

private theorem isEquatable_subst_sound (ty : Ty) (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true)
    (hEq : ty.isEquatable env = true) :
    (ty.subst sub).isEquatable env' = true := by
  induction ty with
  | int | float | bool | char | str | decimal | range | resource | addr
  | span _ | mutSpan _ =>
    simp [Ty.subst, Ty.isEquatable]
  | unit | arena | cause | ref _ | mutRef _ | ptr _ | mutPtr _ | fnTy _ _ | cell =>
    simp [Ty.isEquatable] at hEq
  | var id =>
    exact hSub id .equatable hEq
  | list t ih | opt t ih =>
    exact ih hEq
  | map _ k v ihk ihv =>
    simp only [Ty.isEquatable, Bool.and_eq_true] at hEq
    simp only [Ty.subst, Ty.isEquatable, Bool.and_eq_true]
    exact ⟨ihk hEq.1, ihv hEq.2⟩

private theorem isCopyable_subst_sound (ty : Ty) (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true)
    (hCopy : ty.isCopyable env = true) :
    (ty.subst sub).isCopyable env' = true := by
  induction ty with
  | int | float | bool | char | decimal | range | resource | addr =>
    simp [Ty.subst, Ty.isCopyable]
  | str | unit | arena | cause | list _ | map _ _ _ | ref _ | mutRef _
  | ptr _ | mutPtr _ | span _ | mutSpan _ | cell =>
    simp [Ty.isCopyable] at hCopy
  | fnTy nc ret _ =>
    simpa [Ty.subst, Ty.isCopyable] using hCopy
  | opt t ih =>
    exact ih hCopy
  | var id =>
    exact hSub id .copyable hCopy

private theorem isPrintable_subst_sound (ty : Ty) (env env' : Nat → Caps) (sub : Nat → Ty)
    (hSub : ∀ v c, (env v).has c = true → (sub v).hasCapability c env' = true)
    (hPr : ty.isPrintable env = true) :
    (ty.subst sub).isPrintable env' = true := by
  induction ty with
  | int | float | bool | char | str | decimal | range | cause | resource
  | fnTy _ _ | addr =>
    simp [Ty.subst, Ty.isPrintable]
  | unit | arena | opt _ | ptr _ | mutPtr _ | span _ | mutSpan _ | cell =>
    simp [Ty.isPrintable] at hPr
  | var id =>
    exact hSub id .printable hPr
  | list t ih =>
    exact ih hPr
  | ref t ih =>
    exact ih hPr
  | map _ k v ihk ihv =>
    simp only [Ty.isPrintable, Bool.and_eq_true] at hPr
    simp only [Ty.subst, Ty.isPrintable, Bool.and_eq_true]
    exact ⟨ihk hPr.1, ihv hPr.2⟩
  | mutRef inner ih =>
    cases inner with
    | list t =>
      simp only [Ty.isPrintable, Ty.isMutRefPrintableHead, Bool.true_and] at hPr
      simp only [Ty.subst, Ty.isPrintable, Ty.isMutRefPrintableHead, Bool.true_and]
      exact ih hPr
    | map _ k v =>
      simp only [Ty.isPrintable, Ty.isMutRefPrintableHead, Bool.true_and] at hPr ⊢
      exact ih hPr
    | int | float | bool | char | str | decimal | unit | range | arena | cause
    | resource | opt _ | ref _ | mutRef _ | ptr _ | mutPtr _ | span _ | mutSpan _
    | fnTy _ _ | cell | addr | var _ =>
      simp [Ty.isPrintable, Ty.isMutRefPrintableHead] at hPr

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
      exact hSub id .ordered hCap
    | bool | unit | range | arena | cause | resource | list _ | map _ _ _ | opt _
    | ref _ | mutRef _ | ptr _ | mutPtr _ | span _ | mutSpan _ | fnTy _ _ | cell | addr =>
      simp [Ty.hasCapability, Ty.isOrdered] at hCap
  | equatable =>
    exact isEquatable_subst_sound ty env env' sub hSub hCap
  | copyable =>
    exact isCopyable_subst_sound ty env env' sub hSub hCap
  | printable =>
    exact isPrintable_subst_sound ty env env' sub hSub hCap

/-- Identity substitution leaves every type unchanged. -/
theorem subst_id (ty : Ty) : ty.subst Ty.var = ty := by
  induction ty with
  | int | float | bool | char | str | decimal | unit | range | arena | cause
  | resource | cell | addr | var _ => rfl
  | list t ih | opt t ih | ref t ih | mutRef t ih | ptr t ih | mutPtr t ih
  | span t ih | mutSpan t ih | fnTy _ t ih =>
    simp [Ty.subst, ih]
  | map _ k v ihk ihv =>
    simp [Ty.subst, ihk, ihv]

/-- Substitution commutes with composition. -/
theorem subst_comp (ty : Ty) (s1 s2 : Nat → Ty) :
    (ty.subst s1).subst s2 = ty.subst (fun v => (s1 v).subst s2) := by
  induction ty with
  | int | float | bool | char | str | decimal | unit | range | arena | cause
  | resource | cell | addr | var _ => rfl
  | list t ih | opt t ih | ref t ih | mutRef t ih | ptr t ih | mutPtr t ih
  | span t ih | mutSpan t ih | fnTy _ t ih =>
    simp [Ty.subst, ih]
  | map _ k v ihk ihv =>
    simp [Ty.subst, ihk, ihv]

/-- A closed, function-free `copyable` type never holds a `Cell` owner.
The `holdsFn = false` precondition excludes `no_capture` function pointers whose
return type mentions `Cell` (see `fn_noCapture_copyable_holdsCell_caveat`). -/
theorem copyable_not_holdsCell_closed (ty : Ty) (env : Nat → Caps)
    (hClosed : ty.isClosed = true)
    (hNoFn : ty.holdsFn = false)
    (hCopy : ty.hasCapability .copyable env = true) :
    ty.holdsCell = false := by
  induction ty with
  | int | float | bool | char | decimal | range | resource | addr => rfl
  | str | unit | arena | cause | list _ | map _ _ _ | ref _ | mutRef _
  | ptr _ | mutPtr _ | span _ | mutSpan _ | cell =>
    simp [Ty.hasCapability, Ty.isCopyable] at hCopy
  | var _ =>
    simp [Ty.isClosed] at hClosed
  | fnTy _ _ _ =>
    simp [Ty.holdsFn] at hNoFn
  | opt t ih =>
    exact ih hClosed hNoFn hCopy

/-- A `no_capture` function pointer returning `Cell` is `copyable` under
`capabilities.rs:449`, while `holds_cell` (`lib.rs:15925`) recurses into its
signature and returns `true` (disallowed separately by cell placement at `lib.rs:16154`). -/
theorem fn_noCapture_copyable_holdsCell_caveat (env : Nat → Caps) :
    (Ty.fnTy true .cell).hasCapability .copyable env = true ∧
      (Ty.fnTy true .cell).holdsCell = true :=
  ⟨rfl, rfl⟩

/-- Capturing closures are never `copyable`. -/
theorem copyable_not_holdsFn_capturing (ret : Ty) (env : Nat → Caps) :
    (Ty.fnTy false ret).hasCapability .copyable env = false :=
  rfl

/-- Functions are never `equatable`. -/
theorem fn_never_equatable (nc : Bool) (ret : Ty) (env : Nat → Caps) :
    (Ty.fnTy nc ret).hasCapability .equatable env = false :=
  rfl

/-- Functions are never `ordered`. -/
theorem fn_never_ordered (nc : Bool) (ret : Ty) :
    (Ty.fnTy nc ret).isOrdered = false :=
  rfl

/-- `Ref<int>` is rejected because `int` is copied by reading. -/
theorem refIssue_rejects_scalar : refIssue .int = some .copied :=
  rfl

/-- `Ref<Cell>` is rejected because it targets a cell owner. -/
theorem refIssue_rejects_cell : refIssue .cell = some .cellOwner :=
  rfl

/-- `Ref<*int>` is rejected because it targets a pointer. -/
theorem refIssue_rejects_ptr : refIssue (.ptr .int) = some .pointer :=
  rfl

/-- `Ref<List<int>>` is allowed. -/
theorem refIssue_allows_list : refIssue (.list .int) = none :=
  rfl

/-- Nested raw pointers are rejected. -/
theorem ptrAllowed_rejects_nested_ptr :
    ptrAllowed (.ptr .int) = false ∧ ptrAllowed (.mutPtr .int) = false :=
  ⟨rfl, rfl⟩

/-- Pointers to references and functions are rejected. -/
theorem ptrAllowed_rejects_ref_and_fn :
    ptrAllowed (.ref (.list .int)) = false ∧ ptrAllowed (.fnTy true .int) = false :=
  ⟨rfl, rfl⟩

/-- Witness: `~List<T>` with `<T: equatable>` preserves `equatable` under `T ↦ int`. -/
theorem capabilities_subst_witness :
    let env : Nat → Caps := fun
      | 0 => (Caps.none).withCap .equatable
      | _ => Caps.none
    let env' : Nat → Caps := fun _ => Caps.none
    let sub : Nat → Ty := fun _ => .int
    let ty : Ty := .opt (.list (.var 0))
    ty.hasCapability .equatable env = true ∧
      (ty.subst sub).hasCapability .equatable env' = true := by
  refine ⟨rfl, ?_⟩
  apply hasCapability_subst_sound (.opt (.list (.var 0))) .equatable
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
  · rfl

end Formal.Proofs.Capabilities
