import Formal.Spec.LayoutRec
import Formal.Proofs.Layout

/-!
Constructive proofs for the recursive type-size specification `Formal.LayoutRec`.
All theorems are proven without `Classical.choice`, `sorry`, `native_decide`, or `omega`.
-/

namespace Formal.Proofs.LayoutRec

open Formal.Layout Formal.LayoutRec

/-! ## Basic helpers (constructive, no `omega`) -/

private theorem size_add_eq_fixed_imp {a b : Size} {n : Nat}
    (h : Size.add a b = .fixed n) :
    ∃ x y, a = .fixed x ∧ b = .fixed y ∧ x + y = n ∧ x + y ≤ maxU64 := by
  cases a with
  | unknown => simp [Size.add] at h
  | dynamic =>
    cases b <;> simp [Size.add] at h
  | fixed x =>
    cases b with
    | unknown => simp [Size.add] at h
    | dynamic => simp [Size.add] at h
    | fixed y =>
      simp only [Size.add] at h
      split at h
      · rename_i hle
        exact ⟨x, y, rfl, rfl, Option.some.inj (congrArg some (Size.fixed.inj h)), hle⟩
      · simp at h

private theorem foldl_size_max_eq_fixed {xs : List Size} {acc : Size} {m : Nat}
    (h : xs.foldl (fun a p => Size.max a p) acc = .fixed m) :
    ∃ a, acc = .fixed a ∧ a ≤ m := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨m, h, Nat.le_refl m⟩
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨b, hb, hbm⟩ := ih h
    cases acc with
    | unknown =>
      cases x <;> simp [Size.max] at hb
    | dynamic =>
      cases x <;> simp [Size.max] at hb
    | fixed a =>
      cases x with
      | unknown => simp [Size.max] at hb
      | dynamic => simp [Size.max] at hb
      | fixed y =>
        simp only [Size.max] at hb
        have hEq : Nat.max a y = b := Size.fixed.inj hb
        exact ⟨a, rfl, Nat.le_trans (hEq ▸ Nat.le_max_left a y) hbm⟩

private theorem measureTy_eq_fixed_imp_valid (s : Size) (h : s = optionalSize x) :
    s.Valid := by
  rw [h]
  cases x with
  | fixed n =>
    simp only [optionalSize]
    split
    · rename_i hle
      exact hle
    · trivial
  | dynamic => trivial
  | unknown => trivial

private theorem optionalSize_valid (s : Size) : (optionalSize s).Valid :=
  measureTy_eq_fixed_imp_valid (optionalSize s) rfl

/-! ## Core theorems on `measureTy` -/

/-- 1. `measureTy` always produces a valid size (never overflows `u64`). -/
theorem measureTy_valid (t : TyDesc) : (measureTy t).Valid := by
  cases t with
  | unit => exact Nat.zero_le maxU64
  | bool => change 1 ≤ maxU64; decide
  | char => change 4 ≤ maxU64; decide
  | int bytes =>
    match bytes with
    | 1 => change 1 ≤ maxU64; decide
    | 2 => change 2 ≤ maxU64; decide
    | 4 => change 4 ≤ maxU64; decide
    | 8 => change 8 ≤ maxU64; decide
    | 16 => change 16 ≤ maxU64; decide
    | 0 => trivial
    | 3 => trivial
    | 5 => trivial
    | 6 => trivial
    | 7 => trivial
    | 9 => trivial
    | 10 => trivial
    | 11 => trivial
    | 12 => trivial
    | 13 => trivial
    | 14 => trivial
    | 15 => trivial
    | _ + 17 => trivial
  | float bytes =>
    match bytes with
    | 4 => change 4 ≤ maxU64; decide
    | 8 => change 8 ≤ maxU64; decide
    | 0 => trivial
    | 1 => trivial
    | 2 => trivial
    | 3 => trivial
    | 5 => trivial
    | 6 => trivial
    | 7 => trivial
    | _ + 9 => trivial
  | decimal => change 20 ≤ maxU64; decide
  | handle => change 8 ≤ maxU64; decide
  | resource => change 8 ≤ maxU64; decide
  | cause => change 8 ≤ maxU64; decide
  | dynamic => trivial
  | optional inner =>
    exact optionalSize_valid (measureTy inner)
  | record fields =>
    cases fields with
    | nil => exact Nat.zero_le maxU64
    | cons f rest =>
      exact Formal.Proofs.Layout.size_add_valid (measureTy f) (measureFields rest)
  | enumTy variants =>
    exact Formal.Proofs.Layout.size_add_valid _ (.fixed (tagBytes variants.length))
  | unknown => trivial

/-- 2. Optional type size delegates directly to `Formal.Layout.optionalSize`. -/
theorem measureTy_optional_eq (t : TyDesc) :
    measureTy (.optional t) = optionalSize (measureTy t) := rfl

/-- 3. Any fixed-size optional type occupies at least 9 bytes (1 tag + 8 cause slot). -/
theorem measureTy_optional_ge_nine (t : TyDesc) (n : Nat)
    (h : measureTy (.optional t) = .fixed n) : 9 ≤ n :=
  Formal.Proofs.Layout.optionalSize_least_nine (measureTy t) n h

/-- 4. An empty record has size 0. -/
theorem measureTy_record_nil :
    measureTy (.record []) = .fixed 0 := rfl

/-- 5. A non-empty record adds the head field size to the tail record size. -/
theorem measureTy_record_cons (f : TyDesc) (fs : List TyDesc) :
    measureTy (.record (f :: fs)) = Size.add (measureTy f) (measureTy (.record fs)) := rfl

/-- 6. Any field of `unknown` size forces the enclosing record's size to `unknown`. -/
theorem measureTy_record_unknown_absorbs (fs : List TyDesc) (f : TyDesc)
    (hmem : f ∈ fs) (hunk : measureTy f = .unknown) :
    measureTy (.record fs) = .unknown := by
  change measureFields fs = .unknown
  induction fs with
  | nil => cases hmem
  | cons head rest ih =>
    simp only [measureFields]
    cases hmem with
    | head =>
      rw [hunk]
      exact (Formal.Proofs.Layout.size_add_unknown_absorbs (measureFields rest)).1
    | tail _ hrest =>
      rw [ih hrest]
      exact (Formal.Proofs.Layout.size_add_unknown_absorbs (measureTy head)).2

/-- 7. An empty enum has size 0 (zero payload and zero tag bytes). -/
theorem measureTy_enum_empty :
    measureTy (.enumTy []) = .fixed 0 := by decide

/-- 8. Any fixed-size enum is at least as wide as its tag. -/
theorem measureTy_enum_ge_tag (vs : List (List TyDesc)) (n : Nat)
    (h : measureTy (.enumTy vs) = .fixed n) :
    tagBytes vs.length ≤ n := by
  simp only [measureTy, enumSize] at h
  obtain ⟨data, tag, hdata, htag, hsum, _⟩ := size_add_eq_fixed_imp h
  have htagEq : tag = tagBytes vs.length := (Size.fixed.inj htag).symm
  rw [← htagEq, ← hsum]
  exact Nat.le_add_left tag data

/-! ## Record offset theorems -/

private theorem sequenceOptions_length {xs : List (Option Nat)} {os : List Nat}
    (h : sequenceOptions xs = some os) : os.length = xs.length := by
  induction xs generalizing os with
  | nil =>
    simp only [sequenceOptions] at h
    cases Option.some.inj h
    rfl
  | cons x rest ih =>
    cases x with
    | none => simp [sequenceOptions] at h
    | some n =>
      simp only [sequenceOptions] at h
      cases hrest : sequenceOptions rest with
      | none =>
        rw [hrest] at h
        simp at h
      | some ns =>
        rw [hrest] at h
        cases Option.some.inj h
        simp only [List.length_cons]
        exact congrArg Nat.succ (ih hrest)

private theorem sequenceOptions_listAt? {xs : List (Option Nat)} {os : List Nat}
    (h : sequenceOptions xs = some os) (i o : Nat)
    (hi : listAt? os i = some o) : listAt? xs i = some (some o) := by
  induction xs generalizing os i with
  | nil =>
    simp only [sequenceOptions] at h
    cases Option.some.inj h
    cases i <;> simp [listAt?] at hi
  | cons x rest ih =>
    cases x with
    | none => simp [sequenceOptions] at h
    | some n =>
      simp only [sequenceOptions] at h
      cases hrest : sequenceOptions rest with
      | none =>
        rw [hrest] at h
        simp at h
      | some ns =>
        rw [hrest] at h
        cases Option.some.inj h
        cases i with
        | zero =>
          simp only [listAt?] at hi ⊢
          exact congrArg some hi
        | succ k =>
          simp only [listAt?] at hi ⊢
          exact ih hrest k hi

/-- 9. When all offsets are defined, `recordOffsets` returns one offset per field. -/
theorem recordOffsets_length (fs : List TyDesc) (os : List Nat)
    (h : recordOffsets fs = some os) : os.length = fs.length := by
  unfold recordOffsets at h
  have h1 := sequenceOptions_length h
  rw [Formal.Proofs.Layout.fieldOffsets_length, List.length_map] at h1
  exact h1

/-- 10. Adjacent fields in a fully-laid-out record do not overlap:
    if field `i` has fixed size `sz`, then field `i + 1` starts at `o_i + sz`. -/
theorem recordOffsets_non_overlapping (fs : List TyDesc) (os : List Nat)
    (i o_i o_next sz : Nat)
    (h : recordOffsets fs = some os)
    (hi : i + 1 < fs.length)
    (hsize : listAt? (fs.map measureTy) i = some (.fixed sz))
    (h_i : listAt? os i = some o_i)
    (h_next : listAt? os (i + 1) = some o_next) :
    o_i + sz = o_next := by
  unfold recordOffsets at h
  have hi' : i + 1 < (fs.map measureTy).length := by
    rw [List.length_map]
    exact hi
  exact Formal.Proofs.Layout.fieldOffsets_non_overlapping (fs.map measureTy) i o_i o_next sz hi'
    hsize (sequenceOptions_listAt? h i o_i h_i) (sequenceOptions_listAt? h (i + 1) o_next h_next)

/-! ## Concrete witnesses -/

/-- A nested struct combining scalars, an optional, an inner record, and an enum:
    `{ flag: bool, tag: enum(none, pair(i32, f64)), inner: { x: int8, y: decimal }, opt: ~i16 }`. -/
private def nestedStructWitnessTy : TyDesc :=
  .record [
    .bool,
    .enumTy [[], [.int 4, .float 8]],
    .record [.int 8, .decimal],
    .optional (.int 2)
  ]

/-- 11. Witness for recursive layout of a nested struct:
    - `bool` = 1 byte at offset 0
    - `enum` = max(0, 4 + 8) + 1 = 13 bytes at offset 1
    - `record [int 8, decimal]` = 8 + 20 = 28 bytes at offset 14
    - `optional (int 2)` = max(2, 8) + 1 = 9 bytes at offset 42
    Total size = 51 bytes. -/
theorem measureTy_nested_struct_witness :
    measureTy nestedStructWitnessTy = .fixed 51 ∧
    recordOffsets [
      .bool,
      .enumTy [[], [.int 4, .float 8]],
      .record [.int 8, .decimal],
      .optional (.int 2)
    ] = some [0, 1, 14, 42] := by
  decide

/-- Binary-doubling record: `pow2Record k` has size `2^k` bytes for `k ≤ 63`,
    and overflows `u64` to `.unknown` at `k = 64`. -/
private def pow2Record : Nat → TyDesc
  | 0 => .bool
  | k + 1 => .record [pow2Record k, pow2Record k]

private theorem two_pow_le_maxU64 (k : Nat) (hk : k ≤ 63) : 2 ^ k ≤ maxU64 := by
  have h1 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h2 : 2 ^ 63 ≤ maxU64 := by decide
  exact Nat.le_trans h1 h2

private theorem measureTy_pow2Record (k : Nat) (hk : k ≤ 63) :
    measureTy (pow2Record k) = .fixed (2 ^ k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hk' : k ≤ 63 := Nat.le_trans (Nat.le_succ k) hk
    have hpow : measureTy (pow2Record k) = .fixed (2 ^ k) := ih hk'
    change Size.add (measureTy (pow2Record k)) (Size.add (measureTy (pow2Record k)) (.fixed 0)) =
      .fixed (2 ^ (k + 1))
    rw [hpow]
    have hzero : Size.add (.fixed (2 ^ k)) (.fixed 0) = .fixed (2 ^ k) := by
      simp [Size.add, two_pow_le_maxU64 k hk']
    rw [hzero]
    have hsum : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    simp only [Size.add, hsum]
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot (two_pow_le_maxU64 (k + 1) hk))

/-- A record of size `sum_{i=0}^{k-1} 2^i = 2^k - 1` bytes. -/
private def onesRecord : Nat → TyDesc
  | 0 => .unit
  | k + 1 => .record [pow2Record k, onesRecord k]

private theorem measureTy_onesRecord (k : Nat) (hk : k ≤ 64) :
    measureTy (onesRecord k) = .fixed (2 ^ k - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hk63 : k ≤ 63 := Nat.le_of_succ_le_succ hk
    have hpow : measureTy (pow2Record k) = .fixed (2 ^ k) := measureTy_pow2Record k hk63
    have hrest : measureTy (onesRecord k) = .fixed (2 ^ k - 1) :=
      ih (Nat.le_trans (Nat.le_succ k) hk)
    change Size.add (measureTy (pow2Record k)) (Size.add (measureTy (onesRecord k)) (.fixed 0)) =
      .fixed (2 ^ (k + 1) - 1)
    rw [hpow, hrest]
    have hrest_le : 2 ^ k - 1 ≤ maxU64 :=
      Nat.le_trans (Nat.sub_le (2 ^ k) 1) (two_pow_le_maxU64 k hk63)
    have hzero : Size.add (.fixed (2 ^ k - 1)) (.fixed 0) = .fixed (2 ^ k - 1) := by
      simp [Size.add, hrest_le]
    rw [hzero]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hsum : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact (Nat.add_sub_assoc hpos (2 ^ k)).symm
    have hbound : 2 ^ (k + 1) - 1 ≤ maxU64 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hk) 1
    simp only [Size.add, hsum]
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot hbound)

/-- 12. Concrete witness where a valid fixed-size record of exactly `maxU64` bytes
    overflows to `.unknown` when wrapped in `optional`. -/
theorem measureTy_optional_overflow_unknown_witness :
    measureTy (onesRecord 64) = .fixed maxU64 ∧
    measureTy (.optional (onesRecord 64)) = .unknown := by
  have hmax : measureTy (onesRecord 64) = .fixed maxU64 := by
    simpa [maxU64] using measureTy_onesRecord 64 (Nat.le_refl 64)
  refine ⟨hmax, ?_⟩
  simp only [measureTy, hmax, optionalSize]
  have hnot : ¬ Nat.max maxU64 8 + 1 ≤ maxU64 := by decide
  rw [ite_eq_right hnot]

/-- 13. Concrete witness where a binary-doubling record overflows `u64` at depth 64. -/
theorem measureTy_record_overflow_unknown_witness :
    measureTy (pow2Record 64) = .unknown := by
  have h63 : measureTy (pow2Record 63) = .fixed (2 ^ 63) :=
    measureTy_pow2Record 63 (Nat.le_refl 63)
  change Size.add (measureTy (pow2Record 63)) (Size.add (measureTy (pow2Record 63)) (.fixed 0)) =
    .unknown
  rw [h63]
  have hle : 2 ^ 63 ≤ maxU64 := two_pow_le_maxU64 63 (Nat.le_refl 63)
  have hzero : Size.add (.fixed (2 ^ 63)) (.fixed 0) = .fixed (2 ^ 63) := by
    simp [Size.add, hle]
  rw [hzero]
  simp only [Size.add]
  have hnot : ¬ 2 ^ 63 + 2 ^ 63 ≤ maxU64 := by decide
  rw [ite_eq_right hnot]

/-- 14. Concrete witness separating `.dynamic` (`string`/`Span`/`MutSpan`)
    from `.unknown` (type variables / cycles / overflow). -/
theorem measureTy_dynamic_distinct_from_unknown_witness :
    measureTy .dynamic = .dynamic ∧
    measureTy (.optional .dynamic) = .dynamic ∧
    measureTy .unknown = .unknown ∧
    measureTy (.optional .unknown) = .unknown := by
  decide

end Formal.Proofs.LayoutRec
