import Formal.Spec.MachineLayout

/-!
Constructive proofs for the machine layout specification
`Formal.MachineLayout`, mirroring `fortis-codegen`'s packed layout and its
`write_through`/`replace` writes.

All proofs are total and constructive.
-/

namespace Formal.Proofs.MachineLayout

open Formal.MachineLayout
open Formal.Layout (listAt?)

/-! ## List helpers -/

private theorem listAt?_nil {α : Type} (n : Nat) : listAt? ([] : List α) n = none := by
  cases n <;> rfl

private theorem listAt?_isSome_of_lt {α : Type} (xs : List α) (i : Nat)
    (hi : i < xs.length) : ∃ x, listAt? xs i = some x := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ n => exact ih n (Nat.lt_of_succ_lt_succ hi)

private theorem offsetsFrom_length (shapes : List MachineShape) (acc : Nat)
    (ks : List MachineKind) :
    (offsetsFrom shapes acc ks).length = ks.length := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k ks ih => simp only [offsetsFrom, List.length_cons, ih]

private theorem fields_listAt (shape : MachineShape) (i : Nat)
    (hi : i < shape.fields.length) :
    listAt? shape.fields i = some (fieldKind shape i) := by
  obtain ⟨k, hk⟩ := listAt?_isSome_of_lt shape.fields i hi
  unfold fieldKind
  rw [hk]

/-! ## Basic kind sizes -/

/-- Every basic machine kind has the exact width computed by `fortis_codegen::kind_size`. -/
theorem kindSize_basic_bounds (shapes : List MachineShape) :
    kindSize shapes .bool = 1 ∧
    kindSize shapes .handle = 8 ∧
    kindSize shapes .decimal = 20 ∧
    kindSize shapes .range = 17 ∧
    kindSize shapes .closure = 16 ∧
    kindSize shapes .text = 8 ∧
    kindSize shapes .view = 24 ∧
    kindSize shapes .unit = 0 ∧
    kindSize shapes .other = 0 ∧
    kindSize shapes (.int 8 true) = 1 ∧
    kindSize shapes (.int 16 true) = 2 ∧
    kindSize shapes (.int 32 true) = 4 ∧
    kindSize shapes (.int 64 true) = 8 ∧
    kindSize shapes (.int 128 true) = 16 ∧
    kindSize shapes (.float 32) = 4 ∧
    kindSize shapes (.float 64) = 8 ∧
    kindSize shapes (.maybe .handle) = 9 := by
  dsimp only [kindSize, kindSizeFuel, Nat.max_def]
  decide

theorem kindSize_handle (shapes : List MachineShape) :
    kindSize shapes .handle = 8 := (kindSize_basic_bounds shapes).2.1

theorem kindSize_decimal (shapes : List MachineShape) :
    kindSize shapes .decimal = 20 := (kindSize_basic_bounds shapes).2.2.1

theorem kindSize_range (shapes : List MachineShape) :
    kindSize shapes .range = 17 := (kindSize_basic_bounds shapes).2.2.2.1

theorem kindSize_fallible (shapes : List MachineShape) (payloadBytes : Nat) :
    kindSize shapes (.fallible payloadBytes) = 1 + payloadBytes := rfl

theorem kindSize_missing_record (shapes : List MachineShape) (id : Nat)
    (h : listAt? shapes id = none) :
    kindSize shapes (.record id) = 0 := by
  simp [kindSize, kindSizeFuel, h]

theorem kindSize_missing_variant (shapes : List MachineShape) (id : Nat)
    (h : listAt? shapes id = none) :
    kindSize shapes (.variant id) = 1 := by
  simp [kindSize, kindSizeFuel, h]

/-! ## Packed field offsets -/

/-- `fieldOffsets` has one offset per record field. -/
theorem fieldOffsets_length (shapes : List MachineShape) (shape : MachineShape) :
    (fieldOffsets shapes shape).length = shape.fields.length := by
  unfold fieldOffsets
  rw [offsetsFrom_length]

private def prefixSum (shapes : List MachineShape) (ks : List MachineKind) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      match ks with
      | [] => 0
      | k :: rest => kindSize shapes k + prefixSum shapes rest n

private theorem offsetsFrom_listAt (shapes : List MachineShape) (acc : Nat)
    (ks : List MachineKind) (n : Nat) (hn : n < ks.length) :
    listAt? (offsetsFrom shapes acc ks) n =
      some (acc + prefixSum shapes ks n) := by
  induction ks generalizing acc n with
  | nil => exact absurd hn (Nat.not_lt_zero n)
  | cons k ks ih =>
    cases n with
    | zero =>
      dsimp only [offsetsFrom, listAt?]
      simp only [prefixSum, Nat.add_zero]
    | succ m =>
      have hm : m < ks.length := Nat.lt_of_succ_lt_succ hn
      simp only [offsetsFrom, listAt?]
      rw [ih (acc + kindSize shapes k) m hm]
      simp only [prefixSum, Option.some.injEq]
      rw [Nat.add_assoc]

private theorem fieldOffsets_listAt (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i < shape.fields.length) :
    listAt? (fieldOffsets shapes shape) i =
      some (prefixSum shapes shape.fields i) := by
  unfold fieldOffsets
  have hlen : i < shape.fields.length := hi
  have h := offsetsFrom_listAt shapes 0 shape.fields i hlen
  rw [Nat.zero_add] at h
  exact h

private theorem slotOffset_eq_prefixSum (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i < shape.fields.length) :
    slotOffset shapes shape i = prefixSum shapes shape.fields i := by
  unfold slotOffset
  rw [fieldOffsets_listAt shapes shape i hi]

private theorem prefixSum_succ (shapes : List MachineShape) (ks : List MachineKind)
    (i : Nat) (hi : i < ks.length) :
    prefixSum shapes ks (i + 1) =
      prefixSum shapes ks i +
        kindSize shapes (match listAt? ks i with
                          | some k => k
                          | none => .other) := by
  induction ks generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons k ks ih =>
    cases i with
    | zero =>
      dsimp only [listAt?]
      simp only [prefixSum, Nat.zero_add, Nat.add_zero]
    | succ n =>
      have hn : n < ks.length := Nat.lt_of_succ_lt_succ hi
      dsimp only [prefixSum, listAt?]
      rw [ih n hn]
      simp only [Nat.add_assoc]

private theorem prefixSum_fields_succ (shapes : List MachineShape)
    (shape : MachineShape) (i : Nat) (hi : i < shape.fields.length) :
    prefixSum shapes shape.fields (i + 1) =
      prefixSum shapes shape.fields i + slotSize shapes shape i := by
  have hlen : i < shape.fields.length := hi
  rw [prefixSum_succ shapes shape.fields i hlen]
  have hget := fields_listAt shape i hi
  rw [hget]
  rfl

private theorem prefixSum_le (shapes : List MachineShape) (ks : List MachineKind) :
    ∀ i j : Nat, i ≤ j → j ≤ ks.length →
      prefixSum shapes ks i ≤ prefixSum shapes ks j := by
  induction ks with
  | nil =>
    intro i j hij hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact Nat.le_refl 0
  | cons k ks ih =>
    intro i j hij hj
    cases i with
    | zero => exact Nat.zero_le _
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_succ_le_zero i')
      | succ j' =>
        simp only [prefixSum]
        exact Nat.add_le_add_left
          (ih i' j' (Nat.succ_le_succ_iff.mp hij) (Nat.succ_le_succ_iff.mp hj))
          (kindSize shapes k)

private theorem prefixSum_length_eq_sum (shapes : List MachineShape)
    (ks : List MachineKind) :
    prefixSum shapes ks ks.length = (ks.map (kindSize shapes)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.length_cons]
    simp only [prefixSum, List.map_cons, List.sum_cons, ih]

/-- Total record size equals the sum of its slot sizes. -/
theorem recordSize_eq_prefixSum_length (shapes : List MachineShape) (shape : MachineShape) :
    recordSize shapes shape =
      prefixSum shapes shape.fields shape.fields.length := by
  unfold recordSize
  exact (prefixSum_length_eq_sum shapes shape.fields).symm

/-- Adjacent/packed fields never overlap: for `i < j`, field `i` ends at or
    before field `j` begins. -/
theorem fieldOffsets_monotone (shapes : List MachineShape) (shape : MachineShape)
    (i j : Nat) (hij : i < j) (hj : j < shape.fields.length) :
    slotOffset shapes shape i + slotSize shapes shape i ≤
      slotOffset shapes shape j := by
  have hi : i < shape.fields.length := Nat.lt_trans hij hj
  have hoffi := slotOffset_eq_prefixSum shapes shape i hi
  have hoffj := slotOffset_eq_prefixSum shapes shape j hj
  have hsucc := prefixSum_fields_succ shapes shape i hi
  rw [hoffi, hoffj, ← hsucc]
  have hjlen : j ≤ shape.fields.length := Nat.le_of_lt hj
  have hle_i : i + 1 ≤ j := Nat.succ_le_of_lt hij
  exact prefixSum_le shapes shape.fields (i + 1) j hle_i hjlen

theorem slots_disjoint (shapes : List MachineShape) (shape : MachineShape)
    (i j : Nat) (hij : i < j) (hj : j < shape.fields.length) :
    slotOffset shapes shape i + slotSize shapes shape i ≤
      slotOffset shapes shape j :=
  fieldOffsets_monotone shapes shape i j hij hj

theorem slotRanges_disjoint (shapes : List MachineShape) (shape : MachineShape)
    (i j : Nat) (hij : i < j) (hj : j < shape.fields.length) :
    ¬ intervalOverlap
      (slotOffset shapes shape i)
      (slotOffset shapes shape i + slotSize shapes shape i)
      (slotOffset shapes shape j)
      (slotOffset shapes shape j + slotSize shapes shape j) := by
  intro hov
  have hdisj := slots_disjoint shapes shape i j hij hj
  exact (Nat.not_le.mpr hov.2) hdisj

theorem slotOffset_succ (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i + 1 < shape.fields.length) :
    slotOffset shapes shape (i + 1) =
      slotOffset shapes shape i + slotSize shapes shape i := by
  have hi0 : i < shape.fields.length := Nat.lt_of_succ_lt hi
  rw [slotOffset_eq_prefixSum shapes shape i hi0,
    slotOffset_eq_prefixSum shapes shape (i + 1) hi]
  exact prefixSum_fields_succ shapes shape i hi0

/-- Every field's slot lies wholly inside the packed record. -/
theorem slot_within_record (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i < shape.fields.length) :
    slotOffset shapes shape i + slotSize shapes shape i ≤
      recordSize shapes shape := by
  rw [slotOffset_eq_prefixSum shapes shape i hi,
    ← prefixSum_fields_succ shapes shape i hi,
    recordSize_eq_prefixSum_length]
  have hjlen : shape.fields.length ≤ shape.fields.length := Nat.le_refl _
  have hi1 : i + 1 ≤ shape.fields.length := Nat.succ_le_of_lt hi
  exact prefixSum_le shapes shape.fields (i + 1) shape.fields.length hi1 hjlen

/-! ## Writes -/

theorem writeFitsSlot_iff (shapes : List MachineShape) (shape : MachineShape)
    (idx valBytes : Nat) :
    writeFitsSlot shapes shape idx valBytes = true ↔
      valBytes ≤ slotSize shapes shape idx := by
  simp [writeFitsSlot]

theorem writeFitsSlot_preservesNeighbors (shapes : List MachineShape)
    (shape : MachineShape) (idx valBytes : Nat)
    (hidx : idx < shape.fields.length)
    (hfit : writeFitsSlot shapes shape idx valBytes = true) :
    writePreservesNeighbors shapes shape idx valBytes := by
  intro j hj hne hov
  have hle : valBytes ≤ slotSize shapes shape idx :=
    (writeFitsSlot_iff shapes shape idx valBytes).mp hfit
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj := slots_disjoint shapes shape j idx hlt hidx
    exact (Nat.not_le.mpr hov.1) hdisj
  · have hdisj := slots_disjoint shapes shape idx j hgt hj
    have hbound : slotOffset shapes shape idx + valBytes ≤
        slotOffset shapes shape j :=
      Nat.le_trans (Nat.add_le_add_left hle (slotOffset shapes shape idx)) hdisj
    exact (Nat.not_le.mpr hov.2) hbound

/-- Writing a value of the declared field kind fits the slot and preserves
    neighboring fields. -/
theorem declared_write_safe (shapes : List MachineShape) (shape : MachineShape)
    (idx : Nat) (hidx : idx < shape.fields.length) :
    writeSafe shapes shape idx (fieldKind shape idx) = true ∧
    writePreservesNeighbors shapes shape idx
      (kindSize shapes (fieldKind shape idx)) := by
  have hfit :
      writeFitsSlot shapes shape idx
        (kindSize shapes (fieldKind shape idx)) = true :=
    (writeFitsSlot_iff shapes shape idx _).mpr (Nat.le_refl _)
  refine ⟨?_, writeFitsSlot_preservesNeighbors shapes shape idx _ hidx hfit⟩
  unfold writeSafe
  rw [decide_eq_true hidx, hfit]
  rfl

/-- A write wider than its slot also breaks the immediate next field's
    slot. -/
theorem oversized_write_corrupts_neighbor (shapes : List MachineShape)
    (shape : MachineShape) (idx : Nat) (valKind : MachineKind)
    (hidx1 : idx + 1 < shape.fields.length)
    (hpositive : 0 < slotSize shapes shape idx)
    (hbig : slotSize shapes shape idx < kindSize shapes valKind) :
    writeFitsSlot shapes shape idx (kindSize shapes valKind) = false ∧
    writeSafe shapes shape idx valKind = false ∧
    intervalOverlap
      (slotOffset shapes shape idx)
      (slotOffset shapes shape idx + kindSize shapes valKind)
      (slotOffset shapes shape (idx + 1))
      (slotOffset shapes shape (idx + 1) + slotSize shapes shape (idx + 1)) := by
  have hnotle : ¬ kindSize shapes valKind ≤ slotSize shapes shape idx :=
    Nat.not_le.mpr hbig
  have hfitFalse :
      writeFitsSlot shapes shape idx (kindSize shapes valKind) = false := by
    unfold writeFitsSlot
    exact decide_eq_false hnotle
  have hsafeFalse : writeSafe shapes shape idx valKind = false := by
    unfold writeSafe
    rw [hfitFalse]
    simp only [Bool.and_false]
  refine ⟨hfitFalse, hsafeFalse, ?_, ?_⟩
  · -- next field starts at or after the end of this slot
    have hsucc := slotOffset_succ shapes shape idx hidx1
    rw [hsucc]
    have hlt :
        slotOffset shapes shape idx <
          (slotOffset shapes shape idx + slotSize shapes shape idx) +
            slotSize shapes shape (idx + 1) := by
      have hbase : 0 < slotSize shapes shape idx + slotSize shapes shape (idx + 1) :=
        Nat.lt_of_lt_of_le hpositive (Nat.le_add_right _ _)
      have h0 := Nat.add_lt_add_left hbase (slotOffset shapes shape idx)
      simpa [Nat.add_assoc] using h0
    exact hlt
  · rw [slotOffset_succ shapes shape idx hidx1]
    exact Nat.add_lt_add_left hbig (slotOffset shapes shape idx)

/-! ## Concrete witnesses -/

private def posPackedShape : MachineShape :=
  { fields := [.int 64 true, .bool, .int 64 true]
    variants := []
    payloadBytes := 0 }

private def posEnumShape : MachineShape :=
  { fields := []
    variants := [[], [.int 64 true]]
    payloadBytes := 8 }

/-- `entity Node { value as int; next as ~Node; tag as int; }` -/
private def posNodeShape : MachineShape :=
  { fields := [.int 64 true, .maybe .handle, .int 64 true]
    variants := []
    payloadBytes := 0 }

private def posShapes : List MachineShape :=
  [posPackedShape, posEnumShape, posNodeShape]

/-- Positive witness: packed offsets `[0, 8, 9]`, total size 17; the recursive
    field of an entity takes 9 bytes in place; enum size is tag + payload. -/
theorem machineLayout_positive_witness :
    fieldOffsets posShapes posPackedShape = [0, 8, 9] ∧
    recordSize posShapes posPackedShape = 17 ∧
    fieldOffsets posShapes posNodeShape = [0, 8, 17] ∧
    recordSize posShapes posNodeShape = 25 ∧
    writeSafe posShapes posNodeShape 1 (.maybe .handle) = true ∧
    writeSafe posShapes posPackedShape 0 (.int 64 true) = true ∧
    kindSize posShapes .decimal = 20 ∧
    kindSize posShapes .range = 17 ∧
    kindSize posShapes .closure = 16 ∧
    kindSize posShapes (.variant 1) = 9 := by
  decide

/-- Negative witness: a write wider than the slot and an out-of-range field
    are rejected. Storing a whole 17-byte record into the 9-byte field writes
    `[8, 25)` and overlaps the next slot `[17, 25)`. -/
theorem machineLayout_negative_witness :
    writeSafe posShapes posNodeShape 1 (.record 0) = false ∧
    writeSafe posShapes posPackedShape 3 (.int 64 true) = false ∧
    intervalOverlap
      (slotOffset posShapes posNodeShape 1)
      (slotOffset posShapes posNodeShape 1 + kindSize posShapes (.record 0))
      (slotOffset posShapes posNodeShape 2)
      (slotOffset posShapes posNodeShape 2 + slotSize posShapes posNodeShape 2) := by
  decide

/-- Query witness: `queryWrite` reports the offset, the slot and the value
    size, and whether the value fits. -/
theorem queryWrite_witness :
    queryWrite posShapes 2 1 (.record 0) = (8, 9, 17, false) ∧
    queryWrite posShapes 2 1 (.maybe .handle) = (8, 9, 9, true) := by
  decide

end Formal.Proofs.MachineLayout
