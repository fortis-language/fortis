import Formal.Spec.MachineLayout

/-!
Constructive proofs for the machine layout specification
`Formal.MachineLayout`, mirroring `fortis-codegen`'s packed layout and
`write_through`/`replace` boxing behavior.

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

private theorem slotFieldsGo_length (ks : List MachineKind) (bs : List Bool) :
    (slotFieldsGo ks bs).length = ks.length := by
  induction ks generalizing bs with
  | nil => rfl
  | cons k ks ih =>
    cases bs <;> simp only [slotFieldsGo, List.length_cons, ih]

private theorem slotFields_length (shape : MachineShape) :
    (slotFields shape).length = shape.fields.length :=
  slotFieldsGo_length shape.fields shape.boxed

private def slotElem (bs : List Bool) (i : Nat) (k : MachineKind) : MachineKind :=
  if listAt? bs i = some true then .handle else k

private theorem slotElem_nil (i : Nat) (k : MachineKind) : slotElem [] i k = k := by
  unfold slotElem
  cases i <;> rfl

private theorem slotElem_cons_zero_false (bs : List Bool) (k : MachineKind) :
    slotElem (false :: bs) 0 k = k := by
  unfold slotElem
  rfl

private theorem slotElem_cons_zero_true (bs : List Bool) (k : MachineKind) :
    slotElem (true :: bs) 0 k = .handle := by
  unfold slotElem
  rfl

private theorem slotElem_cons_succ (b : Bool) (bs : List Bool) (n : Nat) (k : MachineKind) :
    slotElem (b :: bs) (n + 1) k = slotElem bs n k := by
  unfold slotElem
  rfl

private theorem slotFieldsGo_listAt (ks : List MachineKind) (bs : List Bool)
    (i : Nat) (hi : i < ks.length) :
    listAt? (slotFieldsGo ks bs) i =
      some (slotElem bs i (match listAt? ks i with
                          | some k => k
                          | none => MachineKind.other)) := by
  induction ks generalizing bs i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons k ks ih =>
    cases bs with
    | nil =>
      cases i with
      | zero => rfl
      | succ n =>
        have hn : n < ks.length := Nat.lt_of_succ_lt_succ hi
        have h := ih [] n hn
        rw [slotElem_nil] at h
        rw [slotElem_nil]
        exact h
    | cons b bs =>
      cases i with
      | zero =>
        cases b with
        | false =>
          rw [slotElem_cons_zero_false]
          rfl
        | true =>
          rw [slotElem_cons_zero_true]
          rfl
      | succ n =>
        have hn : n < ks.length := Nat.lt_of_succ_lt_succ hi
        rw [slotElem_cons_succ]
        exact ih bs n hn

private theorem slotFields_listAt (shape : MachineShape) (i : Nat)
    (hi : i < shape.fields.length) :
    listAt? (slotFields shape) i = some (slotKind shape i) := by
  have h := slotFieldsGo_listAt shape.fields shape.boxed i hi
  obtain ⟨k, hk⟩ := listAt?_isSome_of_lt shape.fields i hi
  unfold slotFields
  rw [h]
  rw [hk]
  cases hb : listAt? shape.boxed i with
  | none =>
    have hsel : slotElem shape.boxed i k = k := by
      unfold slotElem
      rw [hb]
      rw [ite_eq_right (by decide : ¬ ((none : Option Bool) = some true))]
    have hbox : isBoxedAt shape i = false := by
      unfold isBoxedAt
      rw [hb]
    have hs : slotKind shape i = k := by
      unfold slotKind
      rw [hbox]
      simp only [Bool.false_eq_true, ite_false]
      unfold fieldKind
      rw [hk]
    rw [hsel, hs]
  | some b =>
    cases b with
    | false =>
      have hsel : slotElem shape.boxed i k = k := by
        unfold slotElem
        rw [hb]
        rw [ite_eq_right (by decide : ¬ ((some false : Option Bool) = some true))]
      have hbox : isBoxedAt shape i = false := by
        unfold isBoxedAt
        rw [hb]
      have hs : slotKind shape i = k := by
        unfold slotKind
        rw [hbox]
        simp only [Bool.false_eq_true, ite_false]
        unfold fieldKind
        rw [hk]
      rw [hsel, hs]
    | true =>
      have hsel : slotElem shape.boxed i k = .handle := by
        unfold slotElem
        rw [hb]
        rw [ite_eq_left rfl]
      have hbox : isBoxedAt shape i = true := by
        unfold isBoxedAt
        rw [hb]
      have hs : slotKind shape i = .handle := by
        unfold slotKind
        rw [hbox]
        simp only [ite_true]
      rw [hsel, hs]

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
  rw [offsetsFrom_length, slotFields_length]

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
      some (prefixSum shapes (slotFields shape) i) := by
  unfold fieldOffsets
  have hlen : i < (slotFields shape).length := by
    rw [slotFields_length]
    exact hi
  have h := offsetsFrom_listAt shapes 0 (slotFields shape) i hlen
  rw [Nat.zero_add] at h
  exact h

private theorem slotOffset_eq_prefixSum (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i < shape.fields.length) :
    slotOffset shapes shape i = prefixSum shapes (slotFields shape) i := by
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

private theorem prefixSum_slotFields_succ (shapes : List MachineShape)
    (shape : MachineShape) (i : Nat) (hi : i < shape.fields.length) :
    prefixSum shapes (slotFields shape) (i + 1) =
      prefixSum shapes (slotFields shape) i + slotSize shapes shape i := by
  have hlen : i < (slotFields shape).length := by
    rw [slotFields_length]
    exact hi
  rw [prefixSum_succ shapes (slotFields shape) i hlen]
  have hget := slotFields_listAt shape i hi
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
      prefixSum shapes (slotFields shape) (slotFields shape).length := by
  unfold recordSize
  exact (prefixSum_length_eq_sum shapes (slotFields shape)).symm

/-- Adjacent/packed fields never overlap: for `i < j`, field `i` ends at or
    before field `j` begins. -/
theorem fieldOffsets_monotone (shapes : List MachineShape) (shape : MachineShape)
    (i j : Nat) (hij : i < j) (hj : j < shape.fields.length) :
    slotOffset shapes shape i + slotSize shapes shape i ≤
      slotOffset shapes shape j := by
  have hi : i < shape.fields.length := Nat.lt_trans hij hj
  have hoffi := slotOffset_eq_prefixSum shapes shape i hi
  have hoffj := slotOffset_eq_prefixSum shapes shape j hj
  have hsucc := prefixSum_slotFields_succ shapes shape i hi
  rw [hoffi, hoffj, ← hsucc]
  have hjlen : j ≤ (slotFields shape).length := by
    rw [slotFields_length]
    exact Nat.le_of_lt hj
  have hle_i : i + 1 ≤ j := Nat.succ_le_of_lt hij
  exact prefixSum_le shapes (slotFields shape) (i + 1) j hle_i hjlen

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
  exact prefixSum_slotFields_succ shapes shape i hi0

/-- Every field's slot lies wholly inside the packed record. -/
theorem slot_within_record (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (hi : i < shape.fields.length) :
    slotOffset shapes shape i + slotSize shapes shape i ≤
      recordSize shapes shape := by
  rw [slotOffset_eq_prefixSum shapes shape i hi,
    ← prefixSum_slotFields_succ shapes shape i hi,
    recordSize_eq_prefixSum_length]
  have hjlen : (slotFields shape).length ≤ (slotFields shape).length := Nat.le_refl _
  have hi1 : i + 1 ≤ (slotFields shape).length := by
    rw [slotFields_length]
    exact Nat.succ_le_of_lt hi
  exact prefixSum_le shapes (slotFields shape) (i + 1) (slotFields shape).length hi1 hjlen

/-- A boxed field always occupies an 8-byte `Handle` slot. -/
theorem boxed_slot_is_eight (shapes : List MachineShape) (shape : MachineShape)
    (i : Nat) (_hi : i < shape.fields.length)
    (hb : isBoxedAt shape i = true) :
    slotKind shape i = .handle ∧ slotSize shapes shape i = 8 := by
  have hkind : slotKind shape i = .handle := by
    unfold slotKind
    simp only [hb, ite_true]
  refine ⟨hkind, ?_⟩
  unfold slotSize
  rw [hkind]
  dsimp only [kindSize, kindSizeFuel]

/-! ## Writes and boxing -/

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

private theorem boxIfNeeded_eq_slotKind (shape : MachineShape) (idx : Nat) :
    boxIfNeeded shape idx (fieldKind shape idx) = slotKind shape idx := by
  unfold boxIfNeeded slotKind
  rfl

/-- Boxing-if-needed the declared field kind yields exactly the machine slot
    kind, so the write fits the slot and preserves neighboring fields. -/
theorem boxIfNeeded_write_safe (shapes : List MachineShape) (shape : MachineShape)
    (idx : Nat) (hidx : idx < shape.fields.length) :
    let kind := boxIfNeeded shape idx (fieldKind shape idx)
    writeFitsSlot shapes shape idx (kindSize shapes kind) = true ∧
    writePreservesNeighbors shapes shape idx (kindSize shapes kind) := by
  dsimp only
  have hkind := boxIfNeeded_eq_slotKind shape idx
  have hsize :
      kindSize shapes (boxIfNeeded shape idx (fieldKind shape idx)) =
        slotSize shapes shape idx := by
    unfold slotSize
    rw [hkind]
  have hfit :
      writeFitsSlot shapes shape idx
        (kindSize shapes (boxIfNeeded shape idx (fieldKind shape idx))) = true := by
    rw [writeFitsSlot_iff, hsize]
    exact Nat.le_refl _
  exact ⟨hfit, writeFitsSlot_preservesNeighbors shapes shape idx _ hidx hfit⟩

private theorem storedKind_boxedEq (shape : MachineShape) (idx : Nat) :
    storedKind (isBoxedAt shape idx) (fieldKind shape idx) = slotKind shape idx := by
  unfold storedKind slotKind
  cases isBoxedAt shape idx <;> rfl

/-- With `didBox = shape.boxed[idx]` and the declared field kind, `writeSafe`
    always succeeds. -/
theorem writeSafe_boxIfNeeded (shapes : List MachineShape) (shape : MachineShape)
    (idx : Nat) (hidx : idx < shape.fields.length) :
    writeSafe shapes shape idx (fieldKind shape idx) (isBoxedAt shape idx) = true := by
  have hstored := storedKind_boxedEq shape idx
  have hsize :
      kindSize shapes (storedKind (isBoxedAt shape idx) (fieldKind shape idx)) =
        slotSize shapes shape idx := by
    unfold slotSize
    rw [hstored]
  have hfit :
      writeFitsSlot shapes shape idx
        (kindSize shapes (storedKind (isBoxedAt shape idx) (fieldKind shape idx))) = true := by
    rw [writeFitsSlot_iff, hsize]
    exact Nat.le_refl _
  have hlt : decide (idx < shape.fields.length) = true := decide_eq_true hidx
  have hbeq : (isBoxedAt shape idx == isBoxedAt shape idx) = true := by
    cases isBoxedAt shape idx <;> rfl
  unfold writeSafe
  rw [hlt, hbeq, hfit]
  rfl

/-- An unboxed write overflowing a boxed slot also breaks the immediate next
    field's slot. -/
theorem unboxed_write_corrupts_neighbor (shapes : List MachineShape)
    (shape : MachineShape) (idx : Nat) (valKind : MachineKind)
    (hidx : idx < shape.fields.length)
    (hidx1 : idx + 1 < shape.fields.length)
    (hboxed : isBoxedAt shape idx = true)
    (hbig : slotSize shapes shape idx < kindSize shapes valKind) :
    writeFitsSlot shapes shape idx (kindSize shapes valKind) = false ∧
    writeSafe shapes shape idx valKind false = false ∧
    intervalOverlap
      (slotOffset shapes shape idx)
      (slotOffset shapes shape idx + kindSize shapes valKind)
      (slotOffset shapes shape (idx + 1))
      (slotOffset shapes shape (idx + 1) + slotSize shapes shape (idx + 1)) := by
  have hbox := boxed_slot_is_eight shapes shape idx hidx hboxed
  have hpositive : 0 < slotSize shapes shape idx := by
    rw [hbox.2]
    decide
  have hnotle : ¬ kindSize shapes valKind ≤ slotSize shapes shape idx :=
    Nat.not_le.mpr hbig
  have hfitFalse :
      writeFitsSlot shapes shape idx (kindSize shapes valKind) = false := by
    unfold writeFitsSlot
    exact decide_eq_false hnotle
  have hsafeFalse :
      writeSafe shapes shape idx valKind false = false := by
    unfold writeSafe
    change (decide (idx < shape.fields.length) && ((false : Bool) == isBoxedAt shape idx) &&
      writeFitsSlot shapes shape idx (kindSize shapes valKind)) = false
    rw [hboxed, hfitFalse]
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
    boxed := [false, false, false]
    variants := []
    payloadBytes := 0 }

private def posBoxedShape : MachineShape :=
  { fields := [.int 64 true, .handle, .int 64 true]
    boxed := [false, true, false]
    variants := []
    payloadBytes := 0 }

private def posEnumShape : MachineShape :=
  { fields := []
    boxed := []
    variants := [[], [.int 64 true]]
    payloadBytes := 8 }

private def posShapes : List MachineShape :=
  [posPackedShape, posBoxedShape, posEnumShape]

/-- Positive witness: packed offsets `[0, 8, 9]`, total size 17; a boxed write
    with `didBox = true` is safe; enum variant size is tag + payload. -/
theorem machineLayout_positive_witness :
    fieldOffsets posShapes posPackedShape = [0, 8, 9] ∧
    recordSize posShapes posPackedShape = 17 ∧
    slotKind posBoxedShape 1 = .handle ∧
    slotSize posShapes posBoxedShape 1 = 8 ∧
    writeSafe posShapes posBoxedShape 1 (.maybe (.record 0)) true = true ∧
    boxIfNeeded posBoxedShape 1 (.maybe (.record 0)) = .handle ∧
    writeSafe posShapes posPackedShape 0 (.int 64 true) false = true ∧
    writeSafe posShapes posPackedShape 0 (.int 64 true) true = false ∧
    boxIfNeeded posBoxedShape 1 (fieldKind posBoxedShape 1) = slotKind posBoxedShape 1 ∧
    kindSize posShapes .decimal = 20 ∧
    kindSize posShapes .range = 17 ∧
    kindSize posShapes .closure = 16 ∧
    kindSize posShapes (.variant 2) = 9 := by
  decide

/-- Negative witness: unboxed write into a boxed field, wrong boxing decisions,
    and an out-of-range field are all rejected. -/
theorem machineLayout_negative_witness :
    writeSafe posShapes posBoxedShape 1 (.maybe (.record 0)) false = false ∧
    writeSafe posShapes posPackedShape 0 (.int 64 true) true = false ∧
    writeSafe posShapes posPackedShape 3 (.int 64 true) false = false ∧
    fieldOffsets posShapes posPackedShape = [0, 8, 9] ∧
    slotSize posShapes posPackedShape 1 = 1 := by
  decide

private def f1NodeShape : MachineShape :=
  { fields := [.int 64 true, .handle]
    boxed := [false, true]
    variants := []
    payloadBytes := 0 }

private def f1FrameShape : MachineShape :=
  { fields := [.int 64 true, .handle, .int 64 true]
    boxed := [false, true, false]
    variants := []
    payloadBytes := 0 }

private def f1Shapes : List MachineShape :=
  [f1NodeShape, f1FrameShape]

/-- F1 witness: `Node` has machine size 16 (`i64` + 8-byte boxed `next`
    handle), so `Maybe(Node)` is 17 bytes. In the tagged frame layout
    `[value: i64, next: boxed ~Node, tag: i64]` the `next` slot is at offset 8
    with size 8 and `tag` is at offset 16. Storing the 17-byte `Maybe(Node)`
    unboxed writes `[8, 25)`, strictly overlapping `tag`'s slot `[16, 24)`. -/
theorem f1_unboxed_write_corrupts_neighbor_witness :
    kindSize f1Shapes (.maybe (.record 0)) = 17 ∧
    fieldOffsets f1Shapes f1FrameShape = [0, 8, 16] ∧
    slotOffset f1Shapes f1FrameShape 1 = 8 ∧
    slotSize f1Shapes f1FrameShape 1 = 8 ∧
    slotOffset f1Shapes f1FrameShape 2 = 16 ∧
    slotSize f1Shapes f1FrameShape 1 < kindSize f1Shapes (.maybe (.record 0)) ∧
    writeFitsSlot f1Shapes f1FrameShape 1
      (kindSize f1Shapes (.maybe (.record 0))) = false ∧
    writeSafe f1Shapes f1FrameShape 1 (.maybe (.record 0)) false = false ∧
    intervalOverlap
      (slotOffset f1Shapes f1FrameShape 1)
      (slotOffset f1Shapes f1FrameShape 1 + kindSize f1Shapes (.maybe (.record 0)))
      (slotOffset f1Shapes f1FrameShape 2)
      (slotOffset f1Shapes f1FrameShape 2 + slotSize f1Shapes f1FrameShape 2) := by
  decide

/-- Query witness: the executable `queryWrite` reports offset 8, slot 8,
    value 17, which does not fit the F1 unboxed slot; with `didBox = true` it
    fits. -/
theorem queryWrite_f1_witness :
    queryWrite f1Shapes 1 1 (.maybe (.record 0)) false = (8, 8, 17, false) ∧
    queryWrite f1Shapes 1 1 (.maybe (.record 0)) true = (8, 8, 8, true) := by
  decide

end Formal.Proofs.MachineLayout
