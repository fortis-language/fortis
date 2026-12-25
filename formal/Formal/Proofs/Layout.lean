import Formal.Spec.Layout

namespace Formal.Proofs.Layout

open Formal.Layout

set_option maxRecDepth 4096

theorem size_add_comm (a b : Size) : Size.add a b = Size.add b a := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y =>
      simp only [Size.add]
      rw [Nat.add_comm x y]
    | dynamic => rfl
    | unknown => rfl
  | dynamic =>
    cases b with
    | fixed y => rfl
    | dynamic => rfl
    | unknown => rfl
  | unknown =>
    cases b with
    | fixed y => rfl
    | dynamic => rfl
    | unknown => rfl

theorem size_add_zero_left (s : Size) (hs : s.Valid) :
    Size.add (.fixed 0) s = s := by
  cases s with
  | fixed n =>
    simp only [Size.Valid] at hs
    simp [Size.add, hs]
  | dynamic => rfl
  | unknown => rfl

theorem size_add_unknown_absorbs (s : Size) :
    Size.add .unknown s = .unknown ∧ Size.add s .unknown = .unknown := by
  cases s <;> simp [Size.add]

theorem size_add_valid (a b : Size) : (Size.add a b).Valid := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y =>
      simp only [Size.add]
      split
      · rename_i h
        exact h
      · trivial
    | dynamic => trivial
    | unknown => trivial
  | dynamic =>
    cases b with
    | fixed y => trivial
    | dynamic => trivial
    | unknown => trivial
  | unknown =>
    cases b with
    | fixed y => trivial
    | dynamic => trivial
    | unknown => trivial

theorem size_max_comm (a b : Size) : Size.max a b = Size.max b a := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y =>
      simp [Size.max, Nat.max_comm]
    | dynamic => rfl
    | unknown => rfl
  | dynamic =>
    cases b with
    | fixed y => rfl
    | dynamic => rfl
    | unknown => rfl
  | unknown =>
    cases b with
    | fixed y => rfl
    | dynamic => rfl
    | unknown => rfl

theorem size_max_idemp (s : Size) : Size.max s s = s := by
  cases s with
  | fixed n =>
    simp only [Size.max]
    exact congrArg Size.fixed (Nat.max_self n)
  | dynamic => rfl
  | unknown => rfl

theorem size_max_assoc (a b c : Size) :
    Size.max (Size.max a b) c = Size.max a (Size.max b c) := by
  cases a with
  | fixed x =>
    cases b with
    | fixed y =>
      cases c with
      | fixed z =>
        simp [Size.max, Nat.max_assoc]
      | dynamic => rfl
      | unknown => rfl
    | dynamic =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
    | unknown =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
  | dynamic =>
    cases b with
    | fixed y =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
    | dynamic =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
    | unknown =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
  | unknown =>
    cases b with
    | fixed y =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
    | dynamic =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl
    | unknown =>
      cases c with
      | fixed z => rfl
      | dynamic => rfl
      | unknown => rfl

theorem tagBytes_sufficient (v : Nat) (hv : v ≤ 2 ^ 32) :
    v ≤ 2 ^ (8 * tagBytes v) := by
  by_cases h1 : v ≤ 1
  · have ht : tagBytes v = 0 := by simp [tagBytes, h1]
    rw [ht]
    have hpow : (2 : Nat) ^ (8 * 0) = 1 := by decide
    rw [hpow]
    exact h1
  · by_cases h256 : v ≤ 256
    · have ht : tagBytes v = 1 := by simp [tagBytes, h1, h256]
      rw [ht]
      have hpow : (2 : Nat) ^ (8 * 1) = 256 := by decide
      rw [hpow]
      exact h256
    · by_cases h65536 : v ≤ 65536
      · have ht : tagBytes v = 2 := by simp [tagBytes, h1, h256, h65536]
        rw [ht]
        have hpow : (2 : Nat) ^ (8 * 2) = 65536 := by decide
        rw [hpow]
        exact h65536
      · have ht : tagBytes v = 4 := by simp [tagBytes, h1, h256, h65536]
        rw [ht]
        have hpow : (2 : Nat) ^ (8 * 4) = 2 ^ 32 := by decide
        rw [hpow]
        exact hv

theorem tagBytes_boundaries :
    tagBytes 0 = 0 ∧ tagBytes 1 = 0 ∧ tagBytes 2 = 1 ∧
    tagBytes 256 = 1 ∧ tagBytes 257 = 2 ∧ tagBytes 65535 = 2 ∧
    tagBytes 65536 = 2 ∧ tagBytes 65537 = 4 := by decide

theorem optionalSize_least_nine (s : Size) (n : Nat)
    (h : optionalSize s = .fixed n) : 9 ≤ n := by
  cases s with
  | fixed m =>
    simp only [optionalSize] at h
    split at h
    · rename_i hle
      injection h with h'
      have hmax : 8 ≤ Nat.max m 8 := Nat.le_max_right m 8
      rw [← h']
      exact Nat.succ_le_succ hmax
    · rename_i hle
      simp at h
  | dynamic => simp [optionalSize, Size.add] at h
  | unknown => simp [optionalSize, Size.add] at h

theorem fieldOffsetsFrom_length (start : Option Nat) (fs : List Size) :
    (fieldOffsetsFrom start fs).length = fs.length := by
  induction fs generalizing start with
  | nil => rfl
  | cons s rest ih =>
    cases start with
    | none => simp [fieldOffsetsFrom, ih]
    | some a => simp [fieldOffsetsFrom, ih]

private theorem fieldOffsetsFrom_none_get (fs : List Size) (j : Nat)
    (hj : j < fs.length) :
    listAt? (fieldOffsetsFrom none fs) j = some none := by
  induction fs generalizing j with
  | nil => simp at hj
  | cons s rest ih =>
    cases j with
    | zero => rfl
    | succ k =>
      change listAt? (fieldOffsetsFrom none rest) k = some none
      refine ih k ?_
      have hk : k + 1 < rest.length + 1 := by simpa using hj
      exact Nat.lt_of_succ_lt_succ hk

private theorem fieldOffsetsFrom_none_sticky (start : Option Nat) (fs : List Size)
    (i j : Nat) (hij : i < j)
    (hj : j < (fieldOffsetsFrom start fs).length)
    (hi : listAt? (fieldOffsetsFrom start fs) i = some none) :
    listAt? (fieldOffsetsFrom start fs) j = some none := by
  revert start i j
  induction fs with
  | nil =>
    intro start i j hij hj hi
    cases start with
    | none => simp [fieldOffsetsFrom] at hj
    | some a => simp [fieldOffsetsFrom] at hj
  | cons s rest ih =>
    intro start i j hij hj hi
    cases start with
    | none =>
      rw [fieldOffsetsFrom_length] at hj
      exact fieldOffsetsFrom_none_get (s :: rest) j hj
    | some base =>
      cases i with
      | zero =>
        change some (some base) = some none at hi
        simp at hi
      | succ i' =>
        cases j with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j' =>
          change listAt? (fieldOffsetsFrom (nextOffset base s) rest) i' = some none at hi
          have hlen : (fieldOffsetsFrom (some base) (s :: rest)).length =
              (fieldOffsetsFrom (nextOffset base s) rest).length + 1 := rfl
          rw [hlen] at hj
          have hj' : j' < (fieldOffsetsFrom (nextOffset base s) rest).length :=
            Nat.lt_of_succ_lt_succ hj
          have hij' : i' < j' := Nat.lt_of_succ_lt_succ hij
          exact ih (nextOffset base s) i' j' hij' hj' hi

theorem fieldOffsets_length (fs : List Size) :
    (fieldOffsets fs).length = fs.length :=
  fieldOffsetsFrom_length (some 0) fs

theorem fieldOffsets_none_sticky (fs : List Size) (i j : Nat)
    (hij : i < j)
    (hj : j < (fieldOffsets fs).length)
    (hi : listAt? (fieldOffsets fs) i = some none) :
    listAt? (fieldOffsets fs) j = some none :=
  fieldOffsetsFrom_none_sticky (some 0) fs i j hij hj hi

private theorem fieldOffsetsFrom_cons_zero (start : Option Nat) (s : Size)
    (rest : List Size) :
    listAt? (fieldOffsetsFrom start (s :: rest)) 0 = some start := by
  cases start <;> rfl

private theorem fieldOffsetsFrom_succ (i : Nat) :
    ∀ (start : Option Nat) (fs : List Size) (o sz : Nat),
      i + 1 < fs.length →
      listAt? (fieldOffsetsFrom start fs) i = some (some o) →
      listAt? fs i = some (.fixed sz) →
      listAt? (fieldOffsetsFrom start fs) (i + 1) = some (nextOffset o (.fixed sz)) := by
  induction i with
  | zero =>
    intro start fs o sz hnext hget hsize
    cases fs with
    | nil => simp at hnext
    | cons s rest =>
      cases rest with
      | nil => simp at hnext
      | cons s2 rest2 =>
        cases start with
        | none =>
          change some none = some (some o) at hget
          simp at hget
        | some base =>
          change some (some base) = some (some o) at hget
          change some s = some (.fixed sz) at hsize
          have hbase : base = o := Option.some.inj (Option.some.inj hget)
          have hsize' : s = .fixed sz := Option.some.inj hsize
          subst hbase
          subst hsize'
          exact fieldOffsetsFrom_cons_zero (nextOffset base (.fixed sz)) s2 rest2
  | succ i ih =>
    intro start fs o sz hnext hget hsize
    cases fs with
    | nil => simp at hnext
    | cons s rest =>
      cases start with
      | none =>
        change listAt? (fieldOffsetsFrom none rest) i = some (some o) at hget
        have hn : (i + 1) + 1 < rest.length + 1 := by
          simpa using hnext
        have hlt : i + 1 < rest.length := Nat.lt_of_succ_lt_succ hn
        have hires : i < rest.length := Nat.lt_trans (Nat.lt_succ_self i) hlt
        have hnone := fieldOffsetsFrom_none_get rest i hires
        rw [hnone] at hget
        simp at hget
      | some base =>
        change listAt? (fieldOffsetsFrom (nextOffset base s) rest) i =
          some (some o) at hget
        change listAt? rest i = some (.fixed sz) at hsize
        have hn : (i + 1) + 1 < rest.length + 1 := by
          simpa using hnext
        have hnext' : i + 1 < rest.length := Nat.lt_of_succ_lt_succ hn
        exact ih (nextOffset base s) rest o sz hnext' hget hsize

theorem fieldOffsets_non_overlapping (fs : List Size) (i o_i o_next sz : Nat)
    (hi : i + 1 < fs.length)
    (hsize : listAt? fs i = some (.fixed sz))
    (h_i : listAt? (fieldOffsets fs) i = some (some o_i))
    (h_next : listAt? (fieldOffsets fs) (i + 1) = some (some o_next)) :
    o_i + sz = o_next := by
  have hm := fieldOffsetsFrom_succ i (some 0) fs o_i sz hi h_i hsize
  have hopt : nextOffset o_i (.fixed sz) = some o_next := by
    have hsome : some (nextOffset o_i (.fixed sz)) = some (some o_next) := by
      change listAt? (fieldOffsetsFrom (some 0) fs) (i + 1) = some (some o_next) at h_next
      rw [← hm, h_next]
    exact Option.some.inj hsome
  simp only [nextOffset] at hopt
  split at hopt
  · rename_i hle
    exact Option.some.inj hopt
  · rename_i hle
    simp at hopt

theorem size_add_overflow_is_unknown :
    Size.add (.fixed maxU64) (.fixed 1) = .unknown ∧
    Size.add (.fixed maxU64) (.fixed maxU64) = .unknown ∧
    Size.add (.fixed maxU64) (.fixed 0) = .fixed maxU64 := by
  decide

theorem layout_witness :
    fieldOffsets [.fixed 8, .fixed 4, .fixed 1, .dynamic] =
      [some 0, some 8, some 12, some 13] ∧
    fieldOffsets [.fixed 8, .fixed 4, .fixed 1, .dynamic, .fixed 2] =
      [some 0, some 8, some 12, some 13, none] := by
  decide

end Formal.Proofs.Layout
