import Formal.Spec.Parse

namespace Formal.Proofs.Parse

open Formal.Parse

private theorem nat_beq_false (a b : Nat) (h : a ≠ b) : (a == b) = false := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact absurd rfl h
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rfl
    | succ b =>
      have hne : a ≠ b := fun he => h (congrArg Nat.succ he)
      exact ih b hne

private theorem digit_43 : digit 43 = -1 := by decide

private theorem digit_45 : digit 45 = -1 := by decide

private theorem digit_not_43_of_nonneg {b : Nat} (h : 0 ≤ digit b) : b ≠ 43 := by
  intro hb
  subst hb
  rw [digit_43] at h
  exact (by decide : ¬ (0 : Int) ≤ -1) h

private theorem digit_not_45_of_nonneg {b : Nat} (h : 0 ≤ digit b) : b ≠ 45 := by
  intro hb
  subst hb
  rw [digit_45] at h
  exact (by decide : ¬ (0 : Int) ≤ -1) h

private theorem foldl_value (radix init : Int) (digits : List Nat) :
    List.foldl (fun value b => value * radix + digit b) init digits =
      init * radix ^ digits.length + valueOf radix digits := by
  induction digits generalizing init with
  | nil => simp [valueOf]
  | cons b rest ih =>
    rw [List.foldl_cons, ih]
    have hval : valueOf radix (b :: rest) =
        digit b * radix ^ rest.length + valueOf radix rest := by
      simp only [valueOf, List.foldl_cons, Int.zero_mul, Int.zero_add]
      exact ih (digit b)
    rw [hval, List.length_cons, Nat.add_one, Int.pow_succ]
    rw [Int.add_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
      Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem valueOf_cons (radix : Int) (b : Nat) (rest : List Nat) :
    valueOf radix (b :: rest) = digit b * radix ^ rest.length + valueOf radix rest := by
  simp only [valueOf, List.foldl_cons, Int.zero_mul, Int.zero_add]
  exact foldl_value radix (digit b) rest

private theorem pow_nonneg {a : Int} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero =>
    rw [Int.pow_zero]
    decide
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha

private theorem pow_ge_one {a : Int} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n := by
  induction n with
  | zero =>
    rw [Int.pow_zero]
    decide
  | succ n ih =>
    rw [Int.pow_succ]
    have hnonneg : 0 ≤ a ^ n := Int.le_trans (by decide : (0 : Int) ≤ 1) ih
    have hmul := Int.mul_le_mul_of_nonneg_left ha hnonneg
    rw [Int.mul_one] at hmul
    exact Int.le_trans ih hmul

private theorem i128_some_iff (x y : Int) :
    i128 x = some y ↔ y = x ∧ (-(2 ^ 127) ≤ x ∧ x ≤ 2 ^ 127 - 1) := by
  unfold i128 within
  by_cases h : -(2 ^ 127) ≤ x ∧ x ≤ 2 ^ 127 - 1
  · rw [if_pos h]
    constructor
    · intro heq
      injection heq with heq
      exact ⟨heq.symm, h⟩
    · intro hy
      rw [hy.1]
  · rw [if_neg h]
    constructor
    · intro heq
      cases heq
    · intro hy
      exact absurd hy.2 h

private theorem gather_cons (radix : Int) (negative : Bool) (b : Nat) (rest : List Nat)
    (units : Int) :
    gather radix negative (b :: rest) units =
      (i128 (units * radix)).bind fun scaled =>
        (i128 (if negative then scaled - digit b else scaled + digit b)).bind fun next =>
          gather radix negative rest next := rfl

private theorem gather_value {radix : Int} {negative : Bool} {digits : List Nat}
    {units v : Int} (h : gather radix negative digits units = some v) :
    v = units * radix ^ digits.length +
      (if negative then -valueOf radix digits else valueOf radix digits) := by
  induction digits generalizing units with
  | nil =>
    simp [gather] at h
    subst h
    simp [valueOf]
  | cons b rest ih =>
    rw [gather_cons] at h
    cases hs : i128 (units * radix) with
    | none => simp [hs] at h
    | some scaled =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have hscaled : scaled = units * radix := (i128_some_iff _ _).mp hs |>.1
      cases hn : i128 (if negative then scaled - digit b else scaled + digit b) with
      | none => simp [hn] at h
      | some next =>
        rw [hn] at h
        simp only [Option.bind_some] at h
        have hnext : next = (if negative then scaled - digit b else scaled + digit b) :=
          (i128_some_iff _ _).mp hn |>.1
        have hrec := ih h
        rw [hrec, hnext, hscaled, List.length_cons, Nat.add_one, Int.pow_succ, valueOf_cons]
        cases negative with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [Int.add_mul]
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
            Int.add_assoc, Int.add_comm, Int.add_left_comm]
        | true =>
          simp only [ite_true]
          rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
          rw [Int.neg_add]
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
            Int.add_assoc, Int.add_comm, Int.add_left_comm]

private theorem valueOf_nonneg_of_all (radix : Int) (digits : List Nat) (low : 2 ≤ radix)
    (good : ∀ b ∈ digits, 0 ≤ digit b) : 0 ≤ valueOf radix digits := by
  induction digits with
  | nil =>
    change (0 : Int) ≤ 0
    decide
  | cons b rest ih =>
    rw [valueOf_cons]
    have hb : 0 ≤ digit b := good b (List.mem_cons.mpr (Or.inl rfl))
    have hrest : 0 ≤ valueOf radix rest :=
      ih (fun x hx => good x (List.mem_cons.mpr (Or.inr hx)))
    have hradix : 0 ≤ radix := Int.le_trans (by decide : (0 : Int) ≤ 2) low
    have hpow : 0 ≤ radix ^ rest.length := pow_nonneg hradix rest.length
    exact Int.add_nonneg (Int.mul_nonneg hb hpow) hrest

private theorem le_mul_of_one_le {a b : Int} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_left hb ha
  simpa using this

private theorem digit_cons_bound (radix : Int) (b : Nat) (rest : List Nat) :
    radix ^ (b :: rest).length = radix ^ rest.length * radix := by
  rw [List.length_cons, Nat.add_one, Int.pow_succ]

private theorem gather_false_of_bound (radix : Int) (low : 2 ≤ radix) :
    ∀ (digits : List Nat) (units : Int),
      (∀ b ∈ digits, 0 ≤ digit b) → 0 ≤ units →
      units * radix ^ digits.length + valueOf radix digits ≤ 2 ^ 127 - 1 →
      gather radix false digits units =
        some (units * radix ^ digits.length + valueOf radix digits) := by
  intro digits
  induction digits with
  | nil => intro units _ _ _; simp [gather, valueOf]
  | cons b rest ih =>
    intro units hdigits hunits bound
    have hb : 0 ≤ digit b := hdigits b (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ digit x := fun x hx => hdigits x (by simp [hx])
    have hr : 0 ≤ radix := Int.le_trans (by decide : (0 : Int) ≤ 2) low
    have hpow : 0 ≤ radix ^ rest.length := pow_nonneg hr _
    have hpone : 1 ≤ radix ^ rest.length :=
      pow_ge_one (Int.le_trans (by decide : (1 : Int) ≤ 2) low) _
    have hval : 0 ≤ valueOf radix rest := valueOf_nonneg_of_all radix rest low hrest
    have hunitR : 0 ≤ units * radix := Int.mul_nonneg hunits hr
    have hnext : 0 ≤ units * radix + digit b := Int.add_nonneg hunitR hb
    have hfinal : units * radix ^ (b :: rest).length + valueOf radix (b :: rest) =
        (units * radix + digit b) * radix ^ rest.length + valueOf radix rest := by
      rw [digit_cons_bound, valueOf_cons, Int.add_mul]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
        Int.add_assoc, Int.add_comm, Int.add_left_comm]
    have hbound : (units * radix + digit b) * radix ^ rest.length + valueOf radix rest ≤
        2 ^ 127 - 1 := by rw [← hfinal]; exact bound
    have hprod : 0 ≤ (units * radix + digit b) * radix ^ rest.length :=
      Int.mul_nonneg hnext hpow
    have hstep1 : units * radix ≤ units * radix + digit b := Int.le_add_of_nonneg_right hb
    have hstep2 : units * radix + digit b ≤ (units * radix + digit b) * radix ^ rest.length :=
      le_mul_of_one_le hnext hpone
    have hstep3 : (units * radix + digit b) * radix ^ rest.length ≤
        (units * radix + digit b) * radix ^ rest.length + valueOf radix rest :=
      Int.le_add_of_nonneg_right hval
    have hunitLe : units * radix ≤ 2 ^ 127 - 1 :=
      Int.le_trans (Int.le_trans hstep1 hstep2) (Int.le_trans hstep3 hbound)
    have hnextLe : units * radix + digit b ≤ 2 ^ 127 - 1 :=
      Int.le_trans hstep2 (Int.le_trans hstep3 hbound)
    have hs : i128 (units * radix) = some (units * radix) :=
      (i128_some_iff (units * radix) (units * radix)).mpr
        ⟨rfl, Int.le_trans (by decide : -(2 ^ 127 : Int) ≤ 0) hunitR, hunitLe⟩
    have hn : i128 (units * radix + digit b) = some (units * radix + digit b) :=
      (i128_some_iff _ _).mpr
        ⟨rfl, Int.le_trans (by decide : -(2 ^ 127 : Int) ≤ 0) hnext, hnextLe⟩
    have hrec := ih (units * radix + digit b) hrest hnext (by rw [← hfinal]; exact bound)
    rw [gather_cons, hs]
    simp only [Option.bind_some, Bool.false_eq_true, ite_false]
    rw [hn]
    simp only [Option.bind_some]
    rw [hrec, ← hfinal]

private theorem gather_true_of_bound (radix : Int) (low : 2 ≤ radix) :
    ∀ (digits : List Nat) (mag : Int),
      (∀ b ∈ digits, 0 ≤ digit b) → 0 ≤ mag →
      mag * radix ^ digits.length + valueOf radix digits ≤ 2 ^ 127 →
      gather radix true digits (-mag) =
        some (-(mag * radix ^ digits.length + valueOf radix digits)) := by
  intro digits
  induction digits with
  | nil => intro mag _ _ _; simp [gather, valueOf]
  | cons b rest ih =>
    intro mag hdigits hmag bound
    have hb : 0 ≤ digit b := hdigits b (by simp)
    have hrest : ∀ x ∈ rest, 0 ≤ digit x := fun x hx => hdigits x (by simp [hx])
    have hr : 0 ≤ radix := Int.le_trans (by decide : (0 : Int) ≤ 2) low
    have hpow : 0 ≤ radix ^ rest.length := pow_nonneg hr _
    have hpone : 1 ≤ radix ^ rest.length :=
      pow_ge_one (Int.le_trans (by decide : (1 : Int) ≤ 2) low) _
    have hval : 0 ≤ valueOf radix rest := valueOf_nonneg_of_all radix rest low hrest
    have hmulR : 0 ≤ mag * radix := Int.mul_nonneg hmag hr
    have hnext : 0 ≤ mag * radix + digit b := Int.add_nonneg hmulR hb
    have hfinal : mag * radix ^ (b :: rest).length + valueOf radix (b :: rest) =
        (mag * radix + digit b) * radix ^ rest.length + valueOf radix rest := by
      rw [digit_cons_bound, valueOf_cons, Int.add_mul]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
        Int.add_assoc, Int.add_comm, Int.add_left_comm]
    have hbound : (mag * radix + digit b) * radix ^ rest.length + valueOf radix rest ≤
        2 ^ 127 := by rw [← hfinal]; exact bound
    have hstep1 : mag * radix ≤ mag * radix + digit b := Int.le_add_of_nonneg_right hb
    have hstep2 : mag * radix + digit b ≤ (mag * radix + digit b) * radix ^ rest.length :=
      le_mul_of_one_le hnext hpone
    have hstep3 : (mag * radix + digit b) * radix ^ rest.length ≤
        (mag * radix + digit b) * radix ^ rest.length + valueOf radix rest :=
      Int.le_add_of_nonneg_right hval
    have hmulLe : mag * radix ≤ 2 ^ 127 :=
      Int.le_trans (Int.le_trans hstep1 hstep2) (Int.le_trans hstep3 hbound)
    have hnextLe : mag * radix + digit b ≤ 2 ^ 127 :=
      Int.le_trans hstep2 (Int.le_trans hstep3 hbound)
    have hs : i128 (-(mag * radix)) = some (-(mag * radix)) := by
      apply (i128_some_iff _ _).mpr
      refine ⟨rfl, Int.neg_le_neg hmulLe, ?_⟩
      exact Int.le_trans (Int.neg_le_neg hmulR) (by decide : (0 : Int) ≤ 2 ^ 127 - 1)
    have hnegval : -(mag * radix) - digit b = -(mag * radix + digit b) := by
      rw [Int.sub_eq_add_neg, ← Int.neg_add]
    have hn : i128 (-(mag * radix + digit b)) = some (-(mag * radix + digit b)) := by
      apply (i128_some_iff _ _).mpr
      refine ⟨rfl, Int.neg_le_neg hnextLe, ?_⟩
      exact Int.le_trans (Int.neg_le_neg hnext) (by decide : (0 : Int) ≤ 2 ^ 127 - 1)
    have hrec := ih (mag * radix + digit b) hrest hnext (by rw [← hfinal]; exact bound)
    rw [gather_cons]
    have harg : (-mag) * radix = -(mag * radix) := Int.neg_mul mag radix
    rw [harg, hs]
    simp only [Option.bind_some, ite_true]
    rw [hnegval, hn]
    simp only [Option.bind_some]
    rw [hrec, ← hfinal]

private theorem within_some_iff (lo hi x y : Int) :
    within lo hi x = some y ↔ y = x ∧ (lo ≤ x ∧ x ≤ hi) := by
  unfold within
  by_cases h : lo ≤ x ∧ x ≤ hi
  · rw [ite_eq_left h]
    constructor
    · intro heq
      injection heq with heq
      exact ⟨heq.symm, h⟩
    · intro hy
      rw [hy.1]
  · rw [ite_eq_right h]
    constructor
    · intro heq
      cases heq
    · intro hy
      exact absurd hy.2 h

private theorem integer_cons (b : Nat) (rest : List Nat) (radix : Int) (signed : Bool)
    (low : 2 ≤ radix) (high : radix ≤ 36) :
    integer (b :: rest) radix signed =
      let negative := (b == 45)
      let digits := if (b == 43) || (signed && negative) then rest else b :: rest
      if digits.isEmpty then none
      else if digits.all (fun x => 0 ≤ digit x && digit x < radix)
        then gather radix negative digits 0 else none := by
  unfold integer
  rw [ite_eq_left ⟨low, high⟩]
  rfl

private theorem integer_nil (radix : Int) (signed : Bool) (low : 2 ≤ radix)
    (high : radix ≤ 36) : integer [] radix signed = none := by
  unfold integer
  rw [ite_eq_left ⟨low, high⟩]
  simp

private theorem integer_parts (radix : Int) (low : 2 ≤ radix) (high : radix ≤ 36)
    (negative : Bool) (digits : List Nat) (u : Int)
    (h : (if digits.isEmpty then none
          else if digits.all (fun x => 0 ≤ digit x && digit x < radix)
            then gather radix negative digits 0 else none) = some u) :
    digits ≠ [] ∧ (∀ x ∈ digits, 0 ≤ digit x ∧ digit x < radix) ∧
      gather radix negative digits 0 = some u := by
  cases digits with
  | nil => simp at h
  | cons d ds =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
    by_cases ha : (d :: ds).all (fun x => 0 ≤ digit x && digit x < radix) = true
    · rw [ite_eq_left ha] at h
      constructor
      · simp
      · constructor
        · intro x hx
          have hx' := (List.all_eq_true.mp ha) x hx
          rw [Bool.and_eq_true] at hx'
          exact ⟨of_decide_eq_true hx'.1, of_decide_eq_true hx'.2⟩
        · exact h
    · have hfalse : (d :: ds).all (fun x => 0 ≤ digit x && digit x < radix) = false := by
        cases hb : (d :: ds).all (fun x => 0 ≤ digit x && digit x < radix) with
        | false => rfl
        | true => exact absurd hb ha
      have hfalse' : ¬ ((d :: ds).all (fun x => 0 ≤ digit x && digit x < radix) = true) := by
        rw [hfalse]; decide
      rw [ite_eq_right hfalse'] at h
      cases h

private theorem all_good_of (digits : List Nat) (radix : Int)
    (good : ∀ b ∈ digits, 0 ≤ digit b ∧ digit b < radix) :
    digits.all (fun x => 0 ≤ digit x && digit x < radix) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have h := good x hx
  simp [h.1, h.2]

private theorem gather_pos_value (digits : List Nat) (radix : Int) (low : 2 ≤ radix)
    (good : ∀ b ∈ digits, 0 ≤ digit b ∧ digit b < radix)
    (small : valueOf radix digits ≤ 2 ^ 127 - 1) :
    gather radix false digits 0 = some (valueOf radix digits) := by
  have hbound : 0 * radix ^ digits.length + valueOf radix digits ≤ 2 ^ 127 - 1 := by
    simpa using small
  have h := gather_false_of_bound radix low digits 0 (fun b hb => (good b hb).1)
    (by decide) hbound
  simpa using h

private theorem gather_neg_value (digits : List Nat) (radix : Int) (low : 2 ≤ radix)
    (good : ∀ b ∈ digits, 0 ≤ digit b ∧ digit b < radix)
    (small : valueOf radix digits ≤ 2 ^ 127) :
    gather radix true digits 0 = some (-valueOf radix digits) := by
  have hbound : 0 * radix ^ digits.length + valueOf radix digits ≤ 2 ^ 127 := by
    simpa using small
  have h := gather_true_of_bound radix low digits 0 (fun b hb => (good b hb).1)
    (by decide) hbound
  simpa using h

private theorem integer_digits_pos (d : Nat) (ds : List Nat) (radix : Int) (signed : Bool)
    (low : 2 ≤ radix) (high : radix ≤ 36)
    (good : ∀ b ∈ d :: ds, 0 ≤ digit b ∧ digit b < radix)
    (not43 : d ≠ 43) (not45 : d ≠ 45)
    (g : gather radix false (d :: ds) 0 = some (valueOf radix (d :: ds))) :
    integer (d :: ds) radix signed = some (valueOf radix (d :: ds)) := by
  rw [integer_cons d ds radix signed low high]
  have h45 : (d == 45) = false := nat_beq_false d 45 not45
  have h43 : (d == 43) = false := nat_beq_false d 43 not43
  have hall := all_good_of (d :: ds) radix good
  simp only [h45, h43, Bool.and_false, Bool.false_and, Bool.false_or,
    Bool.false_eq_true, ite_false, List.isEmpty_cons, hall, ite_true]
  exact g

private theorem integer_plus_cons (d : Nat) (ds : List Nat) (radix : Int) (signed : Bool)
    (low : 2 ≤ radix) (high : radix ≤ 36)
    (good : ∀ b ∈ d :: ds, 0 ≤ digit b ∧ digit b < radix)
    (g : gather radix false (d :: ds) 0 = some (valueOf radix (d :: ds))) :
    integer (43 :: d :: ds) radix signed = some (valueOf radix (d :: ds)) := by
  rw [integer_cons 43 (d :: ds) radix signed low high]
  have hall := all_good_of (d :: ds) radix good
  simp only [show (43 == 43) = true by decide, show (43 == 45) = false by decide,
    Bool.true_and, Bool.true_or, Bool.false_and, Bool.false_or, Bool.false_eq_true,
    ite_true, ite_false, List.isEmpty_cons, hall]
  exact g

private theorem integer_minus_cons (d : Nat) (ds : List Nat) (radix : Int)
    (low : 2 ≤ radix) (high : radix ≤ 36)
    (good : ∀ b ∈ d :: ds, 0 ≤ digit b ∧ digit b < radix)
    (g : gather radix true (d :: ds) 0 = some (-valueOf radix (d :: ds))) :
    integer (45 :: d :: ds) radix true = some (-valueOf radix (d :: ds)) := by
  rw [integer_cons 45 (d :: ds) radix true low high]
  have hall := all_good_of (d :: ds) radix good
  simp only [show (45 == 43) = false by decide, show (45 == 45) = true by decide,
    Bool.true_and, Bool.true_or, Bool.false_and, Bool.false_or, Bool.false_eq_true,
    ite_true, ite_false, List.isEmpty_cons, hall]
  exact g

private theorem int_of_integer (text : List Nat) (radix u v : Int)
    (same : v = u) (lo : -(2 ^ 63) ≤ u) (hi : u ≤ 2 ^ 63 - 1)
    (h : integer text radix true = some u) : int text radix = some v := by
  unfold int
  rw [h]
  simp only [Option.bind_some]
  exact (within_some_iff (-(2 ^ 63)) (2 ^ 63 - 1) u v).mpr ⟨same, lo, hi⟩

private theorem u64_of_integer (text : List Nat) (radix u v : Int)
    (same : v = u) (lo : 0 ≤ u) (hi : u ≤ 2 ^ 64 - 1)
    (h : integer text radix false = some u) : u64 text radix = some v := by
  unfold u64
  rw [h]
  simp only [Option.bind_some]
  exact (within_some_iff 0 (2 ^ 64 - 1) u v).mpr ⟨same, lo, hi⟩

theorem int_iff (text : List Nat) (radix v : Int) (low : 2 ≤ radix) (high : radix ≤ 36) :
    int text radix = some v ↔
      (-(2 ^ 63) ≤ v ∧ v ≤ 2 ^ 63 - 1) ∧ ∃ digits, Digits radix digits ∧
        ((text = digits ∧ v = valueOf radix digits) ∨
          (text = 43 :: digits ∧ v = valueOf radix digits) ∨
          (text = 45 :: digits ∧ v = -valueOf radix digits)) := by
  constructor
  · intro h
    unfold int at h
    cases hi : integer text radix true with
    | none => simp [hi] at h
    | some u =>
      rw [hi] at h
      simp only [Option.bind_some] at h
      have hwin := (within_some_iff (-(2 ^ 63)) (2 ^ 63 - 1) u v).mp h
      have hv : v = u := hwin.1
      have hbounds : -(2 ^ 63) ≤ v ∧ v ≤ 2 ^ 63 - 1 := by
        constructor
        · rw [hv]; exact hwin.2.1
        · rw [hv]; exact hwin.2.2
      cases text with
      | nil =>
        rw [integer_nil radix true low high] at hi
        cases hi
      | cons b rest =>
        rw [integer_cons b rest radix true low high] at hi
        dsimp only at hi
        by_cases h43 : b = 43
        · subst b
          simp only [show (43 == 43) = true by decide,
            show (43 == 45) = false by decide,
            Bool.true_and, Bool.true_or, ite_true] at hi
          have hp := integer_parts radix low high false rest u hi
          have hg := gather_value hp.2.2
          have hval : u = valueOf radix rest := by
            simpa using hg
          refine ⟨hbounds, rest, ⟨hp.1, hp.2.1⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
          rw [hv, hval]
        · by_cases h45 : b = 45
          · subst b
            simp only [show (45 == 43) = false by decide,
              show (45 == 45) = true by decide,
              Bool.true_and, Bool.true_or, Bool.false_or, ite_true] at hi
            have hp := integer_parts radix low high true rest u hi
            have hg := gather_value hp.2.2
            have hval : u = -valueOf radix rest := by
              simpa using hg
            refine ⟨hbounds, rest, ⟨hp.1, hp.2.1⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
            rw [hv, hval]
          · have hb45 : (b == 45) = false := nat_beq_false b 45 h45
            have hb43 : (b == 43) = false := nat_beq_false b 43 h43
            simp only [hb45, hb43, Bool.false_and, Bool.false_or, Bool.false_eq_true,
              ite_false, Bool.true_and] at hi
            have hp := integer_parts radix low high false (b :: rest) u hi
            have hg := gather_value hp.2.2
            have hval : u = valueOf radix (b :: rest) := by
              simpa using hg
            refine ⟨hbounds, b :: rest, ⟨hp.1, hp.2.1⟩, Or.inl ⟨rfl, ?_⟩⟩
            rw [hv, hval]
  · rintro ⟨hbounds, digits, hdig, hcases⟩
    rcases hdig with ⟨hne, hgood⟩
    cases digits with
    | nil => exact absurd rfl hne
    | cons d ds =>
      have hd0 : 0 ≤ digit d := (hgood d (by simp)).1
      have hdlt : digit d < radix := (hgood d (by simp)).2
      have hnot43 : d ≠ 43 := digit_not_43_of_nonneg hd0
      have hnot45 : d ≠ 45 := digit_not_45_of_nonneg hd0
      have hall : ∀ x ∈ d :: ds, 0 ≤ digit x ∧ digit x < radix := hgood
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        have hval : v = valueOf radix (d :: ds) := h2
        have hsmall : valueOf radix (d :: ds) ≤ 2 ^ 127 - 1 := by
          rw [← hval]
          exact Int.le_trans hbounds.2 (by decide : (2 : Int) ^ 63 - 1 ≤ 2 ^ 127 - 1)
        have hg := gather_pos_value (d :: ds) radix low hall hsmall
        have hi := integer_digits_pos d ds radix true low high hall hnot43 hnot45 hg
        exact int_of_integer (d :: ds) radix (valueOf radix (d :: ds)) v hval
          (by rw [← hval]; exact hbounds.1) (by rw [← hval]; exact hbounds.2) hi
      · subst h1
        have hval : v = valueOf radix (d :: ds) := h2
        have hsmall : valueOf radix (d :: ds) ≤ 2 ^ 127 - 1 := by
          rw [← hval]
          exact Int.le_trans hbounds.2 (by decide : (2 : Int) ^ 63 - 1 ≤ 2 ^ 127 - 1)
        have hg := gather_pos_value (d :: ds) radix low hall hsmall
        have hi := integer_plus_cons d ds radix true low high hall hg
        exact int_of_integer (43 :: d :: ds) radix (valueOf radix (d :: ds)) v hval
          (by rw [← hval]; exact hbounds.1) (by rw [← hval]; exact hbounds.2) hi
      · subst h1
        have hval : v = -valueOf radix (d :: ds) := h2
        have hsmall : valueOf radix (d :: ds) ≤ 2 ^ 127 := by
          rw [hval] at hbounds
          exact Int.le_trans ((Int.neg_le_neg_iff).mp hbounds.1)
            (by decide : (2 : Int) ^ 63 ≤ 2 ^ 127)
        have hg := gather_neg_value (d :: ds) radix low hall hsmall
        have hi := integer_minus_cons d ds radix low high hall hg
        exact int_of_integer (45 :: d :: ds) radix (-valueOf radix (d :: ds)) v hval
          (by rw [← hval]; exact hbounds.1) (by rw [← hval]; exact hbounds.2) hi

theorem u64_iff (text : List Nat) (radix v : Int) (low : 2 ≤ radix) (high : radix ≤ 36) :
    u64 text radix = some v ↔
      v ≤ 2 ^ 64 - 1 ∧ ∃ digits, Digits radix digits ∧
        (text = digits ∨ text = 43 :: digits) ∧ v = valueOf radix digits := by
  constructor
  · intro h
    unfold u64 at h
    cases hi : integer text radix false with
    | none => simp [hi] at h
    | some u =>
      rw [hi] at h
      simp only [Option.bind_some] at h
      have hwin := (within_some_iff 0 (2 ^ 64 - 1) u v).mp h
      have hv : v = u := hwin.1
      have hhigh : v ≤ 2 ^ 64 - 1 := by rw [hv]; exact hwin.2.2
      cases text with
      | nil =>
        rw [integer_nil radix false low high] at hi
        cases hi
      | cons b rest =>
        rw [integer_cons b rest radix false low high] at hi
        dsimp only at hi
        by_cases h43 : b = 43
        · subst b
          simp only [show (43 == 43) = true by decide,
            show (43 == 45) = false by decide,
            Bool.true_and, Bool.true_or, ite_true] at hi
          have hp := integer_parts radix low high false rest u hi
          have hg := gather_value hp.2.2
          have hval : u = valueOf radix rest := by
            simpa using hg
          refine ⟨hhigh, rest, ⟨hp.1, hp.2.1⟩, Or.inr rfl, ?_⟩
          rw [hv, hval]
        · by_cases h45 : b = 45
          · subst b
            simp only [show (45 == 43) = false by decide,
              show (45 == 45) = true by decide,
              Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false] at hi
            have hp := integer_parts radix low high true (45 :: rest) u hi
            have hd := hp.2.1 45 (by simp)
            rw [digit_45] at hd
            exact False.elim ((by decide : ¬ (0 : Int) ≤ -1) hd.1)
          · have hb45 : (b == 45) = false := nat_beq_false b 45 h45
            have hb43 : (b == 43) = false := nat_beq_false b 43 h43
            simp only [hb45, hb43, Bool.false_and, Bool.false_or, Bool.false_eq_true,
              ite_false, Bool.true_and] at hi
            have hp := integer_parts radix low high false (b :: rest) u hi
            have hg := gather_value hp.2.2
            have hval : u = valueOf radix (b :: rest) := by
              simpa using hg
            refine ⟨hhigh, b :: rest, ⟨hp.1, hp.2.1⟩, Or.inl rfl, ?_⟩
            rw [hv, hval]
  · rintro ⟨hhigh, digits, hdig, htext, hval⟩
    rcases hdig with ⟨hne, hgood⟩
    cases digits with
    | nil => exact absurd rfl hne
    | cons d ds =>
      have hd0 : 0 ≤ digit d := (hgood d (by simp)).1
      have hnot43 : d ≠ 43 := digit_not_43_of_nonneg hd0
      have hnot45 : d ≠ 45 := digit_not_45_of_nonneg hd0
      have hlo : 0 ≤ valueOf radix (d :: ds) :=
        valueOf_nonneg_of_all radix (d :: ds) low (fun b hb => (hgood b hb).1)
      have hsmall : valueOf radix (d :: ds) ≤ 2 ^ 127 - 1 := by
        rw [← hval]
        exact Int.le_trans hhigh (by decide : (2 : Int) ^ 64 - 1 ≤ 2 ^ 127 - 1)
      have hg := gather_pos_value (d :: ds) radix low hgood hsmall
      rcases htext with h1 | h1
      · subst h1
        have hi := integer_digits_pos d ds radix false low high hgood hnot43 hnot45 hg
        exact u64_of_integer (d :: ds) radix (valueOf radix (d :: ds)) v hval
          hlo (by rw [← hval]; exact hhigh) hi
      · subst h1
        have hi := integer_plus_cons d ds radix false low high hgood hg
        exact u64_of_integer (43 :: d :: ds) radix (valueOf radix (d :: ds)) v hval
          hlo (by rw [← hval]; exact hhigh) hi

theorem bad_radix (text : List Nat) (radix : Int) (bad : radix < 2 ∨ 36 < radix) :
    int text radix = none ∧ u64 text radix = none := by
  have hnot : ¬ (2 ≤ radix ∧ radix ≤ 36) := by
    intro h
    rcases bad with hlt | hgt
    · exact Int.lt_irrefl 2 (Int.lt_of_le_of_lt h.1 hlt)
    · exact Int.lt_irrefl 36 (Int.lt_of_lt_of_le hgt h.2)
  constructor
  · unfold int integer
    rw [ite_eq_right hnot]
    rfl
  · unfold u64 integer
    rw [ite_eq_right hnot]
    rfl

theorem valueOf_nonneg (radix : Int) (digits : List Nat) (low : 2 ≤ radix)
    (good : Digits radix digits) : 0 ≤ valueOf radix digits :=
  valueOf_nonneg_of_all radix digits low (fun _ hb => (good.2 _ hb).1)

private theorem digit_ten (n : Nat) (h : n < 10) : digit (48 + n) = (n : Int) := by
  have h48 : 48 ≤ 48 + n := Nat.le_add_right 48 n
  have hn9 : n ≤ 9 := Nat.le_of_lt_succ h
  have h57 : 48 + n ≤ 57 := by
    simpa using Nat.add_le_add_left hn9 48
  simp [digit, h48, h57]
  rw [Int.add_comm 48 (n : Int), Int.add_sub_cancel]

private def DecDigits (xs : List Nat) : Prop :=
  ∀ b ∈ xs, 0 ≤ digit b ∧ digit b < 10

private theorem go_digits (fuel : Nat) :
    ∀ (m : Nat) (out : List Nat), m + 1 ≤ fuel → DecDigits out →
      Digits 10 (Formal.Parse.showNat.go fuel m out) ∧
        valueOf 10 (Formal.Parse.showNat.go fuel m out) =
          (m : Int) * 10 ^ out.length + valueOf 10 out := by
  induction fuel with
  | zero =>
    intro m out hfuel hout
    exact False.elim (Nat.not_succ_le_zero m (by rw [← Nat.add_one]; exact hfuel))
  | succ fuel ih =>
    intro m out hfuel hout
    rw [Formal.Parse.showNat.go.eq_2]
    by_cases hm : m < 10
    · simp only [hm, ite_true]
      have hmod : m % 10 = m := Nat.mod_eq_of_lt hm
      constructor
      · constructor
        · exact List.cons_ne_nil _ _
        · intro b hb
          cases List.mem_cons.mp hb with
          | inl h =>
            subst h
            rw [hmod, digit_ten m hm]
            exact ⟨Int.natCast_nonneg m, (Int.ofNat_lt).mpr hm⟩
          | inr h => exact hout b h
      · rw [valueOf_cons, hmod, digit_ten m hm]
    · have hm10 : 10 ≤ m := Nat.le_of_not_lt hm
      simp only [hm, ite_false]
      have hmpos : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 10) hm10
      have htwo : m < m * 2 := by
        have h := Nat.lt_add_of_pos_right (k := m) (n := m) hmpos
        rw [Nat.mul_two]
        exact h
      have hten : m < m * 10 :=
        Nat.lt_of_lt_of_le htwo (Nat.mul_le_mul_left m (by decide : 2 ≤ 10))
      have hq : m / 10 < m :=
        (Nat.div_lt_iff_lt_mul (k := 10) (x := m) (y := m) (by decide)).mpr hten
      have hfuel' : m.succ ≤ fuel.succ := by
        rw [← Nat.add_one m]
        exact hfuel
      have hle : m ≤ fuel := Nat.le_of_succ_le_succ hfuel'
      have hf : m / 10 + 1 ≤ fuel := by
        rw [Nat.add_one]
        exact Nat.le_trans (Nat.succ_le_of_lt hq) hle
      have hmodlt : m % 10 < 10 := Nat.mod_lt m (by decide)
      have hout' : DecDigits ((48 + m % 10) :: out) := by
        intro b hb
        cases List.mem_cons.mp hb with
        | inl h =>
          subst h
          rw [digit_ten (m % 10) hmodlt]
          exact ⟨Int.natCast_nonneg (m % 10), (Int.ofNat_lt).mpr hmodlt⟩
        | inr h => exact hout b h
      have hrec := ih (m / 10) ((48 + m % 10) :: out) hf hout'
      constructor
      · exact hrec.1
      · rw [hrec.2, List.length_cons, Nat.add_one, Int.pow_succ, valueOf_cons,
          digit_ten (m % 10) hmodlt]
        have hdiv := Nat.div_add_mod m 10
        have hdivInt : (m : Int) = 10 * ((m / 10 : Nat) : Int) + ((m % 10 : Nat) : Int) := by
          have hcast := congrArg (fun x : Nat => (x : Int)) hdiv
          simp only [Int.natCast_add, Int.natCast_mul] at hcast
          exact hcast.symm
        rw [hdivInt]
        rw [Int.add_mul]
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
          Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem showNat_digits (n : Nat) :
    Digits 10 (showNat n) ∧ valueOf 10 (showNat n) = n := by
  have h := go_digits (n + 1) n [] (Nat.le_refl (n + 1))
    (by intro b hb; cases hb)
  rw [showNat]
  constructor
  · exact h.1
  · rw [h.2]
    simp [valueOf]

/-- A printed number reads back as itself. -/
theorem parse_show (n : Int) (low : -(2 ^ 63) ≤ n) (high : n ≤ 2 ^ 63 - 1) :
    int (showInt n) 10 = some n := by
  have hs := showNat_digits n.natAbs
  by_cases hneg : n < 0
  · have hshow : showInt n = 45 :: showNat n.natAbs := by
      simp [showInt, hneg]
    have hn : n = -((n.natAbs : Nat) : Int) := by
      cases n with
      | ofNat m =>
        have hlt : ((m : Nat) : Int) < ((0 : Nat) : Int) := hneg
        exact False.elim (Nat.not_lt_zero m (Int.ofNat_lt.mp hlt))
      | negSucc m =>
        rw [Int.natAbs_negSucc]
        rw [Int.negSucc_eq]
        simp
    rw [hshow]
    apply (int_iff (45 :: showNat n.natAbs) 10 n (by decide) (by decide)).mpr
    constructor
    · exact ⟨low, high⟩
    · refine ⟨showNat n.natAbs, ⟨hs.1.1, hs.1.2⟩,
        Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      rw [hs.2, ← hn]
  · have hshow : showInt n = showNat n.natAbs := by
      simp [showInt, hneg]
    have hn : ((n.natAbs : Nat) : Int) = n := by
      exact Int.natAbs_of_nonneg (Int.not_lt.mp hneg)
    rw [hshow]
    apply (int_iff (showNat n.natAbs) 10 n (by decide) (by decide)).mpr
    constructor
    · exact ⟨low, high⟩
    · refine ⟨showNat n.natAbs, ⟨hs.1.1, hs.1.2⟩,
        Or.inl ⟨rfl, ?_⟩⟩
      rw [hs.2, hn]

end Formal.Proofs.Parse
