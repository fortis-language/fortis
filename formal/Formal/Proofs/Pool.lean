import Formal.Spec.Pool

namespace Formal.Proofs.Pool

open Formal.Pool

private theorem limit_eq : limit = 2 ^ 32 := by decide

private theorem limit_pos : 0 < limit := by decide

theorem handle_place (poolId place generation : Nat) (small : generation < limit) :
    (handleOf poolId place generation).place = place := by
  unfold handleOf Handle.place
  rw [show place * limit + generation = generation + limit * place from by
    rw [Nat.add_comm, Nat.mul_comm]]
  rw [Nat.add_mul_div_left generation place limit_pos]
  rw [Nat.div_eq_of_lt small, Nat.zero_add]

theorem handle_generation (poolId place generation : Nat) (small : generation < limit) :
    (handleOf poolId place generation).generation = generation := by
  unfold handleOf Handle.generation
  rw [show place * limit + generation = limit * place + generation from by
    rw [Nat.mul_comm]]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt small]

private theorem orBits_zero (n a : Nat) (h : a < 2 ^ n) : orBits n a 0 = a := by
  induction n generalizing a with
  | zero =>
      have ha : a = 0 := Nat.lt_one_iff.mp (by simpa using h)
      subst a
      rfl
  | succ n ih =>
      have h2 : a / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        rw [Nat.pow_succ] at h
        exact h
      show (if a % 2 = 1 ∨ 0 % 2 = 1 then 1 else 0) +
          2 * orBits n (a / 2) (0 / 2) = a
      rw [show (0 : Nat) / 2 = 0 from rfl, ih (a / 2) h2]
      rcases Nat.mod_two_eq_zero_or_one a with hp | hp
      · rw [hp]
        have hc : ¬ ((0 : Nat) = 1 ∨ (0 : Nat) = 1) := by decide
        rw [ite_eq_right hc, Nat.zero_add]
        have hd := Nat.div_add_mod a 2
        rw [hp, Nat.add_zero] at hd
        exact hd
      · rw [hp]
        have hc : ((1 : Nat) = 1 ∨ (0 : Nat) = 1) := Or.inl rfl
        rw [ite_eq_left hc, Nat.add_comm]
        have hd := Nat.div_add_mod a 2
        rw [hp] at hd
        exact hd

private theorem orBits_shift (k n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ k) :
    orBits (k + n) (a * 2 ^ k) b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
      have hb0 : b = 0 := Nat.lt_one_iff.mp (by simpa using hb)
      subst b
      rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      exact orBits_zero n a ha
  | succ k ih =>
      have hb2 : b / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        rw [Nat.pow_succ] at hb
        exact hb
      have hpow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm]
      have hord : (k + 1) + n = (k + n) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 n, Nat.add_assoc]
      rw [hord, hpow]
      show (if 2 * (a * 2 ^ k) % 2 = 1 ∨ b % 2 = 1 then 1 else 0) +
          2 * orBits (k + n) (2 * (a * 2 ^ k) / 2) (b / 2) =
          2 * (a * 2 ^ k) + b
      have hdiv : 2 * (a * 2 ^ k) / 2 = a * 2 ^ k :=
        Nat.mul_div_right (a * 2 ^ k) (by decide : 0 < 2)
      have hmod : 2 * (a * 2 ^ k) % 2 = 0 := by
        rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
      rw [hdiv, hmod, ih (b / 2) hb2]
      have hbdef := Nat.div_add_mod b 2
      rcases Nat.mod_two_eq_zero_or_one b with hbpar | hbpar
      · rw [hbpar] at hbdef ⊢
        have hc : ¬ ((0 : Nat) = 1 ∨ (0 : Nat) = 1) := by decide
        rw [ite_eq_right hc, Nat.zero_add, Nat.mul_add]
        rw [Nat.add_zero] at hbdef
        rw [hbdef]
      · rw [hbpar] at hbdef ⊢
        have hc : ((0 : Nat) = 1 ∨ (1 : Nat) = 1) := Or.inr rfl
        rw [ite_eq_left hc, Nat.mul_add]
        have hb' : b = 1 + 2 * (b / 2) := by
          rw [Nat.add_comm]
          exact hbdef.symm
        have hrhs : 2 * (a * 2 ^ k) + b =
            2 * (a * 2 ^ k) + (1 + 2 * (b / 2)) :=
          congrArg (fun t => 2 * (a * 2 ^ k) + t) hb'
        rw [hrhs]
        calc
          1 + (2 * (a * 2 ^ k) + 2 * (b / 2))
              = (1 + 2 * (a * 2 ^ k)) + 2 * (b / 2) :=
                (Nat.add_assoc 1 (2 * (a * 2 ^ k)) (2 * (b / 2))).symm
          _ = (2 * (a * 2 ^ k) + 1) + 2 * (b / 2) := by
                rw [Nat.add_comm 1 (2 * (a * 2 ^ k))]
          _ = 2 * (a * 2 ^ k) + (1 + 2 * (b / 2)) :=
                Nat.add_assoc (2 * (a * 2 ^ k)) 1 (2 * (b / 2))

private theorem andBits_zero (n a : Nat) : andBits n a 0 = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      show (if a % 2 = 1 ∧ 0 % 2 = 1 then 1 else 0) +
          2 * andBits n (a / 2) (0 / 2) = 0
      rw [show (0 : Nat) / 2 = 0 from rfl, ih (a / 2)]
      have hc : ¬ (a % 2 = 1 ∧ (0 : Nat) % 2 = 1) := by
        intro h
        exact absurd h.2 (by decide)
      rw [ite_eq_right hc, Nat.mul_zero, Nat.add_zero]

private theorem two_mul_pred_split (q : Nat) : 2 * (q + 1) - 1 = 2 * q + 1 := by
  rw [Nat.mul_succ]
  change 2 * q + 2 - 1 = 2 * q + 1
  have h : 2 * q + 2 = (2 * q + 1) + 1 := by
    rw [Nat.add_assoc]
  rw [h, Nat.add_sub_cancel]

private theorem mask_of_succ (k : Nat) :
    let q := 2 ^ k - 1
    2 ^ (k + 1) - 1 = 2 * q + 1 := by
  intro q
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hP : q + 1 = 2 ^ k := Nat.sub_one_add_one_eq_of_pos hk
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← hP]
  exact two_mul_pred_split q

private theorem mask_mod_two (q : Nat) : (2 * q + 1) % 2 = 1 := by
  rw [Nat.add_comm (2 * q) 1, Nat.add_mul_mod_self_left]

private theorem mask_div_two (q : Nat) : (2 * q + 1) / 2 = q := by
  rw [Nat.add_comm (2 * q) 1, Nat.add_mul_div_left 1 q (by decide : 0 < 2)]
  change (1 : Nat) / 2 + q = q
  rw [show (1 : Nat) / 2 = 0 from rfl, Nat.zero_add]

private theorem mod_lt_two (r : Nat) (hr : r < 2) : r ≤ 1 := by
  have h : r < Nat.succ 1 := hr
  exact Nat.lt_succ_iff.mp h

private theorem two_mul_add_lt (q M r : Nat) (hq : q < M) (hr : r < 2) :
    2 * q + r < 2 * M := by
  have hq1 : q + 1 ≤ M := Nat.succ_le_of_lt hq
  have hmul : 2 * (q + 1) ≤ 2 * M := Nat.mul_le_mul_left 2 hq1
  have hle : 2 * q + r ≤ 2 * q + 1 :=
    Nat.add_le_add_left (mod_lt_two r hr) (2 * q)
  have hlt : 2 * q + 1 < 2 * (q + 1) := by
    rw [Nat.mul_succ]
    exact Nat.lt_succ_self (2 * q + 1)
  exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le hlt hmul)

private theorem two_mul_add_mod (q M r : Nat) (hM : 0 < M) (hr : r < 2) :
    (2 * q + r) % (2 * M) = 2 * (q % M) + r := by
  have hq := Nat.div_add_mod q M
  have h2q : 2 * q = (2 * M) * (q / M) + 2 * (q % M) := by
    have hq2 : 2 * q = 2 * (M * (q / M) + q % M) :=
      congrArg (fun x => 2 * x) hq.symm
    rw [hq2, Nat.mul_add, ← Nat.mul_assoc]
  have hsplit : 2 * q + r =
      (2 * (q % M) + r) + (2 * M) * (q / M) := by
    rw [h2q]
    calc
      (2 * M) * (q / M) + 2 * (q % M) + r
          = (2 * M) * (q / M) + (2 * (q % M) + r) :=
            Nat.add_assoc ((2 * M) * (q / M)) (2 * (q % M)) r
      _ = (2 * (q % M) + r) + (2 * M) * (q / M) :=
            Nat.add_comm ((2 * M) * (q / M)) (2 * (q % M) + r)
  rw [hsplit, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (two_mul_add_lt (q % M) M r (Nat.mod_lt q hM) hr)

private theorem andBits_mask (k n a : Nat) :
    andBits (k + n) a (2 ^ k - 1) = a % 2 ^ k := by
  induction k generalizing a with
  | zero =>
      rw [Nat.zero_add, Nat.pow_zero, Nat.sub_self, Nat.mod_one]
      exact andBits_zero n a
  | succ k ih =>
      have hord : (k + 1) + n = (k + n) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 n, Nat.add_assoc]
      have hmask : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
        have h := mask_of_succ k
        exact h
      have hmaskmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
        rw [hmask]
        exact mask_mod_two (2 ^ k - 1)
      have hmaskdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        rw [hmask]
        exact mask_div_two (2 ^ k - 1)
      rw [hord]
      show (if a % 2 = 1 ∧ (2 ^ (k + 1) - 1) % 2 = 1 then 1 else 0) +
          2 * andBits (k + n) (a / 2) ((2 ^ (k + 1) - 1) / 2) =
          a % 2 ^ (k + 1)
      rw [hmaskmod, hmaskdiv, ih (a / 2)]
      have ha := Nat.div_add_mod a 2
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k from by rw [Nat.pow_succ, Nat.mul_comm]]
      have hM : 0 < 2 ^ k := Nat.two_pow_pos k
      rcases Nat.mod_two_eq_zero_or_one a with hp | hp
      · rw [hp]
        have hc : ¬ ((0 : Nat) = 1 ∧ (1 : Nat) = 1) := by decide
        rw [ite_eq_right hc, Nat.zero_add]
        have ha' : a = 2 * (a / 2) := by
          rw [hp, Nat.add_zero] at ha
          exact ha.symm
        have hrhs : a % (2 * 2 ^ k) = (2 * (a / 2)) % (2 * 2 ^ k) :=
          congrArg (fun x => x % (2 * 2 ^ k)) ha'
        rw [hrhs]
        have hmod := two_mul_add_mod (a / 2) (2 ^ k) 0 hM (by decide)
        rw [Nat.add_zero] at hmod
        exact hmod.symm
      · rw [hp]
        have hc : ((1 : Nat) = 1 ∧ (1 : Nat) = 1) := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, Nat.add_comm]
        rw [hp] at ha
        have ha' : a = 2 * (a / 2) + 1 := ha.symm
        have hrhs : a % (2 * 2 ^ k) = (2 * (a / 2) + 1) % (2 * 2 ^ k) :=
          congrArg (fun x => x % (2 * 2 ^ k)) ha'
        rw [hrhs]
        have hmod := two_mul_add_mod (a / 2) (2 ^ k) 1 hM (by decide)
        exact hmod.symm


theorem handle_bits_or (poolId place generation : Nat)
    (hplace : place < limit) (hgen : generation < limit) :
    orBits 64 (place * limit) generation =
      (handleOf poolId place generation).bits := by
  have ha : place < 2 ^ 32 := by rwa [limit_eq] at hplace
  have hb : generation < 2 ^ 32 := by rwa [limit_eq] at hgen
  have h := orBits_shift 32 32 place generation ha hb
  rw [← limit_eq] at h
  exact h

theorem handle_bits_and (h : Handle) :
    andBits 64 h.bits 4294967295 = h.generation := by
  have hmask : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  have hbits := andBits_mask 32 32 h.bits
  unfold Handle.generation
  rw [hmask, limit_eq]
  exact hbits

private theorem get_cons_zero {α : Type} (a : α) (xs : List α) :
    Formal.Layout.listAt? (a :: xs) 0 = some a := rfl

private theorem get_cons_succ {α : Type} (a : α) (xs : List α) (i : Nat) :
    Formal.Layout.listAt? (a :: xs) (i + 1) = Formal.Layout.listAt? xs i := rfl

private theorem get_some_lt {α : Type} : ∀ {l : List α} {i : Nat} {a : α},
    Formal.Layout.listAt? l i = some a → i < l.length
  | [], i, _, h => by cases i <;> cases h
  | x :: xs, 0, _, _ => by
      rw [List.length_cons]
      exact Nat.zero_lt_succ xs.length
  | x :: xs, i + 1, a, h => by
      rw [get_cons_succ] at h
      have hlt := get_some_lt h
      rw [List.length_cons]
      exact Nat.add_lt_add_right hlt 1

private theorem get_none_of_ge {α : Type} : ∀ {l : List α} {i : Nat},
    l.length ≤ i → Formal.Layout.listAt? l i = none
  | [], i, _ => by cases i <;> rfl
  | x :: xs, 0, h => by
      have hpos : 0 < xs.length + 1 := Nat.succ_pos xs.length
      exact absurd h (Nat.not_le_of_gt hpos)
  | x :: xs, i + 1, h => by
      have hle : xs.length ≤ i := by
        rw [List.length_cons, Nat.add_one] at h
        exact Nat.le_of_succ_le_succ h
      rw [get_cons_succ]
      exact get_none_of_ge hle

private theorem get_none_ge {α : Type} : ∀ {l : List α} {i : Nat},
    Formal.Layout.listAt? l i = none → l.length ≤ i
  | [], i, _ => Nat.zero_le i
  | x :: xs, 0, h => by
      rw [get_cons_zero] at h
      cases h
  | x :: xs, i + 1, h => by
      rw [get_cons_succ] at h
      have hle := get_none_ge h
      rw [List.length_cons, Nat.add_one, Nat.add_one]
      exact Nat.succ_le_succ hle

private theorem mem_get_iff {α : Type} : ∀ {l : List α} {x : α},
    x ∈ l ↔ ∃ i, Formal.Layout.listAt? l i = some x
  | [], x => by
      constructor
      · intro h
        cases h
      · rintro ⟨i, h⟩
        cases i <;> cases h
  | y :: ys, x => by
      constructor
      · intro h
        cases List.mem_cons.mp h with
        | inl hxy =>
          refine ⟨0, ?_⟩
          rw [get_cons_zero]
          exact congrArg some hxy.symm
        | inr hys =>
          rcases (mem_get_iff.mp hys) with ⟨i, hi⟩
          exact ⟨i + 1, by rw [get_cons_succ]; exact hi⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero =>
          rw [get_cons_zero] at hi
          injection hi with hx
          rw [hx]
          exact List.mem_cons.mpr (Or.inl rfl)
        | succ k =>
          rw [get_cons_succ] at hi
          exact List.mem_cons.mpr (Or.inr (mem_get_iff.mpr ⟨k, hi⟩))

private theorem get_set_same {α : Type} : ∀ (l : List α) (i : Nat) (a : α),
    i < l.length → Formal.Layout.listAt? (l.set i a) i = some a
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, a, _ => by
      rw [List.set_cons_zero]
      exact get_cons_zero a xs
  | x :: xs, i + 1, a, h => by
      have hlt : i < xs.length := by
        rw [List.length_cons, Nat.add_one] at h
        exact Nat.lt_of_succ_lt_succ h
      rw [List.set_cons_succ, get_cons_succ]
      exact get_set_same xs i a hlt

private theorem get_set_ne {α : Type} : ∀ (l : List α) (i j : Nat) (a : α),
    j ≠ i → Formal.Layout.listAt? (l.set i a) j = Formal.Layout.listAt? l j
  | [], _, _, _, _ => rfl
  | x :: xs, 0, 0, _, h => absurd rfl h
  | x :: xs, 0, j + 1, a, _ => by
      rw [List.set_cons_zero, get_cons_succ, get_cons_succ]
  | x :: xs, i + 1, 0, a, _ => by
      rw [List.set_cons_succ, get_cons_zero, get_cons_zero]
  | x :: xs, i + 1, j + 1, a, h => by
      rw [List.set_cons_succ, get_cons_succ, get_cons_succ]
      apply get_set_ne xs i j a
      intro hij
      exact h (congrArg Nat.succ hij)

private theorem get_modify_same {α : Type} : ∀ (l : List α) (i : Nat) (f : α → α) (a : α),
    Formal.Layout.listAt? l i = some a →
      Formal.Layout.listAt? (l.modify i f) i = some (f a)
  | [], i, _, _, h => by cases i <;> cases h
  | x :: xs, 0, f, a, h => by
      rw [get_cons_zero] at h
      injection h with hxa
      subst hxa
      have hm : (x :: xs).modify 0 f = f x :: xs := by
        rw [List.modify_cons]
        exact ite_eq_left rfl
      rw [hm]
      exact get_cons_zero (f x) xs
  | x :: xs, i + 1, f, a, h => by
      rw [get_cons_succ] at h
      have hm : (x :: xs).modify (i + 1) f = x :: xs.modify i f := by
        rw [List.modify_cons]
        apply ite_eq_right
        exact Nat.succ_ne_zero i
      rw [hm, get_cons_succ]
      exact get_modify_same xs i f a h

private theorem get_modify_ne {α : Type} : ∀ (l : List α) (i j : Nat) (f : α → α),
    j ≠ i → Formal.Layout.listAt? (l.modify i f) j = Formal.Layout.listAt? l j
  | [], _, _, _, _ => by rw [List.modify_nil]
  | x :: xs, 0, 0, _, h => absurd rfl h
  | x :: xs, 0, j + 1, f, _ => by
      have hm : (x :: xs).modify 0 f = f x :: xs := by
        rw [List.modify_cons]
        exact ite_eq_left rfl
      rw [hm, get_cons_succ, get_cons_succ]
  | x :: xs, i + 1, 0, f, _ => by
      have hm : (x :: xs).modify (i + 1) f = x :: xs.modify i f := by
        rw [List.modify_cons]
        apply ite_eq_right
        exact Nat.succ_ne_zero i
      rw [hm, get_cons_zero, get_cons_zero]
  | x :: xs, i + 1, j + 1, f, h => by
      have hm : (x :: xs).modify (i + 1) f = x :: xs.modify i f := by
        rw [List.modify_cons]
        apply ite_eq_right
        exact Nat.succ_ne_zero i
      rw [hm, get_cons_succ, get_cons_succ]
      apply get_modify_ne xs i j f
      intro hij
      exact h (congrArg Nat.succ hij)

private theorem get_append_lt {α : Type} : ∀ {l r : List α} {i : Nat},
    i < l.length → Formal.Layout.listAt? (l ++ r) i = Formal.Layout.listAt? l i
  | [], r, i, h => absurd h (Nat.not_lt_zero i)
  | x :: xs, r, 0, _ => rfl
  | x :: xs, r, i + 1, h => by
      have hlt : i < xs.length := by
        rw [List.length_cons, Nat.add_one] at h
        exact Nat.lt_of_succ_lt_succ h
      rw [show (x :: xs) ++ r = x :: (xs ++ r) from rfl]
      rw [get_cons_succ, get_cons_succ]
      exact get_append_lt hlt

private theorem get_append_same {α : Type} : ∀ (l : List α) (a : α),
    Formal.Layout.listAt? (l ++ [a]) l.length = some a
  | [], a => rfl
  | x :: xs, a => by
      rw [List.length_cons, Nat.add_one]
      rw [show (x :: xs) ++ [a] = x :: (xs ++ [a]) from rfl]
      rw [get_cons_succ]
      exact get_append_same xs a

private theorem mem_set_imp {α : Type} : ∀ (l : List α) (i : Nat) (a x : α),
    x ∈ l.set i a → x = a ∨ x ∈ l
  | [], i, a, x, h => by cases h
  | x0 :: xs, 0, a, x, h => by
      rw [List.set_cons_zero] at h
      cases List.mem_cons.mp h with
      | inl hx => exact Or.inl hx
      | inr hx => exact Or.inr (List.mem_cons.mpr (Or.inr hx))
  | x0 :: xs, i + 1, a, x, h => by
      rw [List.set_cons_succ] at h
      cases List.mem_cons.mp h with
      | inl hx => exact Or.inr (List.mem_cons.mpr (Or.inl hx))
      | inr hx =>
        cases mem_set_imp xs i a x hx with
        | inl hxa => exact Or.inl hxa
        | inr hxs => exact Or.inr (List.mem_cons.mpr (Or.inr hxs))

private theorem mem_modify_imp {α : Type} : ∀ (l : List α) (i : Nat) (f : α → α) (x : α),
    x ∈ l.modify i f → x ∈ l ∨ ∃ y ∈ l, x = f y
  | [], _, _, _, h => by
      rw [List.modify_nil] at h
      cases h
  | x0 :: xs, 0, f, x, h => by
      rw [List.modify_zero_cons] at h
      cases List.mem_cons.mp h with
      | inl hx => exact Or.inr ⟨x0, List.mem_cons.mpr (Or.inl rfl), hx⟩
      | inr hx => exact Or.inl (List.mem_cons.mpr (Or.inr hx))
  | x0 :: xs, i + 1, f, x, h => by
      rw [List.modify_succ_cons] at h
      cases List.mem_cons.mp h with
      | inl hx => exact Or.inl (List.mem_cons.mpr (Or.inl hx))
      | inr hx =>
        cases mem_modify_imp xs i f x hx with
        | inl hxs => exact Or.inl (List.mem_cons.mpr (Or.inr hxs))
        | inr hex =>
          rcases hex with ⟨y, hy, hxy⟩
          exact Or.inr ⟨y, List.mem_cons.mpr (Or.inr hy), hxy⟩

private theorem filter_length_cons {α : Type} (p : α → Bool) (a : α) (l : List α) :
    ((a :: l).filter p).length =
      (l.filter p).length + (if p a = true then 1 else 0) := by
  by_cases hp : p a = true
  · rw [List.filter_cons, ite_eq_left hp, ite_eq_left hp, List.length_cons]
  · rw [List.filter_cons, ite_eq_right hp, ite_eq_right hp, Nat.add_zero]

private theorem filter_length_append_single {α : Type} (p : Slot α → Bool)
    (l : List (Slot α)) (s : Slot α) :
    ((l ++ [s]).filter p).length = (l.filter p).length + (if p s = true then 1 else 0) := by
  rw [List.filter_append, List.length_append]
  have hf : (([s] : List (Slot α)).filter p).length = if p s = true then 1 else 0 := by
    rw [show ([s] : List (Slot α)) = s :: [] from rfl, filter_length_cons]
    simp only [List.filter_nil, List.length_nil, Nat.zero_add]
  rw [hf]

private theorem add_swap (a b c : Nat) : (a + b) + c = (a + c) + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

private theorem filter_length_set_of_get {α : Type} (p : Slot α → Bool)
    (l : List (Slot α)) (i : Nat) (old new : Slot α)
    (hget : Formal.Layout.listAt? l i = some old) :
    ((l.set i new).filter p).length + (if p old = true then 1 else 0) =
      (l.filter p).length + (if p new = true then 1 else 0) := by
  induction l generalizing i with
  | nil => cases i <;> cases hget
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [get_cons_zero] at hget
      injection hget with hx
      cases hx
      rw [List.set_cons_zero, filter_length_cons p new xs, filter_length_cons p old xs]
      exact add_swap _ _ _
    | succ k =>
      rw [get_cons_succ] at hget
      rw [List.set_cons_succ, filter_length_cons p x (xs.set k new),
        filter_length_cons p x xs]
      calc
        (((xs.set k new).filter p).length + (if p x = true then 1 else 0)) +
            (if p old = true then 1 else 0)
          = (((xs.set k new).filter p).length + (if p old = true then 1 else 0)) +
              (if p x = true then 1 else 0) := add_swap _ _ _
        _ = ((xs.filter p).length + (if p new = true then 1 else 0)) +
              (if p x = true then 1 else 0) := by rw [ih k hget]
        _ = ((xs.filter p).length + (if p x = true then 1 else 0)) +
              (if p new = true then 1 else 0) := add_swap _ _ _

private theorem filter_length_modify_of_get {α : Type} (p : Slot α → Bool)
    (l : List (Slot α)) (i : Nat) (old : Slot α) (f : Slot α → Slot α)
    (hget : Formal.Layout.listAt? l i = some old) :
    ((l.modify i f).filter p).length + (if p old = true then 1 else 0) =
      (l.filter p).length + (if p (f old) = true then 1 else 0) := by
  induction l generalizing i with
  | nil => cases i <;> cases hget
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [get_cons_zero] at hget
      injection hget with hx
      cases hx
      rw [List.modify_zero_cons, filter_length_cons p (f old) xs,
        filter_length_cons p old xs]
      exact add_swap _ _ _
    | succ k =>
      rw [get_cons_succ] at hget
      rw [List.modify_succ_cons, filter_length_cons p x (xs.modify k f),
        filter_length_cons p x xs]
      calc
        (((xs.modify k f).filter p).length + (if p x = true then 1 else 0)) +
            (if p old = true then 1 else 0)
          = (((xs.modify k f).filter p).length + (if p old = true then 1 else 0)) +
              (if p x = true then 1 else 0) := add_swap _ _ _
        _ = ((xs.filter p).length + (if p (f old) = true then 1 else 0)) +
              (if p x = true then 1 else 0) := by rw [ih k hget]
        _ = ((xs.filter p).length + (if p x = true then 1 else 0)) +
              (if p (f old) = true then 1 else 0) := add_swap _ _ _

private theorem nat_beq_true_iff (a b : Nat) : (a == b) = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ b =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | succ a ih =>
    cases b with
    | zero =>
      constructor
      · intro h; cases h
      · intro h; cases h
    | succ b =>
      rw [Nat.succ.injEq]
      exact ih b

private theorem nat_beq_false_iff (a b : Nat) : (a == b) = false ↔ a ≠ b := by
  constructor
  · intro h heq
    have ht : (a == b) = true := (nat_beq_true_iff a b).mpr heq
    rw [ht] at h
    cases h
  · intro hne
    cases hb : (a == b) with
    | true => exact absurd ((nat_beq_true_iff a b).mp hb) hne
    | false => rfl

private theorem nat_bne_true_iff (a b : Nat) : (a != b) = true ↔ a ≠ b := by
  have hdef : (a != b) = !(a == b) := rfl
  rw [hdef]
  cases h : (a == b) with
  | true =>
      have heq : a = b := (nat_beq_true_iff a b).mp h
      constructor
      · intro hf; cases hf
      · intro hne; exact absurd heq hne
  | false =>
      have hne : a ≠ b := (nat_beq_false_iff a b).mp h
      constructor
      · intro _
        exact hne
      · intro _
        rfl

private theorem bool_eq_false_iff_not_true (b : Bool) : b = false ↔ ¬ b = true := by
  cases b with
  | false =>
      constructor
      · intro _ h
        cases h
      · intro _
        rfl
  | true =>
      constructor
      · intro h
        cases h
      · intro h
        exact absurd rfl h

private theorem get_modify_none {α : Type} {l : List α} {i : Nat} {f : α → α}
    (h : Formal.Layout.listAt? l i = none) :
    Formal.Layout.listAt? (l.modify i f) i = none := by
  have hge : l.length ≤ i := get_none_ge h
  apply get_none_of_ge
  rw [List.length_modify f l i]
  exact hge

private theorem get_modify_some {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α}
    (hx : Formal.Layout.listAt? (l.modify i f) i = some x) :
    ∃ y, Formal.Layout.listAt? l i = some y ∧ x = f y := by
  cases hy : Formal.Layout.listAt? l i with
  | none =>
      have hnone := get_modify_none (l := l) (i := i) (f := f) hy
      rw [hnone] at hx
      cases hx
  | some y =>
      have hsome := get_modify_same l i f y hy
      rw [hsome] at hx
      injection hx with hxy
      exact ⟨y, rfl, hxy.symm⟩

private theorem option_isSome_true_iff {α : Type} (o : Option α) :
    o.isSome = true ↔ ∃ x, o = some x := by
  cases o with
  | none =>
      constructor
      · intro h; cases h
      · rintro ⟨x, h⟩; cases h
  | some x =>
      constructor
      · intro _; exact ⟨x, rfl⟩
      · intro _; rfl

private theorem option_isSome_false_iff {α : Type} (o : Option α) :
    o.isSome = false ↔ o = none := by
  cases o with
  | none =>
      constructor
      · intro _; rfl
      · intro _; rfl
  | some x =>
      constructor
      · intro h; cases h
      · intro h; cases h

private theorem option_map_isSome {α : Type} (f : α → α) (o : Option α) :
    (o.map f).isSome = o.isSome := by
  cases o with
  | none => rfl
  | some x => rfl

private theorem has_true_iff {α : Type} (p : Pool α) (h : Handle) :
    has p h = true ↔
      h.poolId = p.id ∧ h.generation ≠ 0 ∧
        ∃ s, Formal.Layout.listAt? p.slots h.place = some s ∧
          s.generation = h.generation := by
  unfold Formal.Pool.has
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hpid, hgen⟩, hslot⟩
    refine ⟨(nat_beq_true_iff h.poolId p.id).mp hpid,
      (nat_bne_true_iff h.generation 0).mp hgen, ?_⟩
    cases hs : Formal.Layout.listAt? p.slots h.place with
    | none =>
        rw [hs] at hslot
        cases hslot
    | some s =>
        rw [hs] at hslot
        exact ⟨s, rfl, (nat_beq_true_iff s.generation h.generation).mp hslot⟩
  · rintro ⟨hpid, hgen, ⟨s, hslot, hsg⟩⟩
    refine ⟨⟨(nat_beq_true_iff h.poolId p.id).mpr hpid,
      (nat_bne_true_iff h.generation 0).mpr hgen⟩, ?_⟩
    rw [hslot]
    exact (nat_beq_true_iff s.generation h.generation).mpr hsg

private theorem has_false_iff {α : Type} (p : Pool α) (h : Handle) :
    has p h = false ↔ ¬ has p h = true :=
  bool_eq_false_iff_not_true (has p h)

private theorem get_eq_none_of_has_false {α : Type} {p : Pool α} {h : Handle}
    (hf : has p h = false) : Formal.Pool.get p h = none := by
  unfold Formal.Pool.get
  rw [hf]
  rfl

private theorem has_congr {α : Type} {p q : Pool α} {h : Handle}
    (hid : q.id = p.id)
    (hlook : Formal.Layout.listAt? q.slots h.place =
      Formal.Layout.listAt? p.slots h.place) :
    has q h = has p h := by
  unfold Formal.Pool.has
  rw [hid, hlook]

private theorem has_eq_of_id_slot_gen {α : Type} {p q : Pool α} {h : Handle}
    (hid : q.id = p.id) {sp sq : Slot α}
    (hp : Formal.Layout.listAt? p.slots h.place = some sp)
    (hq : Formal.Layout.listAt? q.slots h.place = some sq)
    (hgen : sq.generation = sp.generation) :
    has q h = has p h := by
  unfold Formal.Pool.has
  rw [hid, hp, hq]
  dsimp only
  rw [hgen]

private theorem get_congr {α : Type} {p q : Pool α} {h : Handle}
    (hid : q.id = p.id) (hhas : has q h = has p h)
    (hlook : Formal.Layout.listAt? q.slots h.place =
      Formal.Layout.listAt? p.slots h.place) :
    Formal.Pool.get q h = Formal.Pool.get p h := by
  unfold Formal.Pool.get
  cases hp : has p h with
  | false =>
      have hq : has q h = false := by
        rw [hhas, hp]
      have hnotQ : ¬ has q h = true := (has_false_iff q h).mp hq
      rw [ite_eq_right hnotQ]
      rw [ite_eq_right (by decide : ¬ ((false : Bool) = true))]
  | true =>
      have hq : has q h = true := by
        rw [hhas, hp]
      rw [ite_eq_left hq, ite_eq_left (show ((true : Bool) = true) from rfl), hlook]

private theorem get_eq_slot_value {α : Type} (p : Pool α) (h : Handle) (s : Slot α)
    (hhas : has p h = true) (hs : Formal.Layout.listAt? p.slots h.place = some s) :
    Formal.Pool.get p h = s.value := by
  unfold Formal.Pool.get
  rw [ite_eq_left hhas]
  rw [hs]
  rfl

private theorem remove_some_has {α : Type} {p q : Pool α} {h : Handle}
    (gone : remove p h = some q) : has p h = true := by
  unfold Formal.Pool.remove at gone
  cases hh : has p h with
  | true => rfl
  | false =>
      rw [hh] at gone
      cases gone

private theorem edit_some_has {α : Type} {p q : Pool α} {h : Handle} {f : α → α}
    (done : edit p h f = some q) : has p h = true := by
  unfold Formal.Pool.edit at done
  cases hh : has p h with
  | true => rfl
  | false =>
      rw [hh] at done
      cases done

private theorem insert_nil_spec {α : Type} (p : Pool α) (value : α) (h : Handle) (q : Pool α)
    (hfree : p.free = []) (made : insert p value = some (h, q)) :
    p.slots.length < limit ∧
      q = ⟨p.id, p.slots ++ [⟨1, some value⟩], [], p.count + 1⟩ ∧
      h = handleOf p.id p.slots.length 1 := by
  unfold Formal.Pool.insert at made
  rw [hfree] at made
  dsimp only at made
  rw [if_pos rfl] at made
  split at made
  · rename_i hlt
    have hlook : Formal.Layout.listAt? (p.slots ++ [⟨1, some value⟩]) p.slots.length =
        some ⟨1, some value⟩ := get_append_same p.slots ⟨1, some value⟩
    rw [hlook] at made
    injection made with hpair
    injection hpair with hh hq
    refine ⟨hlt, ?_, ?_⟩
    · exact hq.symm
    · exact hh.symm
  · cases made

private theorem insert_cons_spec {α : Type} (p : Pool α) (value : α) (top : Nat) (rest : List Nat)
    (h : Handle) (q : Pool α)
    (hfree : p.free = top :: rest) (hne : top ≠ p.slots.length)
    (made : insert p value = some (h, q)) :
    top < limit ∧
      ∃ old slot,
        Formal.Layout.listAt? p.slots top = some old ∧
        slot = { old with value := some value } ∧
        q = ⟨p.id, p.slots.modify top (fun s => { s with value := some value }), rest,
          p.count + 1⟩ ∧
        h = handleOf p.id top slot.generation := by
  unfold Formal.Pool.insert at made
  rw [hfree] at made
  dsimp only at made
  rw [ite_eq_right hne] at made
  split at made
  · rename_i hlt
    cases hlook : Formal.Layout.listAt? (p.slots.modify top
        (fun s => { s with value := some value })) top with
    | none =>
        rw [hlook] at made
        cases made
    | some slot =>
        rw [hlook] at made
        rcases get_modify_some hlook with ⟨old, hold, hslot⟩
        injection made with hpair
        injection hpair with hh hq
        exact ⟨hlt, old, slot, hold, hslot, hq.symm, hh.symm⟩
  · cases made

private theorem one_lt_limit : 1 < limit := by decide

private theorem length_append_single {α : Type} (l : List α) (x : α) :
    (l ++ [x]).length = l.length + 1 := by
  rw [List.length_append]
  rfl

private theorem get_some_unique {α : Type} {l : List α} {i : Nat} {a b : α}
    (ha : Formal.Layout.listAt? l i = some a)
    (hb : Formal.Layout.listAt? l i = some b) : a = b := by
  rw [ha] at hb
  injection hb with h

private theorem slot_gen_lt {α : Type} {p : Pool α} (good : Good p) {i : Nat} {s : Slot α}
    (hs : Formal.Layout.listAt? p.slots i = some s) : s.generation < limit :=
  good.generations s ((mem_get_iff (l := p.slots) (x := s)).mpr ⟨i, hs⟩)

private theorem get_append_single {α : Type} (l : List α) (a : α) (i : Nat) :
    Formal.Layout.listAt? (l ++ [a]) i =
      if i < l.length then Formal.Layout.listAt? l i
      else if i = l.length then some a else none := by
  by_cases hlt : i < l.length
  · rw [ite_eq_left hlt]
    exact get_append_lt hlt
  · rw [ite_eq_right hlt]
    by_cases heq : i = l.length
    · rw [ite_eq_left heq, heq]
      exact get_append_same l a
    · rw [ite_eq_right heq]
      apply get_none_of_ge
      rw [length_append_single]
      have hle : l.length ≤ i := Nat.le_of_not_lt hlt
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm heq))

private theorem mem_modify_at {α : Type} (l : List α) (i : Nat) (f : α → α) {x : α}
    (hx : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y, Formal.Layout.listAt? l i = some y ∧ x = f y := by
  rcases (mem_get_iff (l := l.modify i f) (x := x)).mp hx with ⟨j, hj⟩
  by_cases hji : j = i
  · subst j
    rcases get_modify_some hj with ⟨y, hy, hxy⟩
    exact Or.inr ⟨y, hy, hxy⟩
  · apply Or.inl
    apply (mem_get_iff (l := l) (x := x)).mpr
    refine ⟨j, ?_⟩
    rw [get_modify_ne l i j f hji] at hj
    exact hj

private theorem free_cons_nodup {α : Type} {p : Pool α} (good : Good p) {top : Nat}
    {rest : List Nat} (hfree : p.free = top :: rest) : top ∉ rest ∧ rest.Nodup := by
  have hn := good.freeOnce
  rw [hfree] at hn
  exact List.nodup_cons.mp hn

private theorem has_place_lt {α : Type} {p : Pool α} {h : Handle}
    (hhas : has p h = true) : h.place < p.slots.length := by
  rcases (has_true_iff p h).mp hhas with ⟨_, _, s, hs, _⟩
  exact get_some_lt hs

private theorem issued_slot {α : Type} {p : Pool α} {h : Handle}
    (old : Issued p h) (hhas : has p h = true) :
    ∃ s, Formal.Layout.listAt? p.slots h.place = some s ∧
      s.generation = h.generation ∧ s.value.isSome = true := by
  rcases old with ⟨_, _, _, s, hs, hcases⟩
  rcases (has_true_iff p h).mp hhas with ⟨_, hgen_ne, s2, hs2, hs2gen⟩
  have hsame : s = s2 := get_some_unique hs hs2
  have hsgen : s.generation = h.generation := by
    rw [hsame]
    exact hs2gen
  refine ⟨s, hs, hsgen, ?_⟩
  rcases hcases with hzero | hrest
  · rw [hsgen] at hzero
    exact absurd hzero hgen_ne
  · rcases hrest with hlt | ⟨_, hsome⟩
    · rw [hsgen] at hlt
      exact absurd hlt (Nat.lt_irrefl h.generation)
    · exact hsome

private theorem issued_place_not_free {α : Type} {p : Pool α} {h : Handle}
    (good : Good p) (old : Issued p h) (hhas : has p h = true) :
    h.place ∉ p.free := by
  intro hmem
  rcases (good.freePlaces h.place).mp hmem with ⟨s0, hs0, hval0, _⟩
  rcases issued_slot old hhas with ⟨s, hs, _, hsome⟩
  have hsame : s = s0 := get_some_unique hs hs0
  have hval : s.value = none := by
    rw [hsame]
    exact hval0
  rw [hval] at hsome
  cases hsome

private theorem free_slot {α : Type} {p : Pool α} (good : Good p) {top : Nat}
    {rest : List Nat} (hfree : p.free = top :: rest) :
    ∃ s, Formal.Layout.listAt? p.slots top = some s ∧ s.value = none ∧
      s.generation ≠ 0 := by
  have hmem : top ∈ p.free := by
    rw [hfree]
    exact List.mem_cons.mpr (Or.inl rfl)
  rcases (good.freePlaces top).mp hmem with ⟨s, hs, hval, hgen⟩
  exact ⟨s, hs, hval, hgen⟩

private theorem issued_free_slot_has_false {α : Type} {p : Pool α} {h : Handle}
    (old : Issued p h) {s : Slot α}
    (hs : Formal.Layout.listAt? p.slots h.place = some s) (hval : s.value = none) :
    has p h = false := by
  apply (has_false_iff p h).mpr
  intro hhas
  rcases old with ⟨_, hpos, _, t, ht, hdisj⟩
  have hts : t = s := get_some_unique ht hs
  subst t
  rcases (has_true_iff p h).mp hhas with ⟨_, hgen_ne, s2, hs2, hs2gen⟩
  have hss : s = s2 := get_some_unique hs hs2
  subst s2
  rcases hdisj with hzero | hrest
  · rw [hs2gen] at hzero
    exact hgen_ne hzero
  · rcases hrest with hlt | ⟨heq, hsome⟩
    · rw [← hs2gen] at hlt
      exact Nat.lt_irrefl s.generation hlt
    · rw [hval] at hsome
      cases hsome

private theorem free_cons_lt {α : Type} {p : Pool α} (good : Good p) {top : Nat}
    {rest : List Nat} (hfree : p.free = top :: rest) : top < p.slots.length := by
  have hmem : top ∈ p.free := by
    rw [hfree]
    exact List.mem_cons.mpr (Or.inl rfl)
  rcases (good.freePlaces top).mp hmem with ⟨s, hs, _, _⟩
  exact get_some_lt hs

private theorem zero_lt_limit : 0 < limit := by decide

private theorem replace_good {α : Type} (p : Pool α) (place : Nat) (oldSlot newSlot : Slot α)
    (newFree : List Nat) (good : Good p)
    (hplace_lt : place < p.slots.length)
    (hold : Formal.Layout.listAt? p.slots place = some oldSlot)
    (holdSome : oldSlot.value.isSome = true)
    (hnewVal : newSlot.value = none)
    (hnewGenLt : newSlot.generation < limit)
    (hnotFree : place ∉ p.free)
    (hfreeOnce : newFree.Nodup)
    (hfreeMemEq : ∀ i, i ∈ newFree ↔
      (i = place ∧ newSlot.generation ≠ 0) ∨ i ∈ p.free) :
    Good ⟨p.id, p.slots.set place newSlot, newFree, p.count - 1⟩ := by
  constructor
  · rw [List.length_set]
    exact good.places
  · intro s hs
    rcases mem_set_imp p.slots place newSlot s hs with hnew | holdmem
    · rw [hnew]
      exact hnewGenLt
    · exact good.generations s holdmem
  · exact hfreeOnce
  · intro i
    constructor
    · intro hi
      rcases (hfreeMemEq i).mp hi with hcase | hiOld
      · rcases hcase with ⟨hieq, hgen⟩
        subst i
        exact ⟨newSlot, get_set_same p.slots place newSlot hplace_lt, hnewVal, hgen⟩
      · have hne : i ≠ place := by
          intro heq
          apply hnotFree
          rw [← heq]
          exact hiOld
        rcases (good.freePlaces i).mp hiOld with ⟨s, hs, hval, hgen⟩
        refine ⟨s, ?_, hval, hgen⟩
        rw [get_set_ne p.slots place i newSlot hne]
        exact hs
    · rintro ⟨s, hs, hval, hgen⟩
      by_cases hieq : i = place
      · subst i
        have hlookNew : Formal.Layout.listAt?
            (p.slots.set place newSlot) place = some newSlot :=
          get_set_same p.slots place newSlot hplace_lt
        have hsame : s = newSlot := get_some_unique hs hlookNew
        rw [hsame] at hgen
        exact (hfreeMemEq place).mpr (Or.inl ⟨rfl, hgen⟩)
      · have holdLookup : Formal.Layout.listAt? p.slots i = some s := by
          rw [get_set_ne p.slots place i newSlot hieq] at hs
          exact hs
        have hiOld : i ∈ p.free :=
          (good.freePlaces i).mpr ⟨s, by assumption, hval, hgen⟩
        exact (hfreeMemEq i).mpr (Or.inr hiOld)
  · intro s hs hgen0
    rcases mem_set_imp p.slots place newSlot s hs with hnew | holdmem
    · rw [hnew]
      exact hnewVal
    · exact good.retired s holdmem hgen0
  · have hnewSome : newSlot.value.isSome = false := by
      rw [hnewVal]
      rfl
    have hfl := filter_length_set_of_get (fun s : Slot α => s.value.isSome)
      p.slots place oldSlot newSlot hold
    rw [holdSome, hnewSome] at hfl
    rw [ite_eq_left rfl, ite_eq_right (by decide : ¬ (false = true))] at hfl
    have hfl' : (List.filter (fun s : Slot α => s.value.isSome)
        (p.slots.set place newSlot)).length + 1 =
        (List.filter (fun s : Slot α => s.value.isSome) p.slots).length :=
      Eq.trans hfl (Nat.add_zero _)
    dsimp only
    rw [good.counted, ← hfl']
    exact Nat.add_one_sub_one _

private theorem insert_good_nil {α : Type} (p : Pool α) (value : α) (h : Handle)
    (q : Pool α) (good : Good p) (hfree : p.free = [])
    (made : insert p value = some (h, q)) : Good q := by
  rcases insert_nil_spec p value h q hfree made with ⟨hlt, hq, _⟩
  subst q
  constructor
  · rw [length_append_single]
    exact Nat.succ_le_of_lt hlt
  · intro s hs
    cases List.mem_append.mp hs with
    | inl hold => exact good.generations s hold
    | inr hnew =>
        cases List.mem_cons.mp hnew with
        | inl hsn =>
            rw [hsn]
            exact one_lt_limit
        | inr hnil => cases hnil
  · exact List.nodup_nil
  · intro i
    constructor
    · intro h
      cases h
    · rintro ⟨s, hs, hval, hgen⟩
      rw [get_append_single p.slots ⟨1, some value⟩ i] at hs
      by_cases hlti : i < p.slots.length
      · rw [ite_eq_left hlti] at hs
        have hmem : i ∈ p.free := by
          apply (good.freePlaces i).mpr
          exact ⟨s, by assumption, hval, hgen⟩
        rw [hfree] at hmem
        cases hmem
      · rw [ite_eq_right hlti] at hs
        by_cases heq : i = p.slots.length
        · rw [ite_eq_left heq] at hs
          injection hs with hsn
          rw [← hsn] at hval
          cases hval
        · rw [ite_eq_right heq] at hs
          cases hs
  · intro s hs hgen0
    cases List.mem_append.mp hs with
    | inl hold => exact good.retired s hold hgen0
    | inr hnew =>
        cases List.mem_cons.mp hnew with
        | inl hsn =>
            rw [hsn] at hgen0
            cases hgen0
        | inr hnil => cases hnil
  · rw [filter_length_append_single]
    have hcond : ({ generation := 1, value := some value } : Slot α).value.isSome = true := rfl
    rw [hcond, ite_eq_left rfl, ← good.counted]

private theorem insert_good_cons {α : Type} (p : Pool α) (value : α) (top : Nat)
    (rest : List Nat) (h : Handle) (q : Pool α) (good : Good p)
    (hfree : p.free = top :: rest) (hne : top ≠ p.slots.length)
    (made : insert p value = some (h, q)) : Good q := by
  rcases insert_cons_spec p value top rest h q hfree hne made with
    ⟨hlt, old, slot, hold, hslot, hq, hh⟩
  have hmemFree : top ∈ p.free := by
    rw [hfree]
    exact List.mem_cons.mpr (Or.inl rfl)
  rcases (good.freePlaces top).mp hmemFree with ⟨s0, hs0, hnone0, hgen0⟩
  have hsame : old = s0 := get_some_unique hold hs0
  have hold_none : old.value = none := by
    rw [hsame]
    exact hnone0
  have hold_gen_ne : old.generation ≠ 0 := by
    rw [hsame]
    exact hgen0
  have hrest : top ∉ rest ∧ rest.Nodup := free_cons_nodup good hfree
  subst q
  constructor
  · rw [List.length_modify (fun s : Slot α => { s with value := some value }) p.slots top]
    exact good.places
  · intro s hs
    rcases mem_modify_at p.slots top (fun s : Slot α => { s with value := some value }) hs with
      hold | ⟨y, hy, hxy⟩
    · exact good.generations s hold
    · rw [hxy]
      have hyold : y = old := get_some_unique hy hold
      rw [hyold]
      change old.generation < limit
      exact slot_gen_lt good hold
  · exact hrest.2
  · intro i
    constructor
    · intro hiRest
      have hmemOld : i ∈ p.free := by
        rw [hfree]
        exact List.mem_cons.mpr (Or.inr hiRest)
      rcases (good.freePlaces i).mp hmemOld with ⟨s, hs, hval, hgen⟩
      refine ⟨s, ?_, hval, hgen⟩
      have hne_i : i ≠ top := by
        intro hitop
        subst i
        exact hrest.1 hiRest
      rw [get_modify_ne p.slots top i (fun s : Slot α => { s with value := some value }) hne_i]
      exact hs
    · rintro ⟨s, hs, hval, hgen⟩
      by_cases hitop : i = top
      · subst i
        have hmtop := get_modify_same p.slots top
          (fun s : Slot α => { s with value := some value }) old hold
        have hseq : s = { old with value := some value } := get_some_unique hs hmtop
        rw [hseq] at hval
        cases hval
      · have holdi : Formal.Layout.listAt? p.slots i = some s := by
          rw [get_modify_ne p.slots top i (fun s : Slot α => { s with value := some value })
            hitop] at hs
          exact hs
        have hmemOld : i ∈ p.free :=
          (good.freePlaces i).mpr ⟨s, by assumption, hval, hgen⟩
        rw [hfree] at hmemOld
        cases List.mem_cons.mp hmemOld with
        | inl hit => exact absurd hit hitop
        | inr hir => exact hir
  · intro s hs hgen0
    rcases mem_modify_at p.slots top (fun s : Slot α => { s with value := some value }) hs with
      hold | ⟨y, hy, hxy⟩
    · exact good.retired s hold hgen0
    · have hyold : y = old := get_some_unique hy hold
      rw [hxy, hyold] at hgen0
      change old.generation = 0 at hgen0
      exfalso
      exact hold_gen_ne hgen0
  · have hfl := filter_length_modify_of_get (fun s : Slot α => s.value.isSome)
      p.slots top old (fun s => { s with value := some value }) hold
    have ho : old.value.isSome = false := by
      rw [hold_none]
      rfl
    have hn : ({ generation := old.generation, value := some value } : Slot α).value.isSome =
        true := rfl
    rw [ho, hn, ite_eq_right (by decide : ¬ (false = true)), ite_eq_left rfl,
      Nat.add_zero] at hfl
    rw [good.counted]
    exact hfl.symm

private theorem insert_good {α : Type} (p : Pool α) (value : α) (h : Handle)
    (q : Pool α) (good : Good p) (made : insert p value = some (h, q)) : Good q := by
  cases hfree : p.free with
  | nil => exact insert_good_nil p value h q good hfree made
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      exact insert_good_cons p value top rest h q good hfree hne made

private theorem remove_good {α : Type} (p q : Pool α) (h : Handle) (good : Good p)
    (old : Issued p h) (gone : remove p h = some q) : Good q := by
  have hhas : has p h = true := remove_some_has gone
  have hplace_lt : h.place < p.slots.length := has_place_lt hhas
  have hnotFree : h.place ∉ p.free := issued_place_not_free good old hhas
  rcases issued_slot old hhas with ⟨oldSlot, hold, hslotgen, holdSome⟩
  unfold Formal.Pool.remove at gone
  rw [ite_eq_left hhas] at gone
  by_cases hinc : h.generation < limit - 1
  · rw [ite_eq_left hinc] at gone
    have hq : q = ⟨p.id, p.slots.set h.place ⟨h.generation + 1, none⟩,
        h.place :: p.free, p.count - 1⟩ := by
      injection gone with hq
      exact hq.symm
    subst q
    have hnewGenLt : h.generation + 1 < limit := Nat.succ_lt_of_lt_pred hinc
    apply replace_good p h.place oldSlot ⟨h.generation + 1, none⟩ (h.place :: p.free)
      good hplace_lt hold holdSome rfl hnewGenLt hnotFree
    · exact List.nodup_cons.mpr ⟨hnotFree, good.freeOnce⟩
    · intro i
      constructor
      · intro hi
        cases List.mem_cons.mp hi with
        | inl hieq => exact Or.inl ⟨hieq, Nat.succ_ne_zero _⟩
        | inr hiOld => exact Or.inr hiOld
      · rintro (⟨rfl, _⟩ | hiOld)
        · exact List.mem_cons.mpr (Or.inl rfl)
        · exact List.mem_cons.mpr (Or.inr hiOld)
  · rw [ite_eq_right hinc] at gone
    have hq : q = ⟨p.id, p.slots.set h.place ⟨0, none⟩, p.free, p.count - 1⟩ := by
      injection gone with hq
      exact hq.symm
    subst q
    apply replace_good p h.place oldSlot ⟨0, none⟩ p.free
      good hplace_lt hold holdSome rfl zero_lt_limit hnotFree
    · exact good.freeOnce
    · intro i
      constructor
      · intro hi
        exact Or.inr hi
      · rintro (⟨_, hgen⟩ | hiOld)
        · exact absurd rfl hgen
        · exact hiOld

private theorem bits_eq_place_gen (h : Handle) (small : h.generation < limit) :
    h.bits = h.place * limit + h.generation := by
  unfold Handle.place Handle.generation
  have hdm := Nat.div_add_mod h.bits limit
  rw [Nat.mul_comm limit (h.bits / limit)] at hdm
  exact hdm.symm

private theorem handle_eq_of_fields {h1 h2 : Handle} (hpid : h1.poolId = h2.poolId)
    (hplace : h1.place = h2.place) (hgen : h1.generation = h2.generation)
    (small1 : h1.generation < limit) (small2 : h2.generation < limit) : h1 = h2 := by
  have hb1 := bits_eq_place_gen h1 small1
  have hb2 := bits_eq_place_gen h2 small2
  rw [hplace, hgen] at hb1
  have hbits : h1.bits = h2.bits := hb1.trans hb2.symm
  rcases h1 with ⟨id1, bits1⟩
  rcases h2 with ⟨id2, bits2⟩
  dsimp only at hpid hbits
  rw [hpid, hbits]

private theorem remove_branch {α : Type} (p q : Pool α) (h : Handle)
    (gone : remove p h = some q) :
    (h.generation < limit - 1 ∧
      q = ⟨p.id, p.slots.set h.place ⟨h.generation + 1, none⟩,
        h.place :: p.free, p.count - 1⟩) ∨
    (¬ h.generation < limit - 1 ∧
      q = ⟨p.id, p.slots.set h.place ⟨0, none⟩, p.free, p.count - 1⟩) := by
  have hhas := remove_some_has gone
  unfold Formal.Pool.remove at gone
  rw [ite_eq_left hhas] at gone
  by_cases hinc : h.generation < limit - 1
  · left
    refine ⟨hinc, ?_⟩
    rw [ite_eq_left hinc] at gone
    injection gone with hq
    exact hq.symm
  · right
    refine ⟨hinc, ?_⟩
    rw [ite_eq_right hinc] at gone
    injection gone with hq
    exact hq.symm

private theorem issued_of_same_slot {α : Type} {p q : Pool α} {h : Handle}
    (hid : q.id = p.id)
    (hlook : Formal.Layout.listAt? q.slots h.place =
      Formal.Layout.listAt? p.slots h.place)
    (old : Issued p h) : Issued q h := by
  rcases old with ⟨hpid, hpos, hlt, s, hs, hdisj⟩
  refine ⟨?_, hpos, hlt, s, ?_, hdisj⟩
  · rw [hid]
    exact hpid
  · change Formal.Layout.listAt? q.slots h.place = some s
    rw [hlook, hs]

private theorem insert_preserves_issued {α : Type} (p q : Pool α) (value : α)
    (hnew h : Handle) (good : Good p) (old : Issued p h)
    (made : insert p value = some (hnew, q)) : Issued q h := by
  cases hfree : p.free with
  | nil =>
      rcases insert_nil_spec p value hnew q hfree made with ⟨hlt, hq, _⟩
      have hqid : q.id = p.id := by rw [hq]
      rcases old with ⟨hpid, hpos, hltH, s, hs, hdisj⟩
      have hplace_lt : h.place < p.slots.length := get_some_lt hs
      have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_append_lt hplace_lt
      exact issued_of_same_slot hqid hlook ⟨hpid, hpos, hltH, s, hs, hdisj⟩
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      rcases insert_cons_spec p value top rest hnew q hfree hne made with
        ⟨hlt, oldSlot, slot, hold, hslotEq, hq, hhnew⟩
      have hqid : q.id = p.id := by rw [hq]
      rcases free_slot good hfree with ⟨freeSlot, hfreeLook, hfreeVal, hfreeGen⟩
      have hsameFree : freeSlot = oldSlot := get_some_unique hfreeLook hold
      have oldSlotVal : oldSlot.value = none := by
        rw [← hsameFree]
        exact hfreeVal
      have oldSlotGenNe : oldSlot.generation ≠ 0 := by
        rw [← hsameFree]
        exact hfreeGen
      by_cases hplaceEq : h.place = top
      · rcases old with ⟨hpid, hpos, hltH, s, hs, hdisj⟩
        rw [hplaceEq] at hs
        have hsEq : s = oldSlot := get_some_unique hs hold
        rw [hsEq] at hdisj
        have hltGen : h.generation < oldSlot.generation := by
          rcases hdisj with hzero | hrest
          · exact absurd hzero oldSlotGenNe
          · rcases hrest with hlt | ⟨heq, hsome⟩
            · exact hlt
            · exfalso
              rw [oldSlotVal] at hsome
              cases hsome
        have hlookQ : Formal.Layout.listAt? q.slots h.place = some slot := by
          rw [hplaceEq, hq]
          dsimp only
          rw [hslotEq]
          exact get_modify_same p.slots top
            (fun s => { s with value := some value }) oldSlot hold
        refine ⟨?_, hpos, hltH, slot, hlookQ, Or.inr (Or.inl ?_)⟩
        · rw [hqid]
          exact hpid
        · rw [hslotEq]
          exact hltGen
      · have hlook : Formal.Layout.listAt? q.slots h.place =
            Formal.Layout.listAt? p.slots h.place := by
          rw [hq]
          dsimp only
          exact get_modify_ne p.slots top h.place
            (fun s => { s with value := some value }) hplaceEq
        exact issued_of_same_slot hqid hlook old

private theorem remove_preserves_issued {α : Type} (p q : Pool α) (hArg h : Handle)
    (oldArg : Issued p hArg) (old : Issued p h) (gone : remove p hArg = some q) :
    Issued q h := by
  have hhas : has p hArg = true := remove_some_has gone
  have hplace_lt : hArg.place < p.slots.length := has_place_lt hhas
  rcases issued_slot oldArg hhas with ⟨oldSlot, hold, hsGen, hSome⟩
  have holdGenNe : oldSlot.generation ≠ 0 := by
    rw [hsGen]
    exact ((has_true_iff p hArg).mp hhas).2.1
  rcases remove_branch p q hArg gone with ⟨hinc, hq⟩ | ⟨hnot, hq⟩
  · have hqid : q.id = p.id := by rw [hq]
    by_cases hplaceEq : h.place = hArg.place
    · rcases old with ⟨hpid, hpos, hltH, s, hs, hdisj⟩
      rw [hplaceEq] at hs
      have hsEq : s = oldSlot := get_some_unique hs hold
      rw [hsEq] at hdisj
      have hltNew : h.generation < oldSlot.generation + 1 := by
        rcases hdisj with hzero | hrest
        · exact absurd hzero holdGenNe
        · rcases hrest with hlt | ⟨heq, hsome⟩
          · exact Nat.lt_trans hlt (Nat.lt_succ_self oldSlot.generation)
          · rw [heq]
            exact Nat.lt_succ_self oldSlot.generation
      have hlookQ : Formal.Layout.listAt? q.slots h.place =
          some ⟨hArg.generation + 1, none⟩ := by
        rw [hq, hplaceEq]
        dsimp only
        exact get_set_same p.slots hArg.place
          ⟨hArg.generation + 1, none⟩ hplace_lt
      refine ⟨?_, hpos, hltH, ⟨hArg.generation + 1, none⟩, hlookQ, Or.inr (Or.inl ?_)⟩
      · rw [hqid]
        exact hpid
      · change h.generation < hArg.generation + 1
        rw [← hsGen]
        exact hltNew
    · have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots hArg.place h.place
          ⟨hArg.generation + 1, none⟩ hplaceEq
      exact issued_of_same_slot hqid hlook old
  · have hqid : q.id = p.id := by rw [hq]
    by_cases hplaceEq : h.place = hArg.place
    · rcases old with ⟨hpid, hpos, hltH, s, hs, _⟩
      have hlookQ : Formal.Layout.listAt? q.slots h.place =
          some ⟨0, none⟩ := by
        rw [hq, hplaceEq]
        dsimp only
        exact get_set_same p.slots hArg.place ⟨0, none⟩ hplace_lt
      refine ⟨?_, hpos, hltH, ⟨0, none⟩, hlookQ, Or.inl rfl⟩
      rw [hqid]
      exact hpid
    · have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots hArg.place h.place ⟨0, none⟩ hplaceEq
      exact issued_of_same_slot hqid hlook old

private theorem edit_preserves_issued {α : Type} (p q : Pool α) (hArg : Handle)
    (f : α → α) (h : Handle) (old : Issued p h) (done : edit p hArg f = some q) :
    Issued q h := by
  have hhas : has p hArg = true := edit_some_has done
  unfold Formal.Pool.edit at done
  rw [ite_eq_left hhas] at done
  have hq : q = { p with slots := p.slots.modify hArg.place (fun s => { s with value := s.value.map f }) } := by
    injection done with hq
    exact hq.symm
  have hqid : q.id = p.id := by rw [hq]
  rcases old with ⟨hpid, hpos, hltH, s, hs, hdisj⟩
  by_cases hplaceEq : h.place = hArg.place
  · have hlookP : Formal.Layout.listAt? p.slots hArg.place = some s := by
      rw [hplaceEq] at hs
      exact hs
    have hlookQ : Formal.Layout.listAt? q.slots h.place =
        some { s with value := s.value.map f } := by
      rw [hplaceEq, hq]
      dsimp only
      exact get_modify_same p.slots hArg.place
        (fun s => { s with value := s.value.map f }) s hlookP
    refine ⟨?_, hpos, hltH, { s with value := s.value.map f }, hlookQ, ?_⟩
    · rw [hqid]
      exact hpid
    · rcases hdisj with hzero | hrest
      · left
        rw [hzero]
      · rcases hrest with hlt | ⟨heq, hsome⟩
        · right; left
          change h.generation < s.generation
          exact hlt
        · right; right
          refine ⟨?_, ?_⟩
          · change h.generation = s.generation
            exact heq
          · change (s.value.map f).isSome = true
            rw [option_map_isSome]
            exact hsome
  · have hlook : Formal.Layout.listAt? q.slots h.place =
        Formal.Layout.listAt? p.slots h.place := by
      rw [hq]
      dsimp only
      exact get_modify_ne p.slots hArg.place h.place
        (fun s => { s with value := s.value.map f }) hplaceEq
    exact issued_of_same_slot hqid hlook
      ⟨hpid, hpos, hltH, s, hs, hdisj⟩

private theorem issued_at_free_slot_lt {α : Type} {p : Pool α} {h : Handle} {top : Nat}
    {oldSlot : Slot α} (old : Issued p h) (hplaceEq : h.place = top)
    (hold : Formal.Layout.listAt? p.slots top = some oldSlot)
    (hval : oldSlot.value = none) (hgenNe : oldSlot.generation ≠ 0) :
    h.generation < oldSlot.generation := by
  rcases old with ⟨_, _, _, t, ht, hdisj⟩
  rw [hplaceEq] at ht
  have htEq : t = oldSlot := get_some_unique ht hold
  subst t
  rcases hdisj with hzero | hrest
  · exact absurd hzero hgenNe
  · rcases hrest with hlt | ⟨_, hsome⟩
    · exact hlt
    · rw [hval] at hsome
      cases hsome

private theorem insert_has_eq_of_issued {α : Type} (p q : Pool α) (value : α)
    (hnew h : Handle) (good : Good p) (old : Issued p h)
    (made : insert p value = some (hnew, q)) : has q h = has p h := by
  cases hfree : p.free with
  | nil =>
      rcases insert_nil_spec p value hnew q hfree made with ⟨hlt, hq, _⟩
      have hqid : q.id = p.id := by rw [hq]
      rcases old with ⟨_, _, _, s, hs, _⟩
      have hplace_lt : h.place < p.slots.length := get_some_lt hs
      have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_append_lt hplace_lt
      exact has_congr hqid hlook
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      rcases insert_cons_spec p value top rest hnew q hfree hne made with
        ⟨hlt, oldSlot, slot, hold, hslotEq, hq, _⟩
      have hqid : q.id = p.id := by rw [hq]
      rcases free_slot good hfree with ⟨freeSlot, hfreeLook, hfreeVal, hfreeGen⟩
      have hsameFree : freeSlot = oldSlot := get_some_unique hfreeLook hold
      have oldSlotVal : oldSlot.value = none := by
        rw [← hsameFree]
        exact hfreeVal
      have oldSlotGenNe : oldSlot.generation ≠ 0 := by
        rw [← hsameFree]
        exact hfreeGen
      by_cases hplaceEq : h.place = top
      · have oldFalse : has p h = false :=
          issued_free_slot_has_false old (by rw [hplaceEq]; exact hold) oldSlotVal
        have newFalse : has q h = false := by
          apply (has_false_iff q h).mpr
          intro ht
          rcases (has_true_iff q h).mp ht with ⟨_, _, s, hs, hsg⟩
          rw [hq, hplaceEq] at hs
          dsimp only at hs
          have hlookQ : Formal.Layout.listAt?
              (p.slots.modify top (fun s => { s with value := some value })) top =
              some { oldSlot with value := some value } :=
            get_modify_same p.slots top (fun s => { s with value := some value }) oldSlot hold
          have hssame : s = { oldSlot with value := some value } :=
            get_some_unique hs hlookQ
          rw [hssame] at hsg
          change oldSlot.generation = h.generation at hsg
          have hltGen := issued_at_free_slot_lt old hplaceEq hold oldSlotVal oldSlotGenNe
          rw [hsg] at hltGen
          exact Nat.lt_irrefl h.generation hltGen
        rw [oldFalse, newFalse]
      · have hlook : Formal.Layout.listAt? q.slots h.place =
            Formal.Layout.listAt? p.slots h.place := by
          rw [hq]
          dsimp only
          exact get_modify_ne p.slots top h.place
            (fun s => { s with value := some value }) hplaceEq
        exact has_congr hqid hlook

private theorem edit_has_eq_of_issued {α : Type} (p q : Pool α) (hArg : Handle)
    (f : α → α) (h : Handle) (old : Issued p h)
    (done : edit p hArg f = some q) : has q h = has p h := by
  have hhas : has p hArg = true := edit_some_has done
  unfold Formal.Pool.edit at done
  rw [ite_eq_left hhas] at done
  have hq : q = { p with slots := p.slots.modify hArg.place (fun s => { s with value := s.value.map f }) } := by
    injection done with hq
    exact hq.symm
  have hqid : q.id = p.id := by rw [hq]
  rcases old with ⟨_, _, _, s, hs, _⟩
  by_cases hplaceEq : h.place = hArg.place
  · have hlookQ : Formal.Layout.listAt? q.slots h.place =
        some { s with value := s.value.map f } := by
      rw [hplaceEq, hq]
      dsimp only
      exact get_modify_same p.slots hArg.place
        (fun s => { s with value := s.value.map f }) s (by rw [← hplaceEq]; exact hs)
    exact has_eq_of_id_slot_gen hqid hs hlookQ
      (show ({ s with value := s.value.map f } : Slot α).generation = s.generation from rfl)
  · have hlook : Formal.Layout.listAt? q.slots h.place =
        Formal.Layout.listAt? p.slots h.place := by
      rw [hq]
      dsimp only
      exact get_modify_ne p.slots hArg.place h.place
        (fun s => { s with value := s.value.map f }) hplaceEq
    exact has_congr hqid hlook

private theorem remove_dead_of_issued {α : Type} (p q : Pool α) (hArg h : Handle)
    (oldArg : Issued p hArg) (old : Issued p h) (dead : has p h = false)
    (gone : remove p hArg = some q) : has q h = false := by
  have hhasArg : has p hArg = true := remove_some_has gone
  have hplace_lt : hArg.place < p.slots.length := has_place_lt hhasArg
  rcases issued_slot oldArg hhasArg with ⟨oldSlot, hold, hsGen, _⟩
  have hArgGenNe : hArg.generation ≠ 0 := ((has_true_iff p hArg).mp hhasArg).2.1
  rcases remove_branch p q hArg gone with ⟨hinc, hq⟩ | ⟨hnot, hq⟩
  · have hqid : q.id = p.id := by rw [hq]
    by_cases hplaceEq : h.place = hArg.place
    · apply (has_false_iff q h).mpr
      intro ht
      rcases (has_true_iff q h).mp ht with ⟨_, _, s, hs, hsg⟩
      rw [hq, hplaceEq] at hs
      dsimp only at hs
      have hlookNew : Formal.Layout.listAt?
          (p.slots.set hArg.place ⟨hArg.generation + 1, none⟩) hArg.place =
          some ⟨hArg.generation + 1, none⟩ :=
        get_set_same p.slots hArg.place ⟨hArg.generation + 1, none⟩ hplace_lt
      have hssame : s = ⟨hArg.generation + 1, none⟩ :=
        get_some_unique hs hlookNew
      rw [hssame] at hsg
      change hArg.generation + 1 = h.generation at hsg
      rcases old with ⟨_, _, _, t, ht, hdisj⟩
      rw [hplaceEq] at ht
      have htEq : t = oldSlot := get_some_unique ht hold
      subst t
      rcases hdisj with hzero | hrest
      · rw [hsGen] at hzero
        exact hArgGenNe hzero
      · rcases hrest with hlt | ⟨heq, _⟩
        · rw [hsGen, ← hsg] at hlt
          exact Nat.lt_asymm hlt (Nat.lt_succ_self hArg.generation)
        · rw [hsGen, ← hsg] at heq
          exact Nat.succ_ne_self hArg.generation heq
    · have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots hArg.place h.place
          ⟨hArg.generation + 1, none⟩ hplaceEq
      have hEq := has_congr hqid hlook
      rw [hEq, dead]
  · have hqid : q.id = p.id := by rw [hq]
    by_cases hplaceEq : h.place = hArg.place
    · apply (has_false_iff q h).mpr
      intro ht
      rcases (has_true_iff q h).mp ht with ⟨_, _, s, hs, hsg⟩
      rw [hq, hplaceEq] at hs
      dsimp only at hs
      have hlookNew : Formal.Layout.listAt?
          (p.slots.set hArg.place ⟨0, none⟩) hArg.place = some ⟨0, none⟩ :=
        get_set_same p.slots hArg.place ⟨0, none⟩ hplace_lt
      have hssame : s = ⟨0, none⟩ := get_some_unique hs hlookNew
      rw [hssame] at hsg
      change (0 : Nat) = h.generation at hsg
      have hpos : 1 ≤ h.generation := old.2.1
      have hne : h.generation ≠ 0 :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hpos)
      exact hne hsg.symm
    · have hlook : Formal.Layout.listAt? q.slots h.place =
          Formal.Layout.listAt? p.slots h.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots hArg.place h.place ⟨0, none⟩ hplaceEq
      have hEq := has_congr hqid hlook
      rw [hEq, dead]

private theorem edit_good {α : Type} (p q : Pool α) (h : Handle) (f : α → α)
    (good : Good p) (old : Issued p h) (done : edit p h f = some q) : Good q := by
  have hhas : has p h = true := edit_some_has done
  have hplace_lt : h.place < p.slots.length := has_place_lt hhas
  have hnotFree : h.place ∉ p.free := issued_place_not_free good old hhas
  rcases issued_slot old hhas with ⟨oldSlot, hlookup, _, holdSome⟩
  unfold Formal.Pool.edit at done
  rw [ite_eq_left hhas] at done
  have hq : q = { p with slots := p.slots.modify h.place (fun s => { s with value := s.value.map f }) } := by
    injection done with hq
    exact hq.symm
  subst q
  constructor
  · rw [List.length_modify (fun s : Slot α => { s with value := s.value.map f })
      p.slots h.place]
    exact good.places
  · intro s hs
    rcases mem_modify_at p.slots h.place
      (fun s : Slot α => { s with value := s.value.map f }) hs with hold | ⟨y, hy, hxy⟩
    · exact good.generations s hold
    · rw [hxy]
      change y.generation < limit
      exact slot_gen_lt good hy
  · exact good.freeOnce
  · intro i
    constructor
    · intro hi
      have hne : i ≠ h.place := by
        intro heq
        apply hnotFree
        rw [← heq]
        exact hi
      rcases (good.freePlaces i).mp hi with ⟨s, hs, hval, hgen⟩
      refine ⟨s, ?_, hval, hgen⟩
      rw [get_modify_ne p.slots h.place i
        (fun s : Slot α => { s with value := s.value.map f }) hne]
      exact hs
    · rintro ⟨s, hs, hval, hgen⟩
      by_cases hieq : i = h.place
      · subst i
        have hmod := get_modify_same p.slots h.place
          (fun s : Slot α => { s with value := s.value.map f }) oldSlot hlookup
        have hsame : s = { oldSlot with value := oldSlot.value.map f } :=
          get_some_unique hs hmod
        rw [hsame] at hval hgen
        have hvalOld : oldSlot.value = none := by
          apply Option.map_eq_none_iff.mp
          exact hval
        have hgenOld : oldSlot.generation ≠ 0 := hgen
        exact (good.freePlaces h.place).mpr
          ⟨oldSlot, hlookup, hvalOld, hgenOld⟩
      · have holdLookup : Formal.Layout.listAt? p.slots i = some s := by
          rw [get_modify_ne p.slots h.place i
            (fun s : Slot α => { s with value := s.value.map f }) hieq] at hs
          exact hs
        exact (good.freePlaces i).mpr ⟨s, holdLookup, hval, hgen⟩
  · intro s hs hgen0
    rcases mem_modify_at p.slots h.place
      (fun s : Slot α => { s with value := s.value.map f }) hs with hold | ⟨y, hy, hxy⟩
    · exact good.retired s hold hgen0
    · have hyMem : y ∈ p.slots := (mem_get_iff (l := p.slots) (x := y)).mpr
        ⟨h.place, hy⟩
      have hyGen0 : y.generation = 0 := by
        rw [hxy] at hgen0
        exact hgen0
      have hyNone : y.value = none := good.retired y hyMem hyGen0
      rw [hxy, hyNone]
      rfl
  · have hnewSome : ({ generation := oldSlot.generation, value := oldSlot.value.map f } : Slot α).value.isSome = true := by
      change (oldSlot.value.map f).isSome = true
      rw [option_map_isSome]
      exact holdSome
    have hfl := filter_length_modify_of_get (fun s : Slot α => s.value.isSome)
      p.slots h.place oldSlot (fun s => { s with value := s.value.map f }) hlookup
    rw [holdSome, hnewSome] at hfl
    have hnewEq : (List.filter (fun s : Slot α => s.value.isSome)
        (p.slots.modify h.place (fun s => { s with value := s.value.map f }))).length =
        (List.filter (fun s : Slot α => s.value.isSome) p.slots).length :=
      Nat.add_right_cancel hfl
    dsimp only
    rw [good.counted]
    exact hnewEq.symm

private theorem insert_facts {α : Type} (p : Pool α) (value : α) (h : Handle)
    (q : Pool α) (good : Good p) (made : insert p value = some (h, q)) :
    ∃ place slot,
      q.id = p.id ∧
      Formal.Layout.listAt? q.slots place = some slot ∧
      slot.value = some value ∧
      slot.generation < limit ∧
      slot.generation ≠ 0 ∧
      h = handleOf p.id place slot.generation := by
  cases hfree : p.free with
  | nil =>
      rcases insert_nil_spec p value h q hfree made with ⟨hlt, hq, hh⟩
      refine ⟨p.slots.length, ⟨1, some value⟩, ?_, ?_, rfl, one_lt_limit,
        by change (1 : Nat) ≠ 0; decide, hh⟩
      · rw [hq]
      · rw [hq]
        dsimp only
        exact get_append_same p.slots ⟨1, some value⟩
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      rcases insert_cons_spec p value top rest h q hfree hne made with
        ⟨hlt, old, slot, hold, hslot, hq, hh⟩
      have hmemFree : top ∈ p.free := by
        rw [hfree]
        exact List.mem_cons.mpr (Or.inl rfl)
      rcases (good.freePlaces top).mp hmemFree with ⟨s0, hs0, hnone0, hgen0⟩
      have hsame : old = s0 := get_some_unique hold hs0
      have hold_gen_ne : old.generation ≠ 0 := by
        rw [hsame]
        exact hgen0
      have hold_lt : old.generation < limit := slot_gen_lt good hold
      have hslotGen : slot.generation = old.generation := by
        rw [hslot]
      refine ⟨top, slot, ?_, ?_, ?_, ?_, ?_, hh⟩
      · rw [hq]
      · rw [hq]
        dsimp only
        rw [hslot]
        exact get_modify_same p.slots top (fun s => { s with value := some value }) old hold
      · rw [hslot]
      · rw [hslotGen]
        exact hold_lt
      · rw [hslotGen]
        exact hold_gen_ne

theorem empty_good {α : Type} (id : Nat) : Good (empty id : Pool α) := by
  constructor
  · exact Nat.zero_le limit
  · intro s hs
    cases hs
  · exact List.nodup_nil
  · intro i
    constructor
    · intro h
      cases h
    · rintro ⟨s, hs, _, _⟩
      cases i <;> cases hs
  · intro s hs
    cases hs
  · rfl

theorem step_good {α : Type} (p : Pool α) (op : Op α) (good : Good p)
    (fair : Fair p op) : Good (step p op) := by
  cases op with
  | insert value =>
      unfold Formal.Pool.step
      dsimp only
      cases hins : insert p value with
      | none =>
          exact good
      | some pair =>
          rcases pair with ⟨h, q⟩
          have hg := insert_good p value h q good hins
          exact hg
  | remove h =>
      unfold Formal.Pool.step
      dsimp only
      cases hrm : remove p h with
      | none =>
          exact good
      | some q =>
          have hhas := remove_some_has hrm
          have hpid : h.poolId = p.id := ((has_true_iff p h).mp hhas).1
          have issued : Issued p h := fair hpid
          have hg := remove_good p q h good issued hrm
          exact hg
  | edit h f =>
      unfold Formal.Pool.step
      dsimp only
      cases hed : edit p h f with
      | none =>
          exact good
      | some q =>
          have hhas := edit_some_has hed
          have hpid : h.poolId = p.id := ((has_true_iff p h).mp hhas).1
          have issued : Issued p h := fair hpid
          have hg := edit_good p q h f good issued hed
          exact hg

theorem run_good {α : Type} (p : Pool α) (ops : List (Op α)) (good : Good p)
    (fair : FairRun p ops) : Good (run p ops) := by
  induction ops generalizing p with
  | nil => exact good
  | cons op more ih =>
      rcases fair with ⟨hfair, hrest⟩
      exact ih (step p op) (step_good p op good hfair) hrest

/-- A new handle shows the value it was made for. -/
theorem insert_get {α : Type} (p q : Pool α) (value : α) (h : Handle) (good : Good p)
    (made : insert p value = some (h, q)) : get q h = some value := by
  rcases insert_facts p value h q good made with
    ⟨place, slot, hqid, hlook, hval, hgenLt, hgenNe, hh⟩
  have hplace : h.place = place := by
    rw [hh]
    exact handle_place p.id place slot.generation hgenLt
  have hgeneration : h.generation = slot.generation := by
    rw [hh]
    exact handle_generation p.id place slot.generation hgenLt
  have hpid : h.poolId = q.id := by
    rw [hqid, hh]
    rfl
  have hhas : has q h = true := by
    rw [has_true_iff]
    refine ⟨hpid, ?_, ?_⟩
    · rw [hgeneration]
      exact hgenNe
    · refine ⟨slot, ?_, ?_⟩
      · rw [hplace]
        exact hlook
      · exact hgeneration.symm
  have hget := get_eq_slot_value q h slot hhas (by rw [hplace]; exact hlook)
  rw [hget, hval]

/-- A new handle was never given out before. -/
theorem insert_is_new {α : Type} (p q : Pool α) (value : α) (h : Handle) (good : Good p)
    (made : insert p value = some (h, q)) : ¬ Issued p h := by
  intro old
  cases hfree : p.free with
  | nil =>
      rcases insert_nil_spec p value h q hfree made with ⟨hlt, hq, hh⟩
      have hplace : h.place = p.slots.length := by
        rw [hh]
        exact handle_place p.id p.slots.length 1 one_lt_limit
      rcases old with ⟨_, _, _, s, hs, _⟩
      rw [hplace] at hs
      have hnone : Formal.Layout.listAt? p.slots p.slots.length = none :=
        get_none_of_ge (Nat.le_refl _)
      rw [hnone] at hs
      cases hs
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      rcases insert_cons_spec p value top rest h q hfree hne made with
        ⟨hlt, oldSlot, slot, hold, hslotEq, hq, hh⟩
      have hmemFree : top ∈ p.free := by
        rw [hfree]
        exact List.mem_cons.mpr (Or.inl rfl)
      rcases (good.freePlaces top).mp hmemFree with ⟨s0, hs0, hnone0, hgen0⟩
      have hsame : oldSlot = s0 := get_some_unique hold hs0
      have holdNone : oldSlot.value = none := by
        rw [hsame]
        exact hnone0
      have holdGenNe : oldSlot.generation ≠ 0 := by
        rw [hsame]
        exact hgen0
      have hslotGenLt : slot.generation < limit := by
        rw [hslotEq]
        change oldSlot.generation < limit
        exact slot_gen_lt good hold
      have hplace : h.place = top := by
        rw [hh]
        exact handle_place p.id top slot.generation hslotGenLt
      have hgeneration : h.generation = slot.generation := by
        rw [hh]
        exact handle_generation p.id top slot.generation hslotGenLt
      have hslotGen : slot.generation = oldSlot.generation := by
        rw [hslotEq]
      rcases old with ⟨_, _, _, s, hs, hdisj⟩
      rw [hplace] at hs
      have hssame : s = oldSlot := get_some_unique hs hold
      subst s
      rcases hdisj with hzero | hrest
      · exact holdGenNe (hzero)
      · rcases hrest with hlt | ⟨heq, hsome⟩
        · rw [← hslotGen, ← hgeneration] at hlt
          exact Nat.lt_irrefl h.generation hlt
        · rw [holdNone] at hsome
          cases hsome

theorem insert_issues {α : Type} (p q : Pool α) (value : α) (h : Handle) (good : Good p)
    (made : insert p value = some (h, q)) : Issued q h := by
  rcases insert_facts p value h q good made with
    ⟨place, slot, hqid, hlook, hval, hgenLt, hgenNe, hh⟩
  have hplace : h.place = place := by
    rw [hh]
    exact handle_place p.id place slot.generation hgenLt
  have hgeneration : h.generation = slot.generation := by
    rw [hh]
    exact handle_generation p.id place slot.generation hgenLt
  have hpid : h.poolId = q.id := by
    rw [hqid, hh]
    rfl
  have hpos : 1 ≤ h.generation := by
    rw [hgeneration]
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hgenNe)
  have hlt : h.generation < limit := by
    rw [hgeneration]
    exact hgenLt
  refine ⟨hpid, hpos, hlt, slot, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · rw [hplace]
    exact hlook
  · exact hgeneration
  · rw [hval]
    rfl

theorem insert_keeps {α : Type} (p q : Pool α) (value : α) (h other : Handle) (good : Good p)
    (old : Issued p other) (made : insert p value = some (h, q)) :
    get q other = get p other := by
  cases hfree : p.free with
  | nil =>
      rcases insert_nil_spec p value h q hfree made with ⟨hlt, hq, _⟩
      have hqid : q.id = p.id := by rw [hq]
      rcases old with ⟨_, _, _, s, hs, _⟩
      have hother_lt : other.place < p.slots.length := get_some_lt hs
      have hlook : Formal.Layout.listAt? q.slots other.place =
          Formal.Layout.listAt? p.slots other.place := by
        rw [hq]
        dsimp only
        exact get_append_lt hother_lt
      exact get_congr hqid (has_congr hqid hlook) hlook
  | cons top rest =>
      have hne : top ≠ p.slots.length := Nat.ne_of_lt (free_cons_lt good hfree)
      rcases insert_cons_spec p value top rest h q hfree hne made with
        ⟨hlt, oldSlot, slot, hold, hslotEq, hq, hh⟩
      have hqid : q.id = p.id := by rw [hq]
      by_cases heq : other.place = top
      · have holdOther : Formal.Layout.listAt? p.slots other.place = some oldSlot := by
          rw [heq]
          exact hold
        rcases free_slot good hfree with ⟨freeSlot, hfreeLook, hfreeVal, hfreeGen⟩
        have hsameFree : freeSlot = oldSlot := get_some_unique hfreeLook hold
        have holdVal : oldSlot.value = none := by
          rw [← hsameFree]
          exact hfreeVal
        have oldFreeFalse : has p other = false :=
          issued_free_slot_has_false old holdOther holdVal
        have hlookQTop : Formal.Layout.listAt? q.slots other.place = some slot := by
          rw [heq, hq]
          dsimp only
          rw [hslotEq]
          exact get_modify_same p.slots top
            (fun s => { s with value := some value }) oldSlot hold
        have hslotGen : slot.generation = oldSlot.generation := by
          rw [hslotEq]
        have hhasEq : has q other = has p other :=
          has_eq_of_id_slot_gen hqid holdOther hlookQTop hslotGen
        have hasQFalse : has q other = false := by
          rw [hhasEq, oldFreeFalse]
        rw [get_eq_none_of_has_false hasQFalse,
          get_eq_none_of_has_false oldFreeFalse]
      · have hlook : Formal.Layout.listAt? q.slots other.place =
            Formal.Layout.listAt? p.slots other.place := by
          rw [hq]
          dsimp only
          exact get_modify_ne p.slots top other.place
            (fun s => { s with value := some value }) heq
        exact get_congr hqid (has_congr hqid hlook) hlook

theorem insert_refused_iff {α : Type} (p : Pool α) (value : α) (good : Good p) :
    insert p value = none ↔ p.free = [] ∧ p.slots.length = limit := by
  constructor
  · intro hnone
    cases hfree : p.free with
    | cons top rest =>
      exfalso
      have hltlen : top < p.slots.length := free_cons_lt good hfree
      have hlt : top < limit := Nat.lt_of_lt_of_le hltlen good.places
      have hne : top ≠ p.slots.length := Nat.ne_of_lt hltlen
      have hmem : top ∈ p.free := by
        rw [hfree]
        exact List.mem_cons.mpr (Or.inl rfl)
      rcases (good.freePlaces top).mp hmem with ⟨old, hold, _, _⟩
      have hmod : Formal.Layout.listAt? (p.slots.modify top
          (fun s => { s with value := some value })) top =
          some { old with value := some value } :=
        get_modify_same p.slots top (fun s => { s with value := some value }) old hold
      unfold Formal.Pool.insert at hnone
      rw [hfree] at hnone
      dsimp only at hnone
      rw [ite_eq_right hne] at hnone
      rw [ite_eq_left hlt] at hnone
      rw [hmod] at hnone
      cases hnone
    | nil =>
      have hnotlt : ¬ p.slots.length < limit := by
        intro hlt
        unfold Formal.Pool.insert at hnone
        rw [hfree] at hnone
        dsimp only at hnone
        rw [ite_eq_left hlt, ite_eq_left rfl] at hnone
        rw [get_append_same] at hnone
        cases hnone
      have hle : p.slots.length ≤ limit := good.places
      have hge : limit ≤ p.slots.length := Nat.le_of_not_lt hnotlt
      exact ⟨rfl, Nat.le_antisymm hle hge⟩
  · rintro ⟨hfree, hlen⟩
    unfold Formal.Pool.insert
    rw [hfree]
    dsimp only
    rw [hlen]
    exact ite_eq_right (Nat.lt_irrefl limit)

theorem remove_keeps {α : Type} (p q : Pool α) (h other : Handle) (good : Good p)
    (old : Issued p h) (old' : Issued p other) (differ : other ≠ h)
    (gone : remove p h = some q) : get q other = get p other := by
  have hhas : has p h = true := remove_some_has gone
  have hplace_lt : h.place < p.slots.length := has_place_lt hhas
  have hgen_ne : h.generation ≠ 0 := ((has_true_iff p h).mp hhas).2.1
  have hltH : h.generation < limit := old.2.2.1
  rcases issued_slot old hhas with ⟨sH, hlookH, hsHgen, hSomeH⟩
  rcases old' with ⟨hpidO, hposO, hltO, sO, hsO, hdisjO⟩
  by_cases hplaceEq : other.place = h.place
  · rw [hplaceEq] at hsO
    have hsOEq : sO = sH := get_some_unique hsO hlookH
    have hOtherLt : other.generation < h.generation := by
      rcases hdisjO with hzero | hrest
      · exfalso
        rw [hsOEq] at hzero
        rw [hsHgen] at hzero
        exact hgen_ne hzero
      · rcases hrest with hlt | ⟨hgenEq, hsome⟩
        · rwa [hsOEq, hsHgen] at hlt
        · exfalso
          have hEqGen : other.generation = h.generation := by
            rw [hgenEq, hsOEq, hsHgen]
          have hSameHandle : other = h :=
            handle_eq_of_fields (hpidO.trans (old.1.symm)) hplaceEq hEqGen hltO hltH
          exact differ hSameHandle
    have hasPFalse : has p other = false := by
      apply (has_false_iff p other).mpr
      intro ht
      rcases (has_true_iff p other).mp ht with ⟨_, _, s, hs, hsg⟩
      rw [hplaceEq] at hs
      have hsEq : s = sO := get_some_unique hs hsO
      rw [hsEq] at hsg
      have hEqGen : other.generation = h.generation := by
        rw [← hsg, hsOEq, hsHgen]
      rw [hEqGen] at hOtherLt
      exact Nat.lt_irrefl h.generation hOtherLt
    rcases remove_branch p q h gone with ⟨hinc, hq⟩ | ⟨hnot, hq⟩
    · have hasQFalse : has q other = false := by
        apply (has_false_iff q other).mpr
        intro ht
        rcases (has_true_iff q other).mp ht with ⟨_, _, s, hs, hsg⟩
        rw [hq, hplaceEq] at hs
        change Formal.Layout.listAt?
            (p.slots.set h.place ⟨h.generation + 1, none⟩) h.place = some s at hs
        have hlookNew := get_set_same p.slots h.place ⟨h.generation + 1, none⟩ hplace_lt
        have hsame : s = ⟨h.generation + 1, none⟩ := get_some_unique hs hlookNew
        rw [hsame] at hsg
        change h.generation + 1 = other.generation at hsg
        rw [← hsg] at hOtherLt
        exact Nat.lt_asymm hOtherLt (Nat.lt_succ_self h.generation)
      rw [get_eq_none_of_has_false hasQFalse, get_eq_none_of_has_false hasPFalse]
    · have hasQFalse : has q other = false := by
        apply (has_false_iff q other).mpr
        intro ht
        rcases (has_true_iff q other).mp ht with ⟨_, _, s, hs, hsg⟩
        rw [hq, hplaceEq] at hs
        change Formal.Layout.listAt? (p.slots.set h.place ⟨0, none⟩) h.place = some s at hs
        have hlookNew := get_set_same p.slots h.place ⟨0, none⟩ hplace_lt
        have hsame : s = ⟨0, none⟩ := get_some_unique hs hlookNew
        rw [hsame] at hsg
        change (0 : Nat) = other.generation at hsg
        have hOtherNe : other.generation ≠ 0 :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hposO)
        exact hOtherNe hsg.symm
      rw [get_eq_none_of_has_false hasQFalse, get_eq_none_of_has_false hasPFalse]
  · rcases remove_branch p q h gone with ⟨hinc, hq⟩ | ⟨hnot, hq⟩
    · have hqid : q.id = p.id := by rw [hq]
      have hlook : Formal.Layout.listAt? q.slots other.place =
          Formal.Layout.listAt? p.slots other.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots h.place other.place ⟨h.generation + 1, none⟩ hplaceEq
      exact get_congr hqid (has_congr hqid hlook) hlook
    · have hqid : q.id = p.id := by rw [hq]
      have hlook : Formal.Layout.listAt? q.slots other.place =
          Formal.Layout.listAt? p.slots other.place := by
        rw [hq]
        dsimp only
        exact get_set_ne p.slots h.place other.place ⟨0, none⟩ hplaceEq
      exact get_congr hqid (has_congr hqid hlook) hlook

theorem remove_ends {α : Type} (p q : Pool α) (h : Handle) (good : Good p)
    (gone : remove p h = some q) : has q h = false := by
  have hhas := remove_some_has gone
  have hplace_lt : h.place < p.slots.length := has_place_lt hhas
  have hgen_ne : h.generation ≠ 0 := ((has_true_iff p h).mp hhas).2.1
  rcases remove_branch p q h gone with ⟨hinc, hq⟩ | ⟨hnot, hq⟩
  · rw [hq]
    apply (has_false_iff _ h).mpr
    intro ht
    rcases (has_true_iff _ h).mp ht with ⟨_, _, s, hs, hsg⟩
    have hlookNew : Formal.Layout.listAt?
        (p.slots.set h.place ⟨h.generation + 1, none⟩) h.place =
        some ⟨h.generation + 1, none⟩ :=
      get_set_same p.slots h.place ⟨h.generation + 1, none⟩ hplace_lt
    have hsame : s = ⟨h.generation + 1, none⟩ := get_some_unique hs hlookNew
    rw [hsame] at hsg
    change h.generation + 1 = h.generation at hsg
    exact Nat.succ_ne_self h.generation hsg
  · rw [hq]
    apply (has_false_iff _ h).mpr
    intro ht
    rcases (has_true_iff _ h).mp ht with ⟨_, _, s, hs, hsg⟩
    have hlookNew : Formal.Layout.listAt? (p.slots.set h.place ⟨0, none⟩) h.place =
        some ⟨0, none⟩ :=
      get_set_same p.slots h.place ⟨0, none⟩ hplace_lt
    have hsame : s = ⟨0, none⟩ := get_some_unique hs hlookNew
    rw [hsame] at hsg
    change (0 : Nat) = h.generation at hsg
    exact hgen_ne hsg.symm

theorem remove_twice {α : Type} (p q : Pool α) (h : Handle) (good : Good p)
    (gone : remove p h = some q) : remove q h = none := by
  have hfalse := remove_ends p q h good gone
  have hnot : ¬ has q h = true := (has_false_iff q h).mp hfalse
  unfold Formal.Pool.remove
  exact ite_eq_right hnot

theorem edit_changes_one {α : Type} (p q : Pool α) (h other : Handle) (f : α → α)
    (good : Good p) (old : Issued p h) (old' : Issued p other) (done : edit p h f = some q) :
    get q other = if other = h then (get p other).map f else get p other := by
  have hhas : has p h = true := edit_some_has done
  have hplace_lt : h.place < p.slots.length := has_place_lt hhas
  have hgen_ne : h.generation ≠ 0 := ((has_true_iff p h).mp hhas).2.1
  have hltH : h.generation < limit := old.2.2.1
  rcases issued_slot old hhas with ⟨oldSlot, hlookupH, hsGenH, holdSome⟩
  unfold Formal.Pool.edit at done
  rw [ite_eq_left hhas] at done
  have hq : q = { p with slots := p.slots.modify h.place (fun s => { s with value := s.value.map f }) } := by
    injection done with hq
    exact hq.symm
  have hqid : q.id = p.id := by rw [hq]
  by_cases heq : other = h
  · subst other
    rw [ite_eq_left rfl]
    have hmod : Formal.Layout.listAt? q.slots h.place =
        some { oldSlot with value := oldSlot.value.map f } := by
      rw [hq]
      dsimp only
      exact get_modify_same p.slots h.place
        (fun s => { s with value := s.value.map f }) oldSlot hlookupH
    have hhasQ : has q h = true := by
      have hEq := has_eq_of_id_slot_gen hqid hlookupH hmod
        (show ({ oldSlot with value := oldSlot.value.map f } : Slot α).generation =
          oldSlot.generation from rfl)
      rw [hEq, hhas]
    have hgetP := get_eq_slot_value p h oldSlot hhas hlookupH
    have hgetQ := get_eq_slot_value q h
      { oldSlot with value := oldSlot.value.map f } hhasQ hmod
    rw [hgetQ, hgetP]
  · rw [ite_eq_right heq]
    by_cases hplaceEq : other.place = h.place
    · have hlookPOther : Formal.Layout.listAt? p.slots other.place = some oldSlot := by
        rw [hplaceEq]
        exact hlookupH
      have hqSlot : Formal.Layout.listAt? q.slots other.place =
          some { oldSlot with value := oldSlot.value.map f } := by
        rw [hplaceEq, hq]
        dsimp only
        exact get_modify_same p.slots h.place
          (fun s => { s with value := s.value.map f }) oldSlot hlookupH
      have hasPFalse : has p other = false := by
        apply (has_false_iff p other).mpr
        intro ht
        rcases (has_true_iff p other).mp ht with ⟨_, _, s, hs, hsg⟩
        have hsEq : s = oldSlot := get_some_unique hs hlookPOther
        rw [hsEq] at hsg
        have hEqGen : other.generation = h.generation := by
          rw [← hsg, hsGenH]
        have hSameHandle : other = h :=
          handle_eq_of_fields (old'.1.trans (old.1.symm)) hplaceEq hEqGen
            old'.2.2.1 hltH
        exact heq hSameHandle
      have hasQFalse : has q other = false := by
        have hEq := has_eq_of_id_slot_gen hqid hlookPOther hqSlot
          (show ({ oldSlot with value := oldSlot.value.map f } : Slot α).generation =
            oldSlot.generation from rfl)
        rw [hEq, hasPFalse]
      rw [get_eq_none_of_has_false hasQFalse, get_eq_none_of_has_false hasPFalse]
    · have hlook : Formal.Layout.listAt? q.slots other.place =
          Formal.Layout.listAt? p.slots other.place := by
        rw [hq]
        dsimp only
        exact get_modify_ne p.slots h.place other.place
          (fun s => { s with value := s.value.map f }) hplaceEq
      exact get_congr hqid (has_congr hqid hlook) hlook

theorem issued_has_value {α : Type} (p : Pool α) (h : Handle) (good : Good p)
    (old : Issued p h) : has p h = (get p h).isSome := by
  cases hh : has p h with
  | false =>
      rw [get_eq_none_of_has_false hh]
      rfl
  | true =>
      rcases issued_slot old hh with ⟨s, hs, _, hsome⟩
      rw [get_eq_slot_value p h s hh hs, hsome]

theorem step_keeps_issued {α : Type} (p : Pool α) (op : Op α) (h : Handle) (good : Good p)
    (fair : Fair p op) (old : Issued p h) : Issued (step p op) h := by
  cases op with
  | insert value =>
      unfold Formal.Pool.step
      dsimp only
      cases hins : insert p value with
      | none => exact old
      | some pair =>
          rcases pair with ⟨hnew, q⟩
          exact insert_preserves_issued p q value hnew h good old hins
  | remove hArg =>
      unfold Formal.Pool.step
      dsimp only
      cases hrm : remove p hArg with
      | none => exact old
      | some q =>
          have hhas : has p hArg = true := remove_some_has hrm
          have hpid : hArg.poolId = p.id := ((has_true_iff p hArg).mp hhas).1
          have oldArg : Issued p hArg := fair hpid
          exact remove_preserves_issued p q hArg h oldArg old hrm
  | edit hArg f =>
      unfold Formal.Pool.step
      dsimp only
      cases hed : edit p hArg f with
      | none => exact old
      | some q =>
          exact edit_preserves_issued p q hArg f h old hed

private theorem dead_after_step {α : Type} (p : Pool α) (op : Op α) (h : Handle)
    (good : Good p) (fair : Fair p op) (old : Issued p h) (dead : has p h = false) :
    has (step p op) h = false := by
  cases op with
  | insert value =>
      unfold Formal.Pool.step
      dsimp only
      cases hins : insert p value with
      | none => exact dead
      | some pair =>
          rcases pair with ⟨hnew, q⟩
          have hEq := insert_has_eq_of_issued p q value hnew h good old hins
          exact hEq.trans dead
  | remove hArg =>
      unfold Formal.Pool.step
      dsimp only
      cases hrm : remove p hArg with
      | none => exact dead
      | some q =>
          have hhas : has p hArg = true := remove_some_has hrm
          have hpid : hArg.poolId = p.id := ((has_true_iff p hArg).mp hhas).1
          have oldArg : Issued p hArg := fair hpid
          exact remove_dead_of_issued p q hArg h oldArg old dead hrm
  | edit hArg f =>
      unfold Formal.Pool.step
      dsimp only
      cases hed : edit p hArg f with
      | none => exact dead
      | some q =>
          have hEq := edit_has_eq_of_issued p q hArg f h old hed
          exact hEq.trans dead

/-- A handle of a removed value stays dead whatever the program does later. -/
theorem stale_stays_stale {α : Type} (p : Pool α) (ops : List (Op α)) (h : Handle)
    (good : Good p) (fair : FairRun p ops) (old : Issued p h) (dead : has p h = false) :
    has (run p ops) h = false := by
  induction ops generalizing p with
  | nil => exact dead
  | cons op more ih =>
      rcases fair with ⟨hfair, hrest⟩
      have hgood := step_good p op good hfair
      have hold := step_keeps_issued p op h good hfair old
      have hdead := dead_after_step p op h good hfair old dead
      exact ih (step p op) hgood hrest hold hdead

theorem other_pool_refused {α : Type} (p : Pool α) (h : Handle) (foreign : h.poolId ≠ p.id) :
    has p h = false ∧ get p h = none ∧ remove p h = none := by
  have hnot : ¬ has p h = true := by
    intro hh
    exact foreign ((has_true_iff p h).mp hh).1
  have hfalse : has p h = false := (has_false_iff p h).mpr hnot
  refine ⟨hfalse, get_eq_none_of_has_false hfalse, ?_⟩
  unfold Formal.Pool.remove
  exact ite_eq_right hnot

/-- Why `Fair` is needed: a made-up handle would free a place twice. -/
theorem forged_breaks_pool :
    ∃ (p : Pool Nat) (h : Handle), Good p ∧ ¬ Good (step p (.remove h)) := by
  let p0 : Pool Nat := ⟨0, [⟨1, none⟩], [0], 0⟩
  let h0 : Handle := handleOf 0 0 1
  let q0 : Pool Nat := ⟨0, [⟨2, none⟩], [0, 0], 0⟩
  have h0_place : h0.place = 0 := handle_place 0 0 1 one_lt_limit
  have h0_gen : h0.generation = 1 := handle_generation 0 0 1 one_lt_limit
  have base_good : Good p0 := by
    constructor
    · change [⟨1, none⟩].length ≤ limit
      exact Nat.le_of_lt one_lt_limit
    · intro s hs
      cases List.mem_cons.mp hs with
      | inl hsn =>
          rw [hsn]
          exact one_lt_limit
      | inr hnil => cases hnil
    · change [0].Nodup
      rw [List.nodup_cons]
      constructor
      · intro h
        cases h
      · exact List.nodup_nil
    · intro i
      constructor
      · intro hi
        cases List.mem_cons.mp hi with
        | inl hi0 =>
            refine ⟨(⟨1, none⟩ : Slot Nat), ?_, rfl, by decide⟩
            rw [hi0]
            exact get_cons_zero (⟨1, none⟩ : Slot Nat) []
        | inr hnil => cases hnil
      · rintro ⟨s, hs, _, _⟩
        have hlt : i < ([⟨1, none⟩] : List (Slot Nat)).length := get_some_lt hs
        have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa using hlt)
        rw [hi0]
        exact List.mem_cons.mpr (Or.inl rfl)
    · intro s hs hgen
      cases List.mem_cons.mp hs with
      | inl hsn =>
          rw [hsn]
      | inr hnil => cases hnil
    · change 0 = (([⟨1, none⟩] : List (Slot Nat)).filter
        (fun s => s.value.isSome)).length
      rw [show (([⟨1, none⟩] : List (Slot Nat)).filter
          (fun s => s.value.isSome)) = [] from by
        rw [show ([⟨1, none⟩] : List (Slot Nat)) = ⟨1, none⟩ :: [] from rfl,
          List.filter_cons, List.filter_nil]
        exact ite_eq_right (by decide : ¬ ((none : Option Nat).isSome = true))]
      rfl
  have h0_has : has p0 h0 = true := by
    rw [has_true_iff]
    refine ⟨?_, ?_, (⟨1, none⟩ : Slot Nat), ?_, ?_⟩
    · rfl
    · rw [h0_gen]
      decide
    · rw [h0_place]
      exact get_cons_zero (⟨1, none⟩ : Slot Nat) []
    · rw [h0_gen]
  have h0_lt : h0.generation < limit - 1 := by
    rw [h0_gen]
    decide
  have remove_eq : remove p0 h0 = some q0 := by
    unfold Formal.Pool.remove
    rw [ite_eq_left h0_has, ite_eq_left h0_lt]
    rw [h0_place, h0_gen]
    rfl
  have step_eq : step p0 (.remove h0) = q0 := by
    unfold Formal.Pool.step
    dsimp only
    rw [remove_eq]
    rfl
  refine ⟨p0, h0, base_good, ?_⟩
  rw [step_eq]
  intro goodQ
  have hn := goodQ.freeOnce
  change [0, 0].Nodup at hn
  have hmem := (List.nodup_cons.mp hn).1
  exact hmem (List.mem_cons.mpr (Or.inl rfl))

end Formal.Proofs.Pool
