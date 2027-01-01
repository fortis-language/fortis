import Formal.Spec.Actions

/-!
Proofs for `Formal.Actions`.

- The loop handles the list item by item from the left and leaves it at the
  first `after` (`drive_eq`, `loop_append`).
- Alone, each action gives the result its name says (`find_result`,
  `any_result`, `count_result`, `keep_result`, `map_result`, `sum_result`).
- In `Except`, each invocation depends only on its arguments. A successful
  staged evaluation gives the same result in one loop (`run_of_staged`). For
  actions that visit every item, `staged_of_run` gives the converse. State shared
  between invocations can change the result (`shared_state_changes_results`).
-/

namespace Formal.Proofs.Actions

open Formal.Actions

/-- The first mapping increments a counter. The second mapping reads it. -/
def sharedStateMaps (xs : List Int) : List Int × List Int :=
  let mark (x : Int) : StateM Nat Int := fun n => (x * 10, n + 1)
  let readCount (x : Int) : StateM Nat Int := fun n => (x + Int.ofNat n, n)
  let stages : Stages (StateM Nat) Int Int := .map mark .done
  let last : Final (StateM Nat) Int (List Int) := .map readCount
  ((run stages last xs 0).1, (staged stages last xs 0).1)

theorem shared_state_changes_results :
    sharedStateMaps [1, 2] = ([11, 22], [12, 22]) := by decide +kernel

section Loop
variable {m : Type → Type} [Monad m] {α β ρ : Type}

/-- The loop as a function of the items that are left. -/
def loop (stages : Stages m α β) (final : Final m β ρ) : List α → ρ →
    m (Next ρ)
  | [], r => pure (.again r)
  | x :: xs, r => body stages final r x >>= fun
    | .again r' => loop stages final xs r'
    | .after r' => pure (.after r')

theorem drive_eq (stages : Stages m α β) (final : Final m β ρ) :
    ∀ (rest xs : List α) (place : Nat) (r : ρ), xs.drop place = rest →
      drive stages final xs place r = loop stages final rest r := by
  intro rest
  induction rest with
  | nil =>
    intro xs place r e
    have h : ¬place < xs.length :=
      Nat.not_lt_of_le (List.drop_eq_nil_iff.mp e)
    rw [drive, dite_eq_right h, loop]
  | cons x rest ih =>
    intro xs place r e
    have h : place < xs.length := by
      refine Nat.lt_of_not_le fun hle => ?_
      rw [List.drop_eq_nil_iff.mpr hle] at e
      exact nomatch e
    have e2 := List.drop_eq_getElem_cons h
    rw [e] at e2
    injection e2 with hx hr
    rw [drive, dite_eq_left h, loop, ← hx]
    congr 1
    funext next
    cases next with
    | again r' => exact ih xs (place + 1) r' hr.symm
    | after r' => rfl

theorem run_eq (stages : Stages m α β) (final : Final m β ρ) (xs : List α) :
    run stages final xs =
      loop stages final xs final.first >>= fun r => pure r.result := by
  rw [run, drive_eq stages final xs xs 0 final.first rfl]

/-- The items of the front part are handled before those of the back part, and
after a hit in the front part the back part is not looked at. -/
theorem loop_append [LawfulMonad m] (stages : Stages m α β)
    (final : Final m β ρ) (ys : List α) : ∀ (xs : List α) (r : ρ),
      loop stages final (xs ++ ys) r = loop stages final xs r >>= fun
        | .again r' => loop stages final ys r'
        | .after r' => pure (.after r')
  | [], r => by rw [List.nil_append, loop, pure_bind]
  | x :: xs, r => by
    rw [List.cons_append, loop, loop, bind_assoc]
    congr 1
    funext next
    cases next with
    | again r' => exact loop_append stages final ys xs r'
    | after r' =>
      change _ = pure (Next.after r') >>= _
      rw [pure_bind]

end Loop

/-! ## Single actions -/

section Single
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}

theorem loop_done_cons {ρ : Type} (final : Final m α ρ) (x : α) (xs : List α)
    (r : ρ) : loop .done final (x :: xs) r = final.step r x >>= fun
      | .again r' => loop .done final xs r'
      | .after r' => pure (.after r') := by
  rw [loop, body, Stages.item, pure_bind]

theorem find_result (p : α → Bool) (xs : List α) :
    run (m := m) .done (.find fun x => pure (p x)) xs = pure (xs.find? p) := by
  rw [run_eq, Final.first]
  induction xs with
  | nil => rw [loop, pure_bind]; rfl
  | cons x xs ih =>
    rw [loop_done_cons, Final.step, pure_bind, pure_bind, List.find?_cons]
    cases p x with
    | true => exact pure_bind _ _
    | false => exact ih

theorem any_result (p : α → Bool) (xs : List α) :
    run (m := m) .done (.any fun x => pure (p x)) xs = pure (xs.any p) := by
  rw [run_eq, Final.first]
  induction xs with
  | nil => rw [loop, pure_bind]; rfl
  | cons x xs ih =>
    rw [loop_done_cons, Final.step, pure_bind, pure_bind, List.any_cons]
    cases p x with
    | true => exact pure_bind _ _
    | false => exact ih

theorem count_from (p : α → Bool) : ∀ (xs : List α) (r : Nat),
    loop (m := m) .done (.count fun x => pure (p x)) xs r =
      pure (.again (r + (xs.filter p).length))
  | [], _ => rfl
  | x :: xs, r => by
    rw [loop_done_cons, Final.step, pure_bind, pure_bind, List.filter_cons]
    cases p x with
    | true =>
      refine (count_from p xs (r + 1)).trans ?_
      rw [Nat.add_right_comm]
      rfl
    | false => exact count_from p xs r

theorem count_result (p : α → Bool) (xs : List α) :
    run (m := m) .done (.count fun x => pure (p x)) xs =
      pure (xs.filter p).length := by
  rw [run_eq, count_from, pure_bind, Final.first, Nat.zero_add]
  rfl

theorem keep_from (p : α → Bool) : ∀ (xs r : List α),
    loop (m := m) .done (.keep fun x => pure (p x)) xs r =
      pure (.again (r ++ xs.filter p))
  | [], r => by rw [loop, List.filter_nil, List.append_nil]
  | x :: xs, r => by
    rw [loop_done_cons, Final.step, pure_bind, pure_bind, List.filter_cons]
    cases p x with
    | true =>
      refine (keep_from p xs (r ++ [x])).trans ?_
      rw [List.append_assoc]
      rfl
    | false => exact keep_from p xs r

theorem keep_result (p : α → Bool) (xs : List α) :
    run (m := m) .done (.keep fun x => pure (p x)) xs = pure (xs.filter p) := by
  rw [run_eq, keep_from, pure_bind]
  rfl

theorem map_from (f : α → β) : ∀ (xs : List α) (r : List β),
    loop (m := m) .done (.map fun x => pure (f x)) xs r =
      pure (.again (r ++ xs.map f))
  | [], r => by rw [loop, List.map_nil, List.append_nil]
  | x :: xs, r => by
    rw [loop_done_cons, Final.step, pure_bind, pure_bind]
    refine (map_from f xs (r ++ [f x])).trans ?_
    rw [List.append_assoc]
    rfl

theorem map_result (f : α → β) (xs : List α) :
    run (m := m) .done (.map fun x => pure (f x)) xs = pure (xs.map f) := by
  rw [run_eq, map_from, pure_bind]
  rfl

/-- Checked additions from the left, starting at `r`. -/
def total (add : Int → Int → m Int) : List Int → Int → m Int
  | [], r => pure r
  | y :: ys, r => add r y >>= fun s => total add ys s

theorem sum_from (add : Int → Int → m Int) (f : α → Int) :
    ∀ (xs : List α) (r : Int),
      loop (m := m) .done (.sum add fun x => pure (f x)) xs r =
        total add (xs.map f) r >>= fun s => pure (.again s)
  | [], r => (pure_bind _ _).symm
  | x :: xs, r => by
    rw [loop_done_cons, Final.step, pure_bind, List.map_cons, total,
      bind_assoc, bind_assoc]
    congr 1
    funext s
    rw [pure_bind]
    exact sum_from add f xs s

/-- `sum` starts at zero and adds from the left; each addition is checked. -/
theorem sum_result (add : Int → Int → m Int) (f : α → Int) (xs : List α) :
    run (m := m) .done (.sum add fun x => pure (f x)) xs =
      total add (xs.map f) 0 := by
  rw [run_eq, sum_from, bind_assoc]
  refine Eq.trans ?_ (bind_pure _)
  congr 1
  funext s
  exact pure_bind _ _

end Single

/-! ## Chains

`Except ε` stands for a program that a condition may stop with a code. -/

section Chain
variable {ε α β γ ρ : Type}

theorem ok_bind (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

theorem loop_keep (cond : α → Except ε Bool) (rest : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) : ∀ (xs ys : List α) (r : ρ),
      keepAll cond xs = .ok ys →
        loop (.keep cond rest) final xs r = loop rest final ys r
  | [], ys, r, e => by cases e; rfl
  | x :: xs, ys, r, e => by
    obtain ⟨pass, e1, e⟩ := bind_ok e
    obtain ⟨zs, e2, e⟩ := bind_ok e
    cases e
    rw [loop, body, Stages.item, e1, ok_bind]
    cases pass with
    | false => exact loop_keep cond rest final xs zs r e2
    | true =>
      change _ = loop rest final (x :: zs) r
      rw [loop, body]
      change (_ >>= _) = _
      congr 1
      funext next
      cases next with
      | again r' => exact loop_keep cond rest final xs zs r' e2
      | after r' => rfl

theorem loop_map (change : α → Except ε β) (rest : Stages (Except ε) β γ)
    (final : Final (Except ε) γ ρ) : ∀ (xs : List α) (ys : List β) (r : ρ),
      mapAll change xs = .ok ys →
        loop (.map change rest) final xs r = loop rest final ys r
  | [], ys, r, e => by cases e; rfl
  | x :: xs, ys, r, e => by
    obtain ⟨y, e1, e⟩ := bind_ok e
    obtain ⟨zs, e2, e⟩ := bind_ok e
    cases e
    rw [loop, body, Stages.item, e1, ok_bind, loop, body]
    congr 1
    funext next
    cases next with
    | again r' => exact loop_map change rest final xs zs r' e2
    | after r' => rfl

theorem loop_all {β : Type} : ∀ {α : Type} (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) (xs : List α) (ys : List β) (r : ρ),
      stages.all xs = .ok ys →
        loop stages final xs r = loop .done final ys r
  | _, .done, _, _, _, _, e => by cases e; rfl
  | _, .keep cond rest, final, xs, ys, r, e => by
    obtain ⟨zs, e1, e2⟩ := bind_ok e
    rw [loop_keep cond rest final xs zs r e1]
    exact loop_all rest final zs ys r e2
  | _, .map change rest, final, xs, ys, r, e => by
    obtain ⟨zs, e1, e2⟩ := bind_ok e
    rw [loop_map change rest final xs zs r e1]
    exact loop_all rest final zs ys r e2

/-- When every stage finishes over the whole list, one loop does the same as the
last action over their result: the same value or the same stop. -/
theorem run_of_stages (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) {xs : List α} {ys : List β}
    (e : stages.all xs = .ok ys) : run stages final xs = run .done final ys := by
  rw [run_eq, run_eq, loop_all stages final xs ys _ e]

/-- One loop gives the result of the chain as it is written. -/
theorem run_of_staged (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) {xs : List α} {v : ρ}
    (e : staged stages final xs = .ok v) : run stages final xs = .ok v := by
  obtain ⟨ys, e1, e2⟩ := bind_ok e
  exact (run_of_stages stages final e1).trans e2

/-- An action that looks at every item never leaves the loop early. -/
theorem step_whole (final : Final (Except ε) α ρ) (h : final.whole = true)
    {r r' : ρ} {x : α} : final.step r x ≠ .ok (.after r') := by
  intro e
  cases final with
  | find _ => exact nomatch h
  | any _ => exact nomatch h
  | count _ => obtain ⟨_, _, e⟩ := bind_ok e; exact nomatch e
  | keep _ => obtain ⟨_, _, e⟩ := bind_ok e; exact nomatch e
  | map _ => obtain ⟨_, _, e⟩ := bind_ok e; exact nomatch e
  | sum _ _ =>
    obtain ⟨_, _, e⟩ := bind_ok e
    obtain ⟨_, _, e⟩ := bind_ok e
    exact nomatch e

/-- After an item, a loop of a whole action that finished went on. -/
theorem loop_whole (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) (h : final.whole = true) {x : α}
    {xs : List α} {r : ρ} {v : Next ρ}
    (e : loop stages final (x :: xs) r = .ok v) :
    (∃ o, stages.item x = .ok o) ∧ ∃ r', loop stages final xs r' = .ok v := by
  obtain ⟨next, e1, e2⟩ := bind_ok e
  obtain ⟨o, e3, e4⟩ := bind_ok e1
  refine ⟨⟨o, e3⟩, ?_⟩
  cases next with
  | again r' => exact ⟨r', e2⟩
  | after r' =>
    cases o with
    | none => exact nomatch e4
    | some y => exact absurd e4 (step_whole final h)

theorem keepAll_ok (cond : α → Except ε Bool) (rest : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) (h : final.whole = true) :
    ∀ (xs : List α) (r : ρ) (v : Next ρ),
      loop (.keep cond rest) final xs r = .ok v →
        ∃ ys, keepAll cond xs = .ok ys
  | [], _, _, _ => ⟨[], rfl⟩
  | x :: xs, r, v, e => by
    obtain ⟨⟨_, e1⟩, r', e2⟩ := loop_whole _ final h e
    obtain ⟨pass, e3, _⟩ := bind_ok e1
    obtain ⟨ys, e4⟩ := keepAll_ok cond rest final h xs r' v e2
    exact ⟨if pass then x :: ys else ys, by
      rw [keepAll, e3, ok_bind, e4, ok_bind]; rfl⟩

theorem mapAll_ok (change : α → Except ε β) (rest : Stages (Except ε) β γ)
    (final : Final (Except ε) γ ρ) (h : final.whole = true) :
    ∀ (xs : List α) (r : ρ) (v : Next ρ),
      loop (.map change rest) final xs r = .ok v →
        ∃ ys, mapAll change xs = .ok ys
  | [], _, _, _ => ⟨[], rfl⟩
  | x :: xs, r, v, e => by
    obtain ⟨⟨_, e1⟩, r', e2⟩ := loop_whole _ final h e
    obtain ⟨y, e3, _⟩ := bind_ok e1
    obtain ⟨ys, e4⟩ := mapAll_ok change rest final h xs r' v e2
    exact ⟨y :: ys, by rw [mapAll, e3, ok_bind, e4, ok_bind]; rfl⟩

theorem all_ok {β : Type} : ∀ {α : Type} (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ), final.whole = true →
      ∀ (xs : List α) (r : ρ) (v : Next ρ),
        loop stages final xs r = .ok v → ∃ ys, stages.all xs = .ok ys
  | _, .done, _, _, xs, _, _, _ => ⟨xs, rfl⟩
  | _, .keep cond rest, final, h, xs, r, v, e => by
    obtain ⟨zs, e1⟩ := keepAll_ok cond rest final h xs r v e
    rw [loop_keep cond rest final xs zs r e1] at e
    obtain ⟨ys, e2⟩ := all_ok rest final h zs r v e
    exact ⟨ys, by rw [Stages.all, e1, ok_bind, e2]⟩
  | _, .map change rest, final, h, xs, r, v, e => by
    obtain ⟨zs, e1⟩ := mapAll_ok change rest final h xs r v e
    rw [loop_map change rest final xs zs r e1] at e
    obtain ⟨ys, e2⟩ := all_ok rest final h zs r v e
    exact ⟨ys, by rw [Stages.all, e1, ok_bind, e2]⟩

/-- For an action that looks at every item, one loop finishes only when the
chain as it is written finishes, and with the same result. -/
theorem staged_of_run (stages : Stages (Except ε) α β)
    (final : Final (Except ε) β ρ) (h : final.whole = true) {xs : List α}
    {v : ρ} (e : run stages final xs = .ok v) :
    staged stages final xs = .ok v := by
  have e' := e
  rw [run_eq] at e'
  obtain ⟨n, e1, _⟩ := bind_ok e'
  obtain ⟨ys, e2⟩ := all_ok stages final h xs _ n e1
  rw [staged, e2, ok_bind]
  exact (run_of_stages stages final e2).symm.trans e

end Chain

end Formal.Proofs.Actions
