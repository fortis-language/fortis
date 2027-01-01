/-!
Specification of the list actions `find`, `any`, `count`, `keep`, `map` and
`sum`, mirroring `search_into` in `crates/fortis-graph/src/lower/flow.rs`.

A chain such as `list.keep[x](c).map[x](e).find[x](d)` is one loop: an item goes
through every stage before the next item is taken. `drive` is that loop with its
place in the list. `staged` runs each action over the whole result of the one
before it, as with separate expressions and an intermediate binding.

`m` stands for what a condition or an expression may do besides giving a value,
such as stop the program or write a line. An item of a `map` source is a pair.

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Actions

/-- The `keep` and `map` actions between the source and the last action. -/
inductive Stages (m : Type → Type) : Type → Type → Type 1 where
  | done {α : Type} : Stages m α α
  | keep {α β : Type} (cond : α → m Bool) (rest : Stages m α β) : Stages m α β
  | map {α β γ : Type} (change : α → m β) (rest : Stages m β γ) : Stages m α γ

/-- The last action, from its item type to its result type. -/
inductive Final (m : Type → Type) (α : Type) : Type → Type 1 where
  | find (cond : α → m Bool) : Final m α (Option α)
  | any (cond : α → m Bool) : Final m α Bool
  | count (cond : α → m Bool) : Final m α Nat
  | keep (cond : α → m Bool) : Final m α (List α)
  | map {β : Type} (change : α → m β) : Final m α (List β)
  /-- `add` is the checked addition of the item type. -/
  | sum (add : Int → Int → m Int) (value : α → m Int) : Final m α Int

/-- Where the loop goes after an item, with the result so far. -/
inductive Next (ρ : Type) where
  | again (r : ρ)
  | after (r : ρ)

def Next.result {ρ : Type} : Next ρ → ρ
  | .again r => r
  | .after r => r

section Loop
variable {m : Type → Type} [Monad m] {α β ρ : Type}

/-- Takes one item through the stages; `none` when a `keep` drops it. -/
def Stages.item {α β : Type} : Stages m α β → α → m (Option β)
  | .done, x => pure (some x)
  | .keep cond rest, x =>
    cond x >>= fun pass => if pass then rest.item x else pure none
  | .map change rest, x => change x >>= fun y => rest.item y

/-- The result before the first item. -/
def Final.first : {ρ : Type} → Final m α ρ → ρ
  | _, .find _ => none
  | _, .any _ => false
  | _, .count _ => 0
  | _, .keep _ => []
  | _, .map _ => []
  | _, .sum _ _ => (0 : Int)

/-- What the last action does with an item that reached it. -/
def Final.step : {ρ : Type} → Final m α ρ → ρ → α → m (Next ρ)
  | _, .find cond, r, x =>
    cond x >>= fun hit => pure (if hit then .after (some x) else .again r)
  | _, .any cond, r, x =>
    cond x >>= fun hit => pure (if hit then .after true else .again r)
  | _, .count cond, r, x =>
    cond x >>= fun hit => pure (.again (if hit then r + 1 else r))
  | _, .keep cond, r, x =>
    cond x >>= fun hit => pure (.again (if hit then r ++ [x] else r))
  | _, .map change, r, x => change x >>= fun y => pure (.again (r ++ [y]))
  | _, .sum add value, r, x =>
    value x >>= fun y => add r y >>= fun s => pure (.again s)

/-- The body of the loop for one item. -/
def body (stages : Stages m α β) (final : Final m β ρ) (r : ρ) (x : α) :
    m (Next ρ) :=
  stages.item x >>= fun
    | some y => final.step r y
    | none => pure (.again r)

/-- The loop from a place in the list. -/
def drive (stages : Stages m α β) (final : Final m β ρ) (xs : List α)
    (place : Nat) (r : ρ) : m (Next ρ) :=
  if h : place < xs.length then
    body stages final r xs[place] >>= fun
      | .again r' => drive stages final xs (place + 1) r'
      | .after r' => pure (.after r')
  else pure (.again r)
termination_by xs.length - place
decreasing_by exact Nat.sub_lt_sub_left h (Nat.lt_succ_self _)

/-- Runs a chain of actions over a list. -/
def run (stages : Stages m α β) (final : Final m β ρ) (xs : List α) : m ρ :=
  drive stages final xs 0 final.first >>= fun r => pure r.result

/-- `keep` over a whole list. -/
def keepAll (cond : α → m Bool) : List α → m (List α)
  | [] => pure []
  | x :: xs => cond x >>= fun pass => keepAll cond xs >>= fun ys =>
    pure (if pass then x :: ys else ys)

/-- `map` over a whole list. -/
def mapAll (change : α → m β) : List α → m (List β)
  | [] => pure []
  | x :: xs => change x >>= fun y => mapAll change xs >>= fun ys =>
    pure (y :: ys)

/-- Every stage over the whole result of the one before it. -/
def Stages.all {α β : Type} : Stages m α β → List α → m (List β)
  | .done, xs => pure xs
  | .keep cond rest, xs => keepAll cond xs >>= fun ys => rest.all ys
  | .map change rest, xs => mapAll change xs >>= fun ys => rest.all ys

/-- The chain as it is written, action by action. -/
def staged (stages : Stages m α β) (final : Final m β ρ) (xs : List α) : m ρ :=
  stages.all xs >>= fun ys => run .done final ys

/-- Actions that look at every item. -/
def Final.whole : {ρ : Type} → Final m α ρ → Bool
  | _, .find _ => false
  | _, .any _ => false
  | _, .count _ => true
  | _, .keep _ => true
  | _, .map _ => true
  | _, .sum _ _ => true

end Loop

end Formal.Actions
