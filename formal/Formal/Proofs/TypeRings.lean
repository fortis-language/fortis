import Formal.Spec.TypeRings

namespace Formal.Proofs.TypeRings

open Formal.TypeRings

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

private theorem nat_beq_false (a b : Nat) (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd ((nat_beq_true_iff a b).mp hb) h

private theorem contains_true_iff (l : List Nat) (a : Nat) :
    l.contains a = true ↔ a ∈ l := by
  induction l with
  | nil =>
    rw [List.contains_nil]
    constructor
    · intro h; cases h
    · intro h; exact absurd h (List.not_mem_nil)
  | cons x xs ih =>
    rw [List.contains_cons, Bool.or_eq_true]
    constructor
    · intro h
      cases h with
      | inl h1 => exact List.mem_cons.mpr (Or.inl ((nat_beq_true_iff a x).mp h1))
      | inr h2 => exact List.mem_cons.mpr (Or.inr (ih.mp h2))
    · intro h
      cases List.mem_cons.mp h with
      | inl h1 => exact Or.inl ((nat_beq_true_iff a x).mpr h1)
      | inr h2 => exact Or.inr (ih.mpr h2)

private theorem mem_split {α : Type} {x : α} {l : List α} (h : x ∈ l) :
    ∃ pre post, l = pre ++ x :: post := by
  induction l with
  | nil => exact absurd h (List.not_mem_nil)
  | cons y ys ih =>
    cases List.mem_cons.mp h with
    | inl hxy => exact ⟨[], ys, by rw [hxy]; rfl⟩
    | inr hys =>
      rcases ih hys with ⟨pre, post, hys_eq⟩
      exact ⟨y :: pre, post, by rw [hys_eq]; rfl⟩

private theorem getConsZero {α : Type} (x : α) (xs : List α) :
    Formal.Layout.listAt? (x :: xs) 0 = some x := rfl

private theorem getConsSucc {α : Type} (x : α) (xs : List α) (i : Nat) :
    Formal.Layout.listAt? (x :: xs) (i + 1) = Formal.Layout.listAt? xs i := rfl

private theorem mem_of_getElem? {α : Type} : ∀ {l : List α} {i : Nat} {a : α},
    Formal.Layout.listAt? l i = some a → a ∈ l
  | [], i, a, h => by cases i <;> cases h
  | x :: xs, 0, a, h => by
      rw [getConsZero] at h
      injection h with h
      rw [← h]
      exact List.mem_cons.mpr (Or.inl rfl)
  | x :: xs, i + 1, a, h => by
      rw [getConsSucc] at h
      exact List.mem_cons.mpr (Or.inr (mem_of_getElem? h))

private theorem getElem?_some_lt {α : Type} : ∀ {l : List α} {i : Nat} {a : α},
    Formal.Layout.listAt? l i = some a → i < l.length
  | [], i, a, h => by cases i <;> cases h
  | x :: xs, 0, a, _ => by
      rw [List.length_cons, Nat.add_one]
      exact Nat.succ_pos xs.length
  | x :: xs, i + 1, a, h => by
      rw [getConsSucc] at h
      have hlt := getElem?_some_lt h
      rw [List.length_cons, Nat.add_one, Nat.add_one]
      exact Nat.succ_lt_succ hlt

private theorem getElem?_none_ge {α : Type} : ∀ {l : List α} {i : Nat},
    Formal.Layout.listAt? l i = none → l.length ≤ i
  | [], i, _ => Nat.zero_le i
  | x :: xs, 0, h => by
      rw [getConsZero] at h
      cases h
  | x :: xs, i + 1, h => by
      rw [getConsSucc] at h
      have hle := getElem?_none_ge h
      rw [List.length_cons, Nat.add_one, Nat.add_one]
      exact Nat.succ_le_succ hle

private theorem exists_index_of_mem {α : Type} : ∀ {l : List α} {x : α},
    x ∈ l → ∃ i, i < l.length ∧ Formal.Layout.listAt? l i = some x
  | [], x, h => absurd h (List.not_mem_nil)
  | y :: ys, x, h =>
    match List.mem_cons.mp h with
    | Or.inl hxy =>
        ⟨0, by rw [List.length_cons, Nat.add_one]; exact Nat.succ_pos ys.length,
          by rw [getConsZero]; exact congrArg some hxy.symm⟩
    | Or.inr hys =>
        let ⟨i, hi, hget⟩ := exists_index_of_mem hys
        ⟨i + 1, by rw [List.length_cons]; exact Nat.add_lt_add_right hi 1,
          by rw [getConsSucc]; exact hget⟩

private theorem getElem?_append_left {α : Type} : ∀ {l r : List α} {i : Nat},
    i < l.length → Formal.Layout.listAt? (l ++ r) i = Formal.Layout.listAt? l i
  | [], r, i, h => absurd h (Nat.not_lt_zero i)
  | x :: xs, r, 0, _ => rfl
  | x :: xs, r, i + 1, h => by
      have hlt : i < xs.length := by
        rw [List.length_cons, Nat.add_one] at h
        exact Nat.lt_of_succ_lt_succ h
      change Formal.Layout.listAt? (x :: (xs ++ r)) (i + 1) = Formal.Layout.listAt? (x :: xs) (i + 1)
      rw [getConsSucc, getConsSucc]
      exact getElem?_append_left (l := xs) (r := r) hlt

private theorem nodup_append_single {α : Type} {l : List α} {x : α}
    (hn : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨hn, ?_, ?_⟩
  · rw [List.nodup_cons]
    exact ⟨List.not_mem_nil, List.nodup_nil⟩
  · intro a ha b hb
    have hbx : b = x := List.mem_singleton.mp hb
    subst b
    intro hab
    apply hx
    rw [hab] at ha
    exact ha

private theorem nodup_append_of {α : Type} {a b : List α}
    (ha : a.Nodup) (hb : b.Nodup) (hdisj : ∀ x ∈ a, x ∉ b) : (a ++ b).Nodup := by
  rw [List.nodup_append]
  refine ⟨ha, hb, ?_⟩
  intro x hx y hy hxy
  apply hdisj x hx
  rw [hxy]
  exact hy

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {a b : List α}
    (hn : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction b generalizing a with
  | nil =>
    cases a with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      exact absurd (hsub x (List.mem_cons.mpr (Or.inl rfl))) (List.not_mem_nil)
  | cons y ys ih =>
    by_cases hy : y ∈ a
    · rcases mem_split hy with ⟨pre, post, rfl⟩
      have hparts := List.nodup_append.mp hn
      rcases hparts with ⟨hpreN, hrestN, hdisj⟩
      have hrestParts := List.nodup_cons.mp hrestN
      rcases hrestParts with ⟨hyPost, hpostN⟩
      have hyPre : y ∉ pre := by
        intro hmem
        exact hdisj y hmem y (List.mem_cons.mpr (Or.inl rfl)) rfl
      have hnodup' : (pre ++ post).Nodup := by
        rw [List.nodup_append]
        refine ⟨hpreN, hpostN, ?_⟩
        intro x hx z hz
        exact hdisj x hx z (List.mem_cons.mpr (Or.inr hz))
      have hsub' : ∀ x ∈ pre ++ post, x ∈ ys := by
        intro x hx
        have hxa : x ∈ pre ++ y :: post := by
          cases List.mem_append.mp hx with
          | inl hp => exact List.mem_append.mpr (Or.inl hp)
          | inr hs => exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hs)))
        have hxb := hsub x hxa
        cases List.mem_cons.mp hxb with
        | inl hxy =>
          rw [hxy] at hx
          cases List.mem_append.mp hx with
          | inl hp => exact absurd hp hyPre
          | inr hs => exact absurd hs hyPost
        | inr hyin => exact hyin
      have hlen := ih hnodup' hsub'
      rw [List.length_append] at hlen
      rw [List.length_append, List.length_cons, List.length_cons]
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right hlen 1
    · have hsub' : ∀ x ∈ a, x ∈ ys := by
        intro x hx
        have hxb := hsub x hx
        cases List.mem_cons.mp hxb with
        | inl hxy =>
          rw [hxy] at hx
          exact absurd hx hy
        | inr hyin => exact hyin
      have hlen := ih hn hsub'
      rw [List.length_cons]
      exact Nat.le_succ_of_le hlen

private theorem length_lt_of_nodup_subset_not_mem {α : Type} [DecidableEq α] {a b : List α} {y : α}
    (hn : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) (hy : y ∈ b) (hnot : y ∉ a) :
    a.length < b.length := by
  rcases mem_split hy with ⟨pre, post, rfl⟩
  have hsub' : ∀ x ∈ a, x ∈ pre ++ post := by
    intro x hx
    have hxb := hsub x hx
    cases List.mem_append.mp hxb with
    | inl hp => exact List.mem_append.mpr (Or.inl hp)
    | inr hrest =>
      cases List.mem_cons.mp hrest with
      | inl hxy =>
        rw [hxy] at hx
        exact absurd hx hnot
      | inr hp => exact List.mem_append.mpr (Or.inr hp)
  have hle := length_le_of_nodup_subset hn hsub'
  have hlen : (pre ++ y :: post).length = (pre ++ post).length + 1 := by
    rw [List.length_append, List.length_cons, List.length_append]
    rw [← Nat.add_assoc]
  rw [hlen]
  exact Nat.lt_succ_of_le hle

private theorem path_append {edges : List Edge} {a b : Nat} {p : List Edge}
    (h : Path edges a p b) :
    ∀ {c : Nat} {q : List Edge}, Path edges b q c → Path edges a (p ++ q) c := by
  induction h with
  | here a =>
    intro c q hq
    exact hq
  | step e rest b known hrest ih =>
    intro c q hq
    exact .step e (rest ++ q) c known (ih hq)

private theorem path_mem_edges {edges : List Edge} {a b : Nat} {path : List Edge}
    (h : Path edges a path b) : ∀ e, e ∈ path → e ∈ edges := by
  induction h with
  | here a =>
    intro e he
    exact absurd he (List.not_mem_nil)
  | step e0 rest b known hrest ih =>
    intro e he
    cases List.mem_cons.mp he with
    | inl h => rw [h]; exact known
    | inr h => exact ih e h

private theorem path_split {edges : List Edge} {a b : Nat} {path : List Edge}
    (h : Path edges a path b) :
    ∀ pre post : List Edge, path = pre ++ post →
      ∃ c, Path edges a pre c ∧ Path edges c post b := by
  induction h with
  | here a =>
    intro pre post heq
    cases pre with
    | nil =>
      cases post with
      | nil => exact ⟨a, .here a, .here a⟩
      | cons _ _ => cases heq
    | cons _ _ => cases heq
  | step e rest b known hrest ih =>
    intro pre post heq
    cases pre with
    | nil =>
      refine ⟨e.source, .here e.source, ?_⟩
      rw [List.nil_append] at heq
      rw [← heq]
      exact .step e rest b known hrest
    | cons p ps =>
      injection heq with hep hrestEq
      subst p
      rcases ih ps post hrestEq with ⟨c, h1, h2⟩
      exact ⟨c, .step e ps c known h1, h2⟩

private theorem contains_false_iff (l : List Nat) (a : Nat) :
    l.contains a = false ↔ a ∉ l := by
  constructor
  · intro hf hmem
    have ht : l.contains a = true := (contains_true_iff l a).mpr hmem
    rw [ht] at hf
    cases hf
  · intro hnot
    cases h : l.contains a with
    | false => rfl
    | true => exact absurd ((contains_true_iff l a).mp h) hnot

private def freshStep (known : List Nat) (now : Nat) (out : List Nat) (e : Edge) : List Nat :=
  if e.source = now ∧ (known ++ out).contains e.target = false then out ++ [e.target] else out

private theorem fresh_eq_foldl (edges : List Edge) (known : List Nat) (now : Nat) :
    fresh edges known now = edges.foldl (freshStep known now) [] := rfl

private theorem fresh_fold_sound (edges : List Edge) (known : List Nat) (now : Nat) :
    ∀ (acc : List Nat) (x : Nat),
      x ∈ edges.foldl (freshStep known now) acc →
        x ∈ acc ∨ (x ∉ known ∧ ∃ e ∈ edges, e.source = now ∧ e.target = x) := by
  induction edges with
  | nil =>
    intro acc x h
    exact Or.inl h
  | cons e es ih =>
    intro acc x h
    rw [List.foldl_cons] at h
    have hstep := ih (freshStep known now acc e) x h
    cases hstep with
    | inl hmem =>
      by_cases hc : e.source = now ∧ (known ++ acc).contains e.target = false
      · have hf : freshStep known now acc e = acc ++ [e.target] := by
          unfold freshStep; rw [ite_eq_left hc]
        rw [hf] at hmem
        cases List.mem_append.mp hmem with
        | inl ha => exact Or.inl ha
        | inr ht =>
          have htx : x = e.target := List.mem_singleton.mp ht
          have htargetNotKnown : e.target ∉ known := by
            intro hk
            have htrue : (known ++ acc).contains e.target = true :=
              (contains_true_iff _ _).mpr (List.mem_append.mpr (Or.inl hk))
            rw [htrue] at hc
            exact absurd hc.2 (by decide)
          refine Or.inr ⟨?_, e, List.mem_cons.mpr (Or.inl rfl), hc.1, ?_⟩
          · rw [htx]; exact htargetNotKnown
          · exact htx.symm
      · have hf : freshStep known now acc e = acc := by
          unfold freshStep; rw [ite_eq_right hc]
        rw [hf] at hmem
        exact Or.inl hmem
    | inr hrest =>
      rcases hrest with ⟨hxKnown, e0, he0, hsrc, htgt⟩
      exact Or.inr ⟨hxKnown, e0, List.mem_cons.mpr (Or.inr he0), hsrc, htgt⟩

private theorem fresh_fold_extensive (edges : List Edge) (known : List Nat) (now : Nat) :
    ∀ (acc : List Nat) (x : Nat), x ∈ acc →
      x ∈ edges.foldl (freshStep known now) acc := by
  induction edges with
  | nil => intro acc x h; exact h
  | cons e es ih =>
    intro acc x h
    apply ih
    by_cases hc : e.source = now ∧ (known ++ acc).contains e.target = false
    · have hf : freshStep known now acc e = acc ++ [e.target] := by
        unfold freshStep; rw [ite_eq_left hc]
      rw [hf]
      exact List.mem_append.mpr (Or.inl h)
    · have hf : freshStep known now acc e = acc := by
        unfold freshStep; rw [ite_eq_right hc]
      rw [hf]
      exact h

private theorem fresh_fold_contains (edges : List Edge) (known : List Nat) (now : Nat) :
    ∀ (acc : List Nat) (e : Edge),
      e ∈ edges → e.source = now → e.target ∉ known →
        e.target ∈ acc ∨ e.target ∈ edges.foldl (freshStep known now) acc := by
  induction edges with
  | nil => intro acc e he; exact absurd he (List.not_mem_nil)
  | cons e0 es ih =>
    intro acc e he hsrc hnot
    cases List.mem_cons.mp he with
    | inl hEq =>
      subst e
      by_cases hacc : acc.contains e0.target = true
      · exact Or.inl ((contains_true_iff acc e0.target).mp hacc)
      · have haccFalse : acc.contains e0.target = false := by
          cases h : acc.contains e0.target with
          | false => rfl
          | true => exact absurd h hacc
        by_cases hka : (known ++ acc).contains e0.target = true
        · have hmem : e0.target ∈ known ++ acc := (contains_true_iff _ _).mp hka
          cases List.mem_append.mp hmem with
          | inl hk => exact absurd hk hnot
          | inr ha =>
            have haTrue : acc.contains e0.target = true :=
              (contains_true_iff _ _).mpr ha
            rw [haTrue] at haccFalse
            cases haccFalse
        · have hfalse : (known ++ acc).contains e0.target = false := by
            cases h : (known ++ acc).contains e0.target with
            | false => rfl
            | true => exact absurd h hka
          have hc : e0.source = now ∧ (known ++ acc).contains e0.target = false :=
            ⟨hsrc, hfalse⟩
          have hstep : freshStep known now acc e0 = acc ++ [e0.target] := by
            unfold freshStep; rw [ite_eq_left hc]
          have hin : e0.target ∈ freshStep known now acc e0 := by
            rw [hstep]
            exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          exact Or.inr (fresh_fold_extensive es known now _ e0.target hin)
    | inr hes =>
      rcases ih (freshStep known now acc e0) e hes hsrc hnot with hnew | hfold
      · exact Or.inr (fresh_fold_extensive es known now _ e.target hnew)
      · exact Or.inr hfold

private theorem fresh_mem_not_known {edges : List Edge} {known : List Nat} {now x : Nat}
    (h : x ∈ fresh edges known now) : x ∉ known := by
  rw [fresh_eq_foldl] at h
  have hs := fresh_fold_sound edges known now [] x h
  cases hs with
  | inl hnil => cases hnil
  | inr hr => exact hr.1

private theorem fresh_mem_edge {edges : List Edge} {known : List Nat} {now x : Nat}
    (h : x ∈ fresh edges known now) :
    ∃ e ∈ edges, e.source = now ∧ e.target = x := by
  rw [fresh_eq_foldl] at h
  have hs := fresh_fold_sound edges known now [] x h
  cases hs with
  | inl hnil => cases hnil
  | inr hr => exact hr.2

private theorem fresh_contains {edges : List Edge} {known : List Nat} {now : Nat}
    {e : Edge} (he : e ∈ edges) (hsrc : e.source = now) (hnot : e.target ∉ known) :
    e.target ∈ fresh edges known now := by
  rw [fresh_eq_foldl]
  have h := fresh_fold_contains edges known now [] e he hsrc hnot
  cases h with
  | inl hnil => cases hnil
  | inr hres => exact hres

private theorem fresh_fold_nodup (edges : List Edge) (known : List Nat) (now : Nat) :
    ∀ (acc : List Nat), acc.Nodup →
      (edges.foldl (freshStep known now) acc).Nodup := by
  induction edges with
  | nil => intro acc h; exact h
  | cons e es ih =>
    intro acc hacc
    apply ih
    by_cases hc : e.source = now ∧ (known ++ acc).contains e.target = false
    · have hf : freshStep known now acc e = acc ++ [e.target] := by
        unfold freshStep; rw [ite_eq_left hc]
      rw [hf]
      apply nodup_append_single hacc
      intro hmem
      have htrue : (known ++ acc).contains e.target = true :=
        (contains_true_iff _ _).mpr (List.mem_append.mpr (Or.inr hmem))
      rw [htrue] at hc
      exact absurd hc.2 (by decide)
    · have hf : freshStep known now acc e = acc := by
        unfold freshStep; rw [ite_eq_right hc]
      rw [hf]
      exact hacc

private theorem fresh_nodup (edges : List Edge) (known : List Nat) (now : Nat) :
    (fresh edges known now).Nodup := by
  rw [fresh_eq_foldl]
  exact fresh_fold_nodup edges known now [] List.nodup_nil

private theorem reachFrom_extensive (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat) (x : Nat),
      x ∈ reached → x ∈ reachFrom edges fuel next reached := by
  intro fuel
  induction fuel with
  | zero => intro next reached x h; exact h
  | succ fuel ih =>
    intro next reached x h
    unfold reachFrom
    cases hlook : Formal.Layout.listAt? reached next with
    | none => exact h
    | some now =>
      apply ih
      exact List.mem_append.mpr (Or.inl h)

private theorem reachFrom_nodup (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat),
      reached.Nodup → (reachFrom edges fuel next reached).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro next reached h; exact h
  | succ fuel ih =>
    intro next reached h
    unfold reachFrom
    cases hlook : Formal.Layout.listAt? reached next with
    | none => exact h
    | some now =>
      apply ih
      apply nodup_append_of h (fresh_nodup edges reached now)
      intro x hx hfresh
      exact fresh_mem_not_known hfresh hx

private theorem reachFrom_sound (edges : List Edge) (start : Nat) :
    ∀ (fuel next : Nat) (reached : List Nat),
      (∀ x ∈ reached, ∃ p, Path edges start p x) →
      ∀ x ∈ reachFrom edges fuel next reached, ∃ p, Path edges start p x := by
  intro fuel
  induction fuel with
  | zero =>
    intro next reached hreach x hx
    exact hreach x hx
  | succ fuel ih =>
    intro next reached hreach x hx
    unfold reachFrom at hx
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      rw [hlook] at hx
      exact hreach x hx
    | some now =>
      rw [hlook] at hx
      apply ih (next + 1) (reached ++ fresh edges reached now)
      · intro y hy
        cases List.mem_append.mp hy with
        | inl h1 => exact hreach y h1
        | inr h2 =>
          rcases fresh_mem_edge h2 with ⟨e, he, hsrc, htgt⟩
          have hnow : now ∈ reached := mem_of_getElem? hlook
          rcases hreach now hnow with ⟨p, hp⟩
          have hedge : Path edges now [e] y := by
            rw [← htgt, ← hsrc]
            exact .step e [] e.target he (.here e.target)
          exact ⟨p ++ [e], path_append hp hedge⟩
      · exact hx

private def reachFromTrace (edges : List Edge) : Nat → Nat → List Nat → Nat × List Nat
  | 0, next, reached => (next, reached)
  | fuel + 1, next, reached =>
    match Formal.Layout.listAt? reached next with
    | none => (next, reached)
    | some now => reachFromTrace edges fuel (next + 1) (reached ++ fresh edges reached now)

private theorem reachFromTrace_snd (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat),
      (reachFromTrace edges fuel next reached).2 = reachFrom edges fuel next reached := by
  intro fuel
  induction fuel with
  | zero => intro next reached; rfl
  | succ fuel ih =>
    intro next reached
    unfold reachFromTrace
    unfold reachFrom
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      dsimp only
    | some now =>
      dsimp only
      exact ih (next + 1) (reached ++ fresh edges reached now)

private theorem reachFromTrace_next_le_len (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat),
      next ≤ reached.length →
      (reachFromTrace edges fuel next reached).1 ≤
        (reachFromTrace edges fuel next reached).2.length := by
  intro fuel
  induction fuel with
  | zero => intro next reached h; exact h
  | succ fuel ih =>
    intro next reached h
    unfold reachFromTrace
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      dsimp only
      exact h
    | some now =>
      dsimp only
      apply ih
      have hlt : next < reached.length := getElem?_some_lt hlook
      rw [List.length_append]
      exact Nat.le_trans (Nat.succ_le_of_lt hlt)
        (Nat.le_add_right reached.length (fresh edges reached now).length)

private theorem reachFromTrace_mem_prop (edges : List Edge) (start : Nat) :
    ∀ (fuel next : Nat) (reached : List Nat),
      (∀ x ∈ reached, x = start ∨ ∃ e ∈ edges, e.target = x) →
      ∀ x ∈ (reachFromTrace edges fuel next reached).2,
        x = start ∨ ∃ e ∈ edges, e.target = x := by
  intro fuel
  induction fuel with
  | zero => intro next reached h x hx; exact h x hx
  | succ fuel ih =>
    intro next reached h x hx
    unfold reachFromTrace at hx
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      rw [hlook] at hx
      exact h x hx
    | some now =>
      rw [hlook] at hx
      apply ih (next + 1) (reached ++ fresh edges reached now)
      · intro y hy
        cases List.mem_append.mp hy with
        | inl h1 => exact h y h1
        | inr h2 =>
          rcases fresh_mem_edge h2 with ⟨e, he, _, htgt⟩
          exact Or.inr ⟨e, he, htgt⟩
      · exact hx

private theorem reachFromTrace_outcome (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat),
      let p := reachFromTrace edges fuel next reached
      p.1 = next + fuel ∨ (p.1 < next + fuel ∧ Formal.Layout.listAt? p.2 p.1 = none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro next reached
    left
    exact (Nat.add_zero next).symm
  | succ fuel ih =>
    intro next reached
    unfold reachFromTrace
    have hsum : (next + 1) + fuel = next + (fuel + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 fuel]
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      dsimp only
      right
      constructor
      · exact Nat.lt_add_of_pos_right (k := fuel + 1) (n := next) (Nat.succ_pos fuel)
      · exact hlook
    | some now =>
      dsimp only
      have hrec := ih (next + 1) (reached ++ fresh edges reached now)
      dsimp only at hrec
      cases hrec with
      | inl heq =>
        left
        rw [heq, hsum]
      | inr hrest =>
        right
        rcases hrest with ⟨hlt, hnone⟩
        refine ⟨?_, hnone⟩
        rw [hsum] at hlt
        exact hlt

private def ClosedPrefix (edges : List Edge) (next : Nat) (reached : List Nat) : Prop :=
  ∀ i, i < next → ∀ e ∈ edges, Formal.Layout.listAt? reached i = some e.source → e.target ∈ reached

private theorem reachFromTrace_closed (edges : List Edge) :
    ∀ (fuel next : Nat) (reached : List Nat),
      next ≤ reached.length →
      ClosedPrefix edges next reached →
      ClosedPrefix edges (reachFromTrace edges fuel next reached).1
        (reachFromTrace edges fuel next reached).2 := by
  intro fuel
  induction fuel with
  | zero => intro next reached _ h; exact h
  | succ fuel ih =>
    intro next reached hnext hclosed
    unfold reachFromTrace
    cases hlook : Formal.Layout.listAt? reached next with
    | none =>
      dsimp only
      exact hclosed
    | some now =>
      dsimp only
      have hlt : next < reached.length := getElem?_some_lt hlook
      have hnewLen : next + 1 ≤ (reached ++ fresh edges reached now).length := by
        rw [List.length_append]
        exact Nat.le_trans (Nat.succ_le_of_lt hlt) (Nat.le_add_right _ _)
      have hclosedNew : ClosedPrefix edges (next + 1) (reached ++ fresh edges reached now) := by
        intro i hi e he hget
        have hile : i ≤ next := Nat.lt_succ_iff.mp hi
        by_cases hilt : i < next
        · have hgetL : Formal.Layout.listAt? reached i = some e.source := by
            have hlen : i < reached.length := Nat.lt_trans hilt hlt
            rw [getElem?_append_left (l := reached) (r := fresh edges reached now)
              (i := i) hlen] at hget
            exact hget
          exact List.mem_append.mpr (Or.inl (hclosed i hilt e he hgetL))
        · have hieq : i = next :=
            Nat.le_antisymm hile (Nat.le_of_not_lt hilt)
          subst i
          have hgetL : Formal.Layout.listAt? (reached ++ fresh edges reached now) next = Formal.Layout.listAt? reached next :=
            getElem?_append_left (l := reached) (r := fresh edges reached now)
              (i := next) hlt
          rw [hgetL, hlook] at hget
          injection hget with hEq
          have hsrc : e.source = now := hEq.symm
          by_cases hmem : reached.contains e.target = true
          · exact List.mem_append.mpr (Or.inl ((contains_true_iff _ _).mp hmem))
          · have hnot : e.target ∉ reached := by
              intro hin
              exact hmem ((contains_true_iff _ _).mpr hin)
            exact List.mem_append.mpr (Or.inr (fresh_contains he hsrc hnot))
      exact ih (next + 1) (reached ++ fresh edges reached now) hnewLen hclosedNew

private theorem reach_closed (edges : List Edge) (start : Nat) :
    ∀ e ∈ edges, e.source ∈ reach edges start → e.target ∈ reach edges start := by
  intro e he hsrc
  let fuel := edges.length + 2
  let p := reachFromTrace edges fuel 0 [start]
  have hsnd : p.2 = reach edges start := reachFromTrace_snd edges fuel 0 [start]
  have hstartProp : ∀ x ∈ ([start] : List Nat), x = start ∨ ∃ e ∈ edges, e.target = x := by
    intro x hx
    rw [List.mem_singleton] at hx
    left; exact hx
  have hprop := reachFromTrace_mem_prop edges start fuel 0 [start] hstartProp
  have hnextLe := reachFromTrace_next_le_len edges fuel 0 [start] (Nat.zero_le _)
  have hnodup : p.2.Nodup := by
    rw [hsnd]
    unfold reach
    exact reachFrom_nodup edges fuel 0 [start] (by
      rw [List.nodup_cons]
      exact ⟨List.not_mem_nil, List.nodup_nil⟩)
  have hclosed0 : ClosedPrefix edges 0 ([start] : List Nat) := by
    intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  have hclosed := reachFromTrace_closed edges fuel 0 [start] (Nat.zero_le _) hclosed0
  have hlenLe : p.2.length ≤ edges.length + 1 := by
    have hsub : ∀ x ∈ p.2, x ∈ start :: edges.map Edge.target := by
      intro x hx
      cases hprop x hx with
      | inl hxstart => rw [hxstart]; exact List.mem_cons.mpr (Or.inl rfl)
      | inr hxedge =>
        rcases hxedge with ⟨e0, he0, htgt0⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨e0, he0, htgt0⟩))
    have hraw := length_le_of_nodup_subset hnodup hsub
    have hconst : (start :: edges.map Edge.target).length = edges.length + 1 := by
      rw [List.length_cons, List.length_map]
    rw [hconst] at hraw
    exact hraw
  have hout := reachFromTrace_outcome edges fuel 0 [start]
  have hnextEqLen : p.1 = p.2.length := by
    cases hout with
    | inl heq =>
      have hsum : p.1 = edges.length + 2 := by
        rw [heq]
        dsimp [fuel]
        rw [Nat.zero_add]
      have hle : edges.length + 2 ≤ edges.length + 1 := by
        rw [← hsum]
        exact Nat.le_trans hnextLe hlenLe
      have hlt : edges.length + 1 < edges.length + 2 := Nat.lt_succ_self (edges.length + 1)
      exact absurd (Nat.lt_of_lt_of_le hlt hle) (Nat.lt_irrefl (edges.length + 1))
    | inr hr =>
      rcases hr with ⟨_, hnone⟩
      exact Nat.le_antisymm hnextLe (getElem?_none_ge hnone)
  have hsrc' : e.source ∈ p.2 := by
    rw [hsnd]
    exact hsrc
  have hidx := exists_index_of_mem hsrc'
  rcases hidx with ⟨i, hi, hget⟩
  have hiclosed : i < p.1 := by
    rw [hnextEqLen]
    exact hi
  have htargetMem : e.target ∈ p.2 := hclosed i hiclosed e he hget
  change e.target ∈ p.2 at htargetMem
  rw [hsnd] at htargetMem
  exact htargetMem

private theorem reach_path_closed (edges : List Edge) (start : Nat) :
    ∀ {x y : Nat} {path : List Edge}, Path edges x path y →
      x ∈ reach edges start → y ∈ reach edges start := by
  intro x y path h
  induction h with
  | here x => intro hx; exact hx
  | step e rest b known hrest ih =>
    intro hx
    exact ih (reach_closed edges start e known hx)

theorem reach_iff (edges : List Edge) (a b : Nat) :
    b ∈ reach edges a ↔ ∃ path, Path edges a path b := by
  constructor
  · intro h
    have init : ∀ x ∈ ([a] : List Nat), ∃ p, Path edges a p x := by
      intro x hx
      rw [List.mem_singleton] at hx
      subst x
      exact ⟨[], .here a⟩
    exact reachFrom_sound edges a (edges.length + 2) 0 [a] init b h
  · rintro ⟨path, hpath⟩
    have hstart : a ∈ reach edges a := by
      unfold reach
      exact reachFrom_extensive edges (edges.length + 2) 0 [a] a
        (List.mem_cons.mpr (Or.inl rfl))
    exact reach_path_closed edges a hpath hstart

theorem reach_nodup (edges : List Edge) (a : Nat) : (reach edges a).Nodup := by
  apply reachFrom_nodup
  rw [List.nodup_cons]
  exact ⟨List.not_mem_nil, List.nodup_nil⟩

private theorem path_cycle_reach {edges : List Edge} {a : Nat} {path : List Edge}
    (h : Path edges a path a) {e : Edge} (he : e ∈ path) :
    e.source ∈ reach edges e.target := by
  rcases mem_split he with ⟨pre, post, hpath⟩
  rw [hpath] at h
  rcases path_split h pre (e :: post) rfl with ⟨x, hpre, hpost⟩
  cases hpost
  rename_i hmem hrest
  have hcyc : Path edges e.target (post ++ pre) e.source :=
    path_append hrest hpre
  exact (reach_iff edges e.target e.source).mpr ⟨post ++ pre, hcyc⟩

theorem ring_iff (edges : List Edge) (type : Nat) :
    ring edges type = true ↔ ∃ path, path ≠ [] ∧ Path edges type path type := by
  constructor
  · intro h
    unfold ring at h
    rcases List.any_eq_true.mp h with ⟨e, he, hcond⟩
    rw [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hsrc, hcont⟩
    have hsrcEq : e.source = type := (nat_beq_true_iff e.source type).mp hsrc
    have htype : type ∈ reach edges e.target := (contains_true_iff _ _).mp hcont
    rcases (reach_iff edges e.target type).mp htype with ⟨rest, hrest⟩
    refine ⟨e :: rest, List.cons_ne_nil _ _, ?_⟩
    exact hsrcEq ▸ (.step e rest type he hrest)
  · rintro ⟨path, hne, hpath⟩
    cases path with
    | nil => exact absurd rfl hne
    | cons e rest =>
      cases hpath
      rename_i hmem hrest
      unfold ring
      apply List.any_eq_true.mpr
      refine ⟨e, hmem, ?_⟩
      rw [Bool.and_eq_true]
      constructor
      · exact (nat_beq_true_iff e.source e.source).mpr rfl
      · exact (contains_true_iff _ _).mpr
          ((reach_iff edges e.target e.source).mpr ⟨rest, hrest⟩)

/-- Accepted types have a size: every part is strictly smaller than its owner. -/
theorem accepted_has_size (edges : List Edge) (accepted : ∀ t, ring edges t = false) :
    ∃ size : Nat → Nat, ∀ e ∈ edges, size e.target < size e.source := by
  refine ⟨fun t => (reach edges t).length, ?_⟩
  intro e he
  have hsub : ∀ x ∈ reach edges e.target, x ∈ reach edges e.source := by
    intro x hx
    rcases (reach_iff edges e.target x).mp hx with ⟨p, hp⟩
    have hedge : Path edges e.source [e] e.target :=
      .step e [] e.target he (.here e.target)
    exact (reach_iff edges e.source x).mpr ⟨[e] ++ p, path_append hedge hp⟩
  have hsrcMem : e.source ∈ reach edges e.source :=
    (reach_iff edges e.source e.source).mpr ⟨[], .here e.source⟩
  have hnot : e.source ∉ reach edges e.target := by
    intro hmem
    rcases (reach_iff edges e.target e.source).mp hmem with ⟨p, hp⟩
    have hcyc : Path edges e.source (e :: p) e.source :=
      .step e p e.source he hp
    have hring : ring edges e.source = true :=
      (ring_iff edges e.source).mpr ⟨e :: p, List.cons_ne_nil _ _, hcyc⟩
    have hfalse := accepted e.source
    rw [hring] at hfalse
    cases hfalse
  exact length_lt_of_nodup_subset_not_mem (reach_nodup edges e.target) hsub hsrcMem hnot

private theorem path_nil_eq {edges : List Edge} {a b : Nat}
    (h : Path edges a [] b) : a = b := by
  cases h
  rfl

private theorem path_size_lt (edges : List Edge) (size : Nat → Nat)
    (hsz : ∀ e ∈ edges, size e.target < size e.source) :
    ∀ {a b path}, Path edges a path b → path ≠ [] → size b < size a := by
  intro a b path h
  induction h with
  | here a =>
    intro hne
    exact absurd rfl hne
  | step e rest b known hrest ih =>
    intro _
    cases rest with
    | nil =>
      have hb : e.target = b := path_nil_eq hrest
      rw [← hb]
      exact hsz e known
    | cons r rs =>
      have hlt := ih (List.cons_ne_nil r rs)
      exact Nat.lt_trans hlt (hsz e known)

/-- A type in a ring has no size, so nothing is refused in vain. -/
theorem ring_has_no_size (edges : List Edge) (type : Nat) (bad : ring edges type = true) :
    ¬ ∃ size : Nat → Nat, ∀ e ∈ edges, size e.target < size e.source := by
  rintro ⟨size, hsz⟩
  rcases (ring_iff edges type).mp bad with ⟨path, hne, hpath⟩
  exact Nat.lt_irrefl (size type) (path_size_lt edges size hsz hpath hne)

/-- `E4043` is reported exactly when a parameter returns to itself wrapped. -/
theorem endless_iff (edges : List Edge) :
    endless edges = true ↔
      ∃ a path, Path edges a path a ∧ ∃ e ∈ path, e.grows = true := by
  constructor
  · intro h
    unfold endless at h
    rcases List.any_eq_true.mp h with ⟨e, he, hcond⟩
    rw [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hgrows, hcont⟩
    have hmem : e.source ∈ reach edges e.target := (contains_true_iff _ _).mp hcont
    rcases (reach_iff edges e.target e.source).mp hmem with ⟨p, hp⟩
    refine ⟨e.source, e :: p, ?_, e, List.mem_cons.mpr (Or.inl rfl), hgrows⟩
    exact .step e p e.source he hp
  · rintro ⟨a, path, hpath, e, he, hgrows⟩
    have hmem : e.source ∈ reach edges e.target := path_cycle_reach hpath he
    unfold endless
    apply List.any_eq_true.mpr
    have heEdges : e ∈ edges := path_mem_edges hpath e he
    refine ⟨e, heEdges, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hgrows, (contains_true_iff _ _).mpr hmem⟩

private theorem path_prefix_to_source {edges : List Edge} {a b : Nat} {path : List Edge}
    (h : Path edges a path b) {e : Edge} (he : e ∈ path) :
    ∃ pre post, path = pre ++ e :: post ∧ Path edges a pre e.source := by
  rcases mem_split he with ⟨pre, post, hpath⟩
  rw [hpath] at h
  rcases path_split h pre (e :: post) rfl with ⟨x, hpre, hpost⟩
  cases hpost
  rename_i hmem hrest
  exact ⟨pre, post, hpath, hpre⟩

private theorem filter_grows_nodup (edges : List Edge) (accepted : endless edges = false) :
    ∀ {a b path}, Path edges a path b → (path.filter (·.grows)).Nodup := by
  intro a b path h
  induction h with
  | here a =>
    rw [List.filter_nil]
    exact List.nodup_nil
  | step e rest b known hrest ih =>
    rw [List.filter_cons]
    cases hgb : e.grows with
    | false =>
      have hcond : ¬ (false = true) := by decide
      rw [ite_eq_right hcond]
      exact ih
    | true =>
      have hcond : (true = true) := rfl
      rw [ite_eq_left hcond]
      rw [List.nodup_cons]
      constructor
      · intro hmem
        have heRest : e ∈ rest := (List.mem_filter.mp hmem).1
        rcases path_prefix_to_source hrest heRest with ⟨pre, post, _, hpre⟩
        have hcyc : Path edges e.source (e :: pre) e.source :=
          .step e pre e.source known hpre
        have hend : endless edges = true :=
          (endless_iff edges).mpr
            ⟨e.source, e :: pre, hcyc, e, List.mem_cons.mpr (Or.inl rfl), hgb⟩
        rw [accepted] at hend
        cases hend
      · exact ih

/-- In an accepted program a parameter is wrapped a bounded number of times. -/
theorem accepted_is_bounded (edges : List Edge) (accepted : endless edges = false)
    (a b : Nat) (path : List Edge) (walk : Path edges a path b) :
    (path.filter (·.grows)).length ≤ (edges.filter (·.grows)).length := by
  have hnodup : (path.filter (·.grows)).Nodup :=
    filter_grows_nodup edges accepted walk
  have hsub : ∀ x ∈ path.filter (·.grows), x ∈ edges.filter (·.grows) := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxpath, hxgrows⟩
    exact List.mem_filter.mpr ⟨path_mem_edges walk x hxpath, hxgrows⟩
  exact length_le_of_nodup_subset hnodup hsub

private theorem filter_append_length {α : Type} (p : α → Bool) (a b : List α) :
    ((a ++ b).filter p).length = (a.filter p).length + (b.filter p).length := by
  rw [List.filter_append, List.length_append]

private theorem length_pos_of_mem_filter {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hp : p x = true) : 1 ≤ (l.filter p).length := by
  have hmem : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, hp⟩
  have hne : l.filter p ≠ [] := List.ne_nil_of_mem hmem
  cases hfl : l.filter p with
  | nil => exact absurd hfl hne
  | cons y ys =>
    rw [List.length_cons, Nat.add_one]
    exact Nat.succ_le_succ (Nat.zero_le ys.length)

/-- In a refused program it is wrapped any number of times. -/
theorem refused_is_unbounded (edges : List Edge) (bad : endless edges = true) (n : Nat) :
    ∃ a path, Path edges a path a ∧ n ≤ (path.filter (·.grows)).length := by
  rcases (endless_iff edges).mp bad with ⟨a, cycle, hcycle, ec, hec, hgrows⟩
  have hcyclePos : 1 ≤ (cycle.filter (·.grows)).length :=
    length_pos_of_mem_filter hec hgrows
  have repeated : ∀ k : Nat,
      ∃ path, Path edges a path a ∧ k ≤ (path.filter (·.grows)).length := by
    intro k
    induction k with
    | zero => exact ⟨[], .here a, Nat.zero_le 0⟩
    | succ k ih =>
      rcases ih with ⟨path, hpath, hlen⟩
      refine ⟨path ++ cycle, path_append hpath hcycle, ?_⟩
      rw [filter_append_length]
      exact Nat.add_le_add hlen hcyclePos
  rcases repeated n with ⟨path, hpath, hlen⟩
  exact ⟨a, path, hpath, hlen⟩

end Formal.Proofs.TypeRings
