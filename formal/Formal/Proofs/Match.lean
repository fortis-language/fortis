import Formal.Spec.Match

/-!
Constructive proofs for the pattern-matching specification `Formal.Match`.
All proofs are total and constructive.
-/

set_option backward.match.sparseCases false

namespace Formal.Proofs.Match

open Formal.Match

/-! ## List and length helpers -/

private theorem nat_add_one_ne_zero (n : Nat) : n + 1 ≠ 0 := by
  intro h
  exact Nat.succ_ne_zero n (by simpa only [Nat.succ_eq_add_one] using h)

private theorem natStrongRec {motive : Nat → Prop}
    (step : ∀ n, (∀ m < n, motive m) → motive n) : ∀ n, motive n := by
  have aux : ∀ n, ∀ m < n, motive m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact ih m hlt
      · subst m
        exact step k ih
  intro n
  exact step n (aux n)

private theorem listAt?_lt_length {α : Type} : ∀ (xs : List α) (x : α) (i : Nat),
    listAt? xs i = some x → i < xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro x i h
    cases i <;> simp [listAt?] at h
  | cons y ys ih =>
    intro x i h
    cases i with
    | zero => simp
    | succ n =>
      simp [listAt?] at h
      exact Nat.succ_lt_succ (ih x n h)

private theorem listAt?_mem_withIndices_general {α : Type} :
    ∀ (xs : List α) (x : α) (i start : Nat),
      listAt? xs i = some x → (start + i, x) ∈ withIndices xs start := by
  intro xs
  induction xs with
  | nil =>
    intro x i start h
    cases i <;> simp [listAt?] at h
  | cons y ys ih =>
    intro x i start h
    cases i with
    | zero =>
      simp [listAt?] at h
      subst h
      simp [withIndices]
    | succ n =>
      simp [listAt?] at h
      have hmem := ih x n (start + 1) h
      simp only [withIndices, List.mem_cons]
      right
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem

private theorem listAt?_mem_withIndices_zero {α : Type} {xs : List α}
    {i : Nat} {x : α} (h : listAt? xs i = some x) :
    (i, x) ∈ withIndices xs 0 := by
  have h' := listAt?_mem_withIndices_general xs x i 0 h
  simpa using h'

private theorem mem_withIndices_tag_ge {α : Type} {xs : List α}
    {start tag : Nat} {x : α} (h : (tag, x) ∈ withIndices xs start) :
    start ≤ tag := by
  induction xs generalizing start tag with
  | nil => cases h
  | cons y ys ih =>
    simp [withIndices, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨h1, _⟩ | htail
    · subst h1
      exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ start) (ih htail)

private def tagsUnique (pairs : List (Nat × List MatchTy)) : Prop :=
  ∀ tag a b, (tag, a) ∈ pairs → (tag, b) ∈ pairs → a = b

private theorem tagsUnique_withIndices {α : Type} (xs : List α) (start : Nat) :
    ∀ tag (a b : α),
      (tag, a) ∈ withIndices xs start → (tag, b) ∈ withIndices xs start → a = b := by
  induction xs generalizing start with
  | nil =>
    intro tag a b ha
    cases ha
  | cons x xs ih =>
    intro tag a b ha hb
    simp only [withIndices] at ha hb
    simp only [List.mem_cons, Prod.mk.injEq] at ha hb
    rcases ha with ⟨hag, hax⟩ | hta
    · rcases hb with ⟨_, hbx⟩ | htb
      · rw [hax, hbx]
      · have hge := mem_withIndices_tag_ge htb
        rw [hag] at hge
        exact absurd hge (Nat.not_succ_le_self start)
    · rcases hb with ⟨hbg, hbx⟩ | htb
      · have hge := mem_withIndices_tag_ge hta
        rw [hbg] at hge
        exact absurd hge (Nat.not_succ_le_self start)
      · exact ih (start + 1) tag a b hta htb

private theorem allHasType_length {vs : List MatchVal} {tys : List MatchTy}
    (h : allHasType vs tys = true) : vs.length = tys.length := by
  induction vs generalizing tys with
  | nil =>
    cases tys with
    | nil => rfl
    | cons t ts => simp [allHasType] at h
  | cons v vs ih =>
    cases tys with
    | nil => simp [allHasType] at h
    | cons t ts =>
      simp [allHasType] at h
      have hrest := ih h.2
      simp [hrest]

private theorem allMatches_length {vs : List MatchVal} {ps : List Pat}
    (h : symbolicAllMatches vs ps = true) : vs.length = ps.length := by
  induction vs generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [symbolicAllMatches] at h
  | cons v vs ih =>
    cases ps with
    | nil => simp [symbolicAllMatches] at h
    | cons p ps =>
      simp [symbolicAllMatches] at h
      have hrest := ih h.2
      simp [hrest]

private theorem allPatFits_length {tys : List MatchTy} {ps : List Pat}
    (h : allPatFits tys ps = true) : ps.length = tys.length := by
  induction tys generalizing ps with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p ps => simp [allPatFits] at h
  | cons t ts ih =>
    cases ps with
    | nil => simp [allPatFits] at h
    | cons p ps =>
      simp [allPatFits] at h
      have hrest := ih h.2
      simp [hrest]

private theorem allIrrefutable_append (ps1 ps2 : List Pat) :
    allIrrefutable (ps1 ++ ps2) =
      (allIrrefutable ps1 && allIrrefutable ps2) := by
  induction ps1 with
  | nil => simp [allIrrefutable]
  | cons p ps ih =>
    simp [allIrrefutable, ih, Bool.and_assoc]

private theorem allHasType_append {vs1 vs2 : List MatchVal} {tys1 tys2 : List MatchTy}
    (hlen : vs1.length = tys1.length) :
    allHasType (vs1 ++ vs2) (tys1 ++ tys2) =
      (allHasType vs1 tys1 && allHasType vs2 tys2) := by
  induction vs1 generalizing tys1 with
  | nil =>
    cases tys1 with
    | nil => simp only [List.nil_append, allHasType, Bool.true_and]
    | cons t ts =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero ts.length hlen.symm)
  | cons v vs ih =>
    cases tys1 with
    | nil =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero vs.length hlen)
    | cons t ts =>
      have hlen' : vs.length = ts.length := Nat.succ.inj (by
        simpa only [List.length_cons] using hlen)
      simp only [List.cons_append, allHasType, ih hlen', Bool.and_assoc]

private theorem allMatches_append {vs1 vs2 : List MatchVal} {ps1 ps2 : List Pat}
    (hlen : vs1.length = ps1.length) :
    symbolicAllMatches (vs1 ++ vs2) (ps1 ++ ps2) =
      (symbolicAllMatches vs1 ps1 && symbolicAllMatches vs2 ps2) := by
  induction vs1 generalizing ps1 with
  | nil =>
    cases ps1 with
    | nil => simp only [List.nil_append, symbolicAllMatches, Bool.true_and]
    | cons p ps =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero ps.length hlen.symm)
  | cons v vs ih =>
    cases ps1 with
    | nil =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero vs.length hlen)
    | cons p ps =>
      have hlen' : vs.length = ps.length := Nat.succ.inj (by
        simpa only [List.length_cons] using hlen)
      simp only [List.cons_append, symbolicAllMatches, ih hlen', Bool.and_assoc]

private theorem allPatFits_cons {t : MatchTy} {ts : List MatchTy} {p : Pat}
    {ps : List Pat} :
    allPatFits (t :: ts) (p :: ps) = true ↔
      patFits t p = true ∧ allPatFits ts ps = true := by
  simp [allPatFits]

private theorem allIrrefutable_cons {p : Pat} {ps : List Pat} :
    allIrrefutable (p :: ps) = true ↔
      isIrrefutable p = true ∧ allIrrefutable ps = true := by
  simp [allIrrefutable]

private theorem allPatFits_append {tys1 tys2 : List MatchTy} {ps1 ps2 : List Pat}
    (hlen : ps1.length = tys1.length) :
    allPatFits (tys1 ++ tys2) (ps1 ++ ps2) =
      (allPatFits tys1 ps1 && allPatFits tys2 ps2) := by
  induction tys1 generalizing ps1 with
  | nil =>
    cases ps1 with
    | nil => simp only [List.nil_append, allPatFits, Bool.true_and]
    | cons p ps =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero ps.length hlen)
  | cons t ts ih =>
    cases ps1 with
    | nil =>
      simp only [List.length_nil, List.length_cons] at hlen
      exact False.elim (nat_add_one_ne_zero ts.length hlen.symm)
    | cons p ps =>
      have hlen' : ps.length = ts.length := Nat.succ.inj (by
        simpa only [List.length_cons] using hlen)
      simp only [List.cons_append, allPatFits, ih hlen', Bool.and_assoc]

private theorem wilds_length (tys : List MatchTy) : (wilds tys).length = tys.length := by
  simp [wilds]

private theorem allMatches_wilds {vs : List MatchVal} {tys : List MatchTy} :
    symbolicAllMatches vs (wilds tys) = true ↔ vs.length = tys.length := by
  induction vs generalizing tys with
  | nil =>
    cases tys with
    | nil =>
      simp only [symbolicAllMatches, wilds, List.map_nil, List.length_nil]
    | cons t ts =>
      simp only [symbolicAllMatches, wilds, List.map_cons, List.length_nil, List.length_cons,
        Bool.false_eq_true]
      constructor
      · intro h; cases h
      · intro h; exact nat_add_one_ne_zero ts.length h.symm
  | cons v vs ih =>
    cases tys with
    | nil =>
      simp only [symbolicAllMatches, wilds, List.map_nil, List.length_cons, List.length_nil,
        Bool.false_eq_true]
      constructor
      · intro h; cases h
      · intro h; exact nat_add_one_ne_zero vs.length h
    | cons t ts =>
      change symbolicAllMatches (v :: vs) (Pat.wild :: wilds ts) = true ↔
        (v :: vs).length = (t :: ts).length
      simp only [symbolicAllMatches, symbolicMatchesPat, ih, Bool.true_and, List.length_cons]
      constructor
      · intro h; exact congrArg Nat.succ h
      · intro h; exact Nat.succ.inj h

/-! ## Specialization membership lemmas -/

private theorem mem_specConcrete {v : MatchVal} {rows : List (List Pat)} {ps : List Pat}
    (h : ps ∈ specConcrete v rows) :
    ∃ p, (p :: ps) ∈ rows ∧ symbolicMatchesPat v p = true := by
  unfold specConcrete at h
  obtain ⟨row, hrow, hsome⟩ := List.mem_filterMap.mp h
  cases row with
  | nil => simp at hsome
  | cons p ps0 =>
    simp only at hsome
    by_cases hm : symbolicMatchesPat v p = true
    · simp only [hm, ite_true] at hsome
      have hps : ps0 = ps := Option.some.inj hsome
      subst ps0
      exact ⟨p, hrow, hm⟩
    · have hmfalse : symbolicMatchesPat v p = false := by
        cases hval : symbolicMatchesPat v p <;> simp_all
      simp [hmfalse] at hsome

private theorem mem_specWild {rows : List (List Pat)} {ps : List Pat}
    (h : ps ∈ specWild rows) :
    (Pat.wild :: ps) ∈ rows := by
  unfold specWild at h
  obtain ⟨row, hrow, hsome⟩ := List.mem_filterMap.mp h
  cases row with
  | nil => simp at hsome
  | cons p ps0 =>
    cases p with
    | wild =>
      simp at hsome
      subst hsome
      exact hrow
    | boolLit _ | intLit _ | constRef _ | range _ _ | variant _ _ | record _ =>
      simp at hsome

private theorem mem_specRecord {rows : List (List Pat)} {fields : List MatchTy} {ps : List Pat}
    (h : ps ∈ specRecord rows fields) :
    ∃ p ps0, (p :: ps0) ∈ rows ∧
      ((p = Pat.wild ∧ ps = wilds fields ++ ps0) ∨
       (∃ pats, p = Pat.record pats ∧ pats.length = fields.length ∧ ps = pats ++ ps0)) := by
  unfold specRecord at h
  obtain ⟨row, hrow, hsome⟩ := List.mem_filterMap.mp h
  cases row with
  | nil => simp at hsome
  | cons p ps0 =>
    cases p with
    | wild =>
      simp at hsome
      subst hsome
      exact ⟨Pat.wild, ps0, hrow, Or.inl ⟨rfl, rfl⟩⟩
    | record pats =>
      simp only at hsome
      by_cases hlen : pats.length = fields.length
      · simp only [hlen, ite_true] at hsome
        have hps : pats ++ ps0 = ps := Option.some.inj hsome
        subst ps
        exact ⟨Pat.record pats, ps0, hrow, Or.inr ⟨pats, rfl, hlen, rfl⟩⟩
      · simp [hlen] at hsome
    | boolLit _ | intLit _ | constRef _ | range _ _ | variant _ _ =>
      simp at hsome

private theorem mem_specVariant {rows : List (List Pat)} {tag : Nat} {tys : List MatchTy}
    {ps : List Pat} (h : ps ∈ specVariant rows tag tys) :
    ∃ p ps0, (p :: ps0) ∈ rows ∧
      ((p = Pat.wild ∧ ps = wilds tys ++ ps0) ∨
       (∃ tag' args, p = Pat.variant tag' args ∧ tag' = tag ∧
          args.length = tys.length ∧ ps = args ++ ps0)) := by
  unfold specVariant at h
  obtain ⟨row, hrow, hsome⟩ := List.mem_filterMap.mp h
  cases row with
  | nil => simp at hsome
  | cons p ps0 =>
    cases p with
    | wild =>
      simp at hsome
      subst hsome
      exact ⟨Pat.wild, ps0, hrow, Or.inl ⟨rfl, rfl⟩⟩
    | variant tag' args =>
      simp only at hsome
      by_cases hcond : (decide (tag' = tag) && decide (args.length = tys.length)) = true
      · simp only [hcond, ite_true] at hsome
        have hboth := Bool.and_eq_true_iff.mp hcond
        have htag : tag' = tag := of_decide_eq_true hboth.1
        have hlen : args.length = tys.length := of_decide_eq_true hboth.2
        have hps : args ++ ps0 = ps := Option.some.inj hsome
        subst ps
        exact ⟨Pat.variant tag' args, ps0, hrow,
          Or.inr ⟨tag', args, rfl, htag, hlen, rfl⟩⟩
      · simp [hcond] at hsome
    | boolLit _ | intLit _ | constRef _ | range _ _ | record _ =>
      simp at hsome

private theorem mem_rangeCoverRows {lo : Int} {hi : Option Int}
    {rows : List (List Pat)} {ps : List Pat} (h : ps ∈ rangeCoverRows lo hi rows) :
    ∃ p ps0, (p :: ps0) ∈ rows ∧
      ((p = Pat.wild ∧ ps = ps0) ∨
       (∃ lo' hi', p = Pat.range lo' hi' ∧
          rangeContains lo' hi' lo hi = true ∧ ps = ps0)) := by
  unfold rangeCoverRows at h
  obtain ⟨row, hrow, hsome⟩ := List.mem_filterMap.mp h
  cases row with
  | nil => simp at hsome
  | cons p ps0 =>
    cases p with
    | wild =>
      simp at hsome
      subst hsome
      exact ⟨Pat.wild, ps0, hrow, Or.inl ⟨rfl, rfl⟩⟩
    | range lo' hi' =>
      simp only at hsome
      by_cases hcond : rangeContains lo' hi' lo hi = true
      · simp only [hcond, ite_true] at hsome
        have hps : ps0 = ps := Option.some.inj hsome
        subst ps
        exact ⟨Pat.range lo' hi', ps0, hrow, Or.inr ⟨lo', hi', rfl, hcond, rfl⟩⟩
      · simp [hcond] at hsome
    | boolLit _ | intLit _ | constRef _ | variant _ _ | record _ =>
      simp at hsome

/-! ## Value and pattern shape lemmas -/

private theorem hasType_bool_cases {v : MatchVal} (h : hasType v .bool = true) :
    ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | _ => simp [hasType] at h

private theorem hasType_record_cases {v : MatchVal} {tys : List MatchTy}
    (h : hasType v (.record tys) = true) :
    ∃ vals, v = .record vals ∧ allHasType vals tys = true := by
  cases v with
  | record vals => exact ⟨vals, rfl, by simpa [hasType] using h⟩
  | _ => simp [hasType] at h

private theorem hasType_enum_cases {v : MatchVal} {variants : List (List MatchTy)}
    (h : hasType v (.enumTy variants) = true) :
    ∃ tag args tys, v = .variant tag args ∧
      listAt? variants tag = some tys ∧ allHasType args tys = true := by
  cases v with
  | variant tag args =>
    simp only [hasType] at h
    cases hlook : listAt? variants tag with
    | none => simp [hlook] at h
    | some tys =>
      simp [hlook] at h
      exact ⟨tag, args, tys, rfl, hlook, h⟩
  | _ => simp [hasType] at h

private theorem hasType_infinite_cases {v : MatchVal} (h : hasType v .infinite = true) :
    (∃ n, v = .int n) ∨ (∃ k, v = .constRef k) := by
  cases v with
  | int n => exact Or.inl ⟨n, rfl⟩
  | constRef k => exact Or.inr ⟨k, rfl⟩
  | _ => simp [hasType] at h

private theorem matches_bool_cases {v : MatchVal} {q : Pat}
    (hv : hasType v .bool = true) (hq : symbolicMatchesPat v q = true) :
    q = Pat.wild ∨ ∃ b, q = Pat.boolLit b := by
  obtain ⟨b, rfl⟩ := hasType_bool_cases hv
  cases q with
  | wild => exact Or.inl rfl
  | boolLit b' => exact Or.inr ⟨b', rfl⟩
  | intLit _ | constRef _ | range _ _ | variant _ _ | record _ =>
    simp [symbolicMatchesPat] at hq

private theorem matches_record_cases {v : MatchVal} {q : Pat}
    (hv : ∃ tys vals, v = .record vals ∧ allHasType vals tys = true)
    (hq : symbolicMatchesPat v q = true) :
    q = Pat.wild ∨ ∃ pats, q = Pat.record pats := by
  obtain ⟨tys, vals, rfl, _⟩ := hv
  cases q with
  | wild => exact Or.inl rfl
  | record pats => exact Or.inr ⟨pats, rfl⟩
  | boolLit _ | intLit _ | constRef _ | range _ _ | variant _ _ =>
    simp [symbolicMatchesPat] at hq

private theorem matches_enum_cases {v : MatchVal} {q : Pat}
    (hv : ∃ (_variants : List (List MatchTy)) (tag : Nat) (args : List MatchVal)
      (tys : List MatchTy), v = .variant tag args ∧ allHasType args tys = true)
    (hq : symbolicMatchesPat v q = true) :
    q = Pat.wild ∨ ∃ tag args, q = Pat.variant tag args := by
  obtain ⟨_, tag, args, tys, rfl, _⟩ := hv
  cases q with
  | wild => exact Or.inl rfl
  | variant tag' args' => exact Or.inr ⟨tag', args', rfl⟩
  | boolLit _ | intLit _ | constRef _ | range _ _ | record _ =>
    simp [symbolicMatchesPat] at hq

private theorem matches_infinite_cases {v : MatchVal} {q : Pat}
    (hv : hasType v .infinite = true) (hq : symbolicMatchesPat v q = true) :
    q = Pat.wild ∨ (∃ n, q = Pat.intLit n) ∨ (∃ k, q = Pat.constRef k) ∨
      ∃ lo hi, q = Pat.range lo hi := by
  rcases hasType_infinite_cases hv with ⟨n, rfl⟩ | ⟨k, rfl⟩
  · cases q with
    | wild => exact Or.inl rfl
    | intLit n' => exact Or.inr (Or.inl ⟨n', rfl⟩)
    | range lo hi => exact Or.inr (Or.inr (Or.inr ⟨lo, hi, rfl⟩))
    | boolLit _ | constRef _ | variant _ _ | record _ =>
      simp [symbolicMatchesPat] at hq
  · cases q with
    | wild => exact Or.inl rfl
    | constRef k' => exact Or.inr (Or.inr (Or.inl ⟨k', rfl⟩))
    | boolLit _ | intLit _ | range _ _ | variant _ _ | record _ =>
      simp [symbolicMatchesPat] at hq

private theorem allHasType_cons {v : MatchVal} {vs : List MatchVal} {t : MatchTy}
    {ts : List MatchTy} :
    allHasType (v :: vs) (t :: ts) = true ↔
      hasType v t = true ∧ allHasType vs ts = true := by
  simp [allHasType]

private theorem allMatches_cons {v : MatchVal} {vs : List MatchVal} {p : Pat}
    {ps : List Pat} :
    symbolicAllMatches (v :: vs) (p :: ps) = true ↔
      symbolicMatchesPat v p = true ∧ symbolicAllMatches vs ps = true := by
  simp [symbolicAllMatches]

private theorem matches_boolLit_eq {b b' : Bool}
    (h : symbolicMatchesPat (.bool b') (.boolLit b) = true) : b' = b := by
  simp only [symbolicMatchesPat, decide_eq_true_eq] at h
  exact h.symm

private theorem matches_intLit_eq {v : MatchVal} {n : Int}
    (h : symbolicMatchesPat v (.intLit n) = true) : v = .int n := by
  cases v with
  | int m =>
    simp only [symbolicMatchesPat, decide_eq_true_eq] at h
    exact congrArg MatchVal.int h.symm
  | bool _ | constRef _ | variant _ _ | record _ =>
    simp [symbolicMatchesPat] at h

private theorem matches_constRef_eq {v : MatchVal} {k : Nat}
    (h : symbolicMatchesPat v (.constRef k) = true) : v = .constRef k := by
  cases v with
  | constRef j =>
    simp only [symbolicMatchesPat, decide_eq_true_eq] at h
    exact congrArg MatchVal.constRef h.symm
  | bool _ | int _ | variant _ _ | record _ =>
    simp [symbolicMatchesPat] at h

private theorem matches_variant_components {tag tag' : Nat}
    {args : List MatchVal} (pargs : List Pat)
    (h : symbolicMatchesPat (.variant tag' args) (.variant tag pargs) = true) :
    tag' = tag ∧ symbolicAllMatches args pargs = true := by
  simp only [symbolicMatchesPat, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.symm, h.2⟩

private theorem nat_eq_of_decide {a b : Nat} (h : decide (a = b) = true) : a = b :=
  of_decide_eq_true h

/-! ## Specialization soundness -/

private theorem specConcrete_sound {v : MatchVal} {rows : List (List Pat)}
    {ps : List Pat} {vs : List MatchVal}
    (hps : ps ∈ specConcrete v rows) (hm : symbolicAllMatches vs ps = true) :
    ∃ row ∈ rows, symbolicAllMatches (v :: vs) row = true := by
  obtain ⟨p, hprow, hmp⟩ := mem_specConcrete hps
  exact ⟨p :: ps, hprow, by simp [symbolicAllMatches, hmp, hm]⟩

private theorem specWild_sound {v : MatchVal} {rows : List (List Pat)}
    {ps : List Pat} {vs : List MatchVal}
    (hps : ps ∈ specWild rows) (hm : symbolicAllMatches vs ps = true) :
    ∃ row ∈ rows, symbolicAllMatches (v :: vs) row = true := by
  have hprow := mem_specWild hps
  refine ⟨Pat.wild :: ps, hprow, ?_⟩
  simp [symbolicAllMatches, symbolicMatchesPat, hm]

private theorem specRecord_sound {rows : List (List Pat)} {fields : List MatchTy}
    {ps : List Pat} {vals vs : List MatchVal}
    (hps : ps ∈ specRecord rows fields)
    (hm : symbolicAllMatches (vals ++ vs) ps = true)
    (htypes : allHasType vals fields = true) :
    ∃ row ∈ rows, symbolicAllMatches (.record vals :: vs) row = true := by
  obtain ⟨p, ps0, hprow, hcases⟩ := mem_specRecord hps
  have hlen : vals.length = fields.length := allHasType_length htypes
  rcases hcases with ⟨rfl, hpsEq⟩ | ⟨pats, rfl, hlenPats, hpsEq⟩
  · subst hpsEq
    have hlenW : vals.length = (wilds fields).length := by
      rw [wilds_length]
      exact hlen
    rw [allMatches_append hlenW] at hm
    have hmTail : symbolicAllMatches vs ps0 = true := (Bool.and_eq_true_iff.mp hm).2
    refine ⟨Pat.wild :: ps0, hprow, ?_⟩
    simp [symbolicAllMatches, symbolicMatchesPat, hmTail]
  · subst hpsEq
    have hlenP : vals.length = pats.length := by
      rw [hlen, hlenPats]
    rw [allMatches_append hlenP] at hm
    have h1 : symbolicAllMatches vals pats = true := (Bool.and_eq_true_iff.mp hm).1
    have h2 : symbolicAllMatches vs ps0 = true := (Bool.and_eq_true_iff.mp hm).2
    refine ⟨Pat.record pats :: ps0, hprow, ?_⟩
    simp [symbolicAllMatches, symbolicMatchesPat, h1, h2]

private theorem specVariant_sound {rows : List (List Pat)} {tag : Nat}
    {vfields : List MatchTy} {ps : List Pat} {args vs : List MatchVal}
    (hps : ps ∈ specVariant rows tag vfields)
    (hm : symbolicAllMatches (args ++ vs) ps = true)
    (htypes : allHasType args vfields = true) :
    ∃ row ∈ rows, symbolicAllMatches (.variant tag args :: vs) row = true := by
  obtain ⟨p, ps0, hprow, hcases⟩ := mem_specVariant hps
  have hlen : args.length = vfields.length := allHasType_length htypes
  rcases hcases with ⟨rfl, hpsEq⟩ | ⟨tag', pargs, rfl, htag, hlenPats, hpsEq⟩
  · subst hpsEq
    have hmTail : symbolicAllMatches vs ps0 = true := by
      have hlenW : args.length = (wilds vfields).length := by
        rw [wilds_length]
        exact hlen
      rw [allMatches_append hlenW] at hm
      exact (Bool.and_eq_true_iff.mp hm).2
    refine ⟨Pat.wild :: ps0, hprow, ?_⟩
    simp [symbolicAllMatches, symbolicMatchesPat, hmTail]
  · subst hpsEq
    have hlenP : args.length = pargs.length := by
      rw [hlen, hlenPats]
    rw [allMatches_append hlenP] at hm
    have h1 : symbolicAllMatches args pargs = true := (Bool.and_eq_true_iff.mp hm).1
    have h2 : symbolicAllMatches vs ps0 = true := (Bool.and_eq_true_iff.mp hm).2
    refine ⟨Pat.variant tag' pargs :: ps0, hprow, ?_⟩
    subst htag
    simp [symbolicAllMatches, symbolicMatchesPat, h1, h2]

private theorem rangeEmpty_no_match {lo : Int} {hi : Option Int}
    (hempty : rangeEmpty lo hi = true) (n : Int) :
    symbolicMatchesPat (.int n) (.range lo hi) = false := by
  cases hi with
  | none => simp [rangeEmpty] at hempty
  | some h =>
    have hle : h ≤ lo := by simpa [rangeEmpty] using hempty
    have hnot : ¬ (decide (lo ≤ n) && decide (n < h)) = true := by
      intro hb
      have h1 : lo ≤ n := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1
      have h2 : n < h := of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2
      exact (Int.not_lt.mpr (Int.le_trans hle h1)) h2
    by_cases hcond : (decide (lo ≤ n) && decide (n < h)) = true
    · exact False.elim (hnot hcond)
    · have hfalse : (decide (lo ≤ n) && decide (n < h)) = false := by
        cases hval : (decide (lo ≤ n) && decide (n < h)) <;> simp_all
      simp [symbolicMatchesPat, hfalse]

private theorem matches_range_int_iff (n : Int) (lo : Int) (hi : Option Int) :
    symbolicMatchesPat (.int n) (.range lo hi) = true ↔
      lo ≤ n ∧ (match hi with | none => True | some h => n < h) := by
  cases hi with
  | none => simp [symbolicMatchesPat]
  | some h => simp [symbolicMatchesPat, Bool.and_eq_true, decide_eq_true_eq]

private theorem rangeContains_sound {outerLo innerLo : Int}
    {outerHi innerHi : Option Int} {n : Int}
    (hcontain : rangeContains outerLo outerHi innerLo innerHi = true)
    (hm : symbolicMatchesPat (.int n) (.range innerLo innerHi) = true) :
    symbolicMatchesPat (.int n) (.range outerLo outerHi) = true := by
  rw [matches_range_int_iff] at hm ⊢
  obtain ⟨hloN, hhi⟩ := hm
  unfold rangeContains at hcontain
  have hboth := Bool.and_eq_true_iff.mp hcontain
  have hlo : outerLo ≤ innerLo := of_decide_eq_true hboth.1
  refine ⟨Int.le_trans hlo hloN, ?_⟩
  cases outerHi with
  | none => trivial
  | some ho =>
    cases innerHi with
    | none => simp at hboth
    | some hiVal =>
      simp only [decide_eq_true_eq] at hboth
      have hle : hiVal ≤ ho := hboth.2
      have hlt : n < hiVal := hhi
      exact Int.lt_of_lt_of_le hlt hle

private theorem rangeCoverRows_sound {lo : Int} {hi : Option Int}
    {rows : List (List Pat)} {ps : List Pat} {vs : List MatchVal}
    (hps : ps ∈ rangeCoverRows lo hi rows)
    (hm : symbolicAllMatches vs ps = true) :
    ∃ row ∈ rows, ∀ n : Int,
      symbolicMatchesPat (.int n) (.range lo hi) = true →
      symbolicAllMatches (.int n :: vs) row = true := by
  obtain ⟨p, ps0, hprow, hcases⟩ := mem_rangeCoverRows hps
  rcases hcases with ⟨rfl, hpsEq⟩ | ⟨lo', hi', rfl, hcont, hpsEq⟩
  · have hm0 : symbolicAllMatches vs ps0 = true := by simpa [hpsEq] using hm
    refine ⟨Pat.wild :: ps0, hprow, ?_⟩
    intro n _
    simp [symbolicAllMatches, symbolicMatchesPat, hm0]
  · have hm0 : symbolicAllMatches vs ps0 = true := by simpa [hpsEq] using hm
    refine ⟨Pat.range lo' hi' :: ps0, hprow, ?_⟩
    intro n hn
    have hmatchOuter := rangeContains_sound hcont hn
    simp [symbolicAllMatches, hm0, hmatchOuter]

/-! ## Coverage matrix soundness -/

private def SoundPat (tys : List MatchTy) (qs : List Pat) (rows : List (List Pat)) : Prop :=
  coversPatList tys qs rows = true →
    ∀ vs : List MatchVal,
      allHasType vs tys = true →
      symbolicAllMatches vs qs = true →
      ∃ row ∈ rows, symbolicAllMatches vs row = true

private def SoundOne (rest : List MatchTy) (qs : List Pat) (rows : List (List Pat))
    (tag : Nat) (qargs : List Pat) (pairs : List (Nat × List MatchTy)) : Prop :=
  coversOneVariant rest qs rows tag qargs pairs = true →
    tagsUnique pairs →
    ∀ (vfields : List MatchTy) (args vs : List MatchVal),
      (tag, vfields) ∈ pairs →
      allHasType args vfields = true →
      allHasType vs rest = true →
      symbolicAllMatches args qargs = true →
      symbolicAllMatches vs qs = true →
      ∃ row ∈ rows, symbolicAllMatches (.variant tag args :: vs) row = true

private def SoundVariants (rest : List MatchTy) (qs : List Pat) (rows : List (List Pat))
    (pairs : List (Nat × List MatchTy)) : Prop :=
  coversVariantList rest qs rows pairs = true →
    ∀ (tag : Nat) (vfields : List MatchTy) (args vs : List MatchVal),
      (tag, vfields) ∈ pairs →
      allHasType args vfields = true →
      allHasType vs rest = true →
      symbolicAllMatches vs qs = true →
      ∃ row ∈ rows, symbolicAllMatches (.variant tag args :: vs) row = true

private theorem coversPatList_sound_core :
    ∀ tys qs rows, SoundPat tys qs rows := by
  refine coversPatList.induct
    (motive1 := SoundPat) (motive2 := SoundOne) (motive3 := SoundVariants)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- case1: [], []
    intro rows hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    obtain ⟨row, hrow, hempty⟩ := List.any_eq_true.mp hcov
    cases vs with
    | nil =>
      cases row with
      | nil => exact ⟨[], hrow, by simp [symbolicAllMatches]⟩
      | cons p ps => simp at hempty
    | cons v vs' => simp [allHasType] at hty
  · -- case2: [], q :: qs
    intro rows head tail hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    simp at hcov
  · -- case3: ty :: rest, []
    intro rows head tail hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    simp at hcov
  · -- case4: bool, wild
    intro rows rest qs ihFalse ihTrue hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    have hboth := Bool.and_eq_true_iff.mp hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨_, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      cases b with
      | false =>
        obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ihFalse hboth.1 vs' hrest hqrest
        exact specConcrete_sound hrowSpec hmSpec
      | true =>
        obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ihTrue hboth.2 vs' hrest hqrest
        exact specConcrete_sound hrowSpec hmSpec
  · -- case5: bool, boolLit b
    intro rows rest qs b ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨b', rfl⟩ := hasType_bool_cases hvb
      have hb : b' = b := matches_boolLit_eq hvq
      subst b'
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov vs' hrest hqrest
      exact specConcrete_sound hrowSpec hmSpec
  · -- case6: bool, intLit
    intro rows rest qs a hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      simp [symbolicMatchesPat] at hvq
  · -- case7: bool, constRef
    intro rows rest qs a hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      simp [symbolicMatchesPat] at hvq
  · -- case8: bool, range
    intro rows rest qs lo hi hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      simp [symbolicMatchesPat] at hvq
  · -- case9: bool, variant
    intro rows rest qs tag args hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      simp [symbolicMatchesPat] at hvq
  · -- case10: bool, record
    intro rows rest qs fields hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨hvb, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨b, rfl⟩ := hasType_bool_cases hvb
      simp [symbolicMatchesPat] at hvq
  · -- case7: record fields, wild
    intro rows rest qs fields ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨_, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, htypes⟩ := hasType_record_cases htv
      have hlen := allHasType_length htypes
      have htyApp : allHasType (vals ++ vs') (fields ++ rest) = true := by
        rw [allHasType_append hlen, htypes, hrest]
        rfl
      have hlenW : vals.length = (wilds fields).length := by
        simpa [wilds] using hlen
      have hmWild : symbolicAllMatches vals (wilds fields) = true :=
        allMatches_wilds.mpr (by simpa [wilds] using hlen)
      have hmApp : symbolicAllMatches (vals ++ vs') (wilds fields ++ qs) = true := by
        rw [allMatches_append hlenW, hmWild, hqrest]
        rfl
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov (vals ++ vs') htyApp hmApp
      exact specRecord_sound hrowSpec hmSpec htypes
  · -- case8: record fields, record pats with matching length
    intro rows rest qs fields pats hlen ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    simp only [hlen, ite_true] at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, htypes⟩ := hasType_record_cases htv
      have hmPats : symbolicAllMatches vals pats = true := by
        simpa [symbolicMatchesPat] using hvq
      have hlenV := allHasType_length htypes
      have hlenP : vals.length = pats.length := by
        rw [hlenV, hlen]
      have htyApp : allHasType (vals ++ vs') (fields ++ rest) = true := by
        rw [allHasType_append hlenV, htypes, hrest]
        rfl
      have hmApp : symbolicAllMatches (vals ++ vs') (pats ++ qs) = true := by
        rw [allMatches_append hlenP, hmPats, hqrest]
        rfl
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov (vals ++ vs') htyApp hmApp
      exact specRecord_sound hrowSpec hmSpec htypes
  · -- case9: record fields, record pats with mismatched length
    intro rows rest qs fields pats hne hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, htypes⟩ := hasType_record_cases htv
      have hmPats : symbolicAllMatches vals pats = true := by
        simpa [symbolicMatchesPat] using hvq
      have hlenV := allHasType_length htypes
      have hlenP := allMatches_length hmPats
      exact False.elim (hne (by rw [← hlenP, hlenV]))
  · -- case14: record, boolLit
    intro rows rest qs fields b hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, _⟩ := hasType_record_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case15: record, intLit
    intro rows rest qs fields n hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, _⟩ := hasType_record_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case16: record, constRef
    intro rows rest qs fields k hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, _⟩ := hasType_record_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case17: record, range
    intro rows rest qs fields lo hi hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, _⟩ := hasType_record_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case18: record, variant
    intro rows rest qs fields tag args hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨vals, rfl, _⟩ := hasType_record_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case11: enum variants, wild
    intro rows rest qs variants ih3 hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨_, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, hlook, htypes⟩ := hasType_enum_cases htv
      have hmem := listAt?_mem_withIndices_zero hlook
      exact ih3 hcov tag tys args vs' hmem htypes hrest hqrest
  · -- case12: enum variants, variant tag qargs
    intro rows rest qs variants tag qargs ih2 hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨tag', args, tys, rfl, hlook, htypes⟩ := hasType_enum_cases htv
      obtain ⟨htagEq, hmArgs⟩ := matches_variant_components qargs hvq
      subst tag'
      have hmem := listAt?_mem_withIndices_zero hlook
      exact ih2 hcov (tagsUnique_withIndices variants 0) tys args vs' hmem htypes hrest hmArgs hqrest
  · -- case21: enum, boolLit
    intro rows rest qs variants b hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, _, _⟩ := hasType_enum_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case22: enum, intLit
    intro rows rest qs variants n hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, _, _⟩ := hasType_enum_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case23: enum, constRef
    intro rows rest qs variants k hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, _, _⟩ := hasType_enum_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case24: enum, range
    intro rows rest qs variants lo hi hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, _, _⟩ := hasType_enum_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case25: enum, record
    intro rows rest qs variants fields hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      obtain ⟨tag, args, tys, rfl, _, _⟩ := hasType_enum_cases htv
      simp [symbolicMatchesPat] at hvq
  · -- case14: infinite, wild
    intro rows rest qs ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨_, hqrest⟩ := allMatches_cons.mp hm
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov vs' hrest hqrest
      exact specWild_sound hrowSpec hmSpec
  · -- case15: infinite, intLit n
    intro rows rest qs n ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      have hvint : v = .int n := matches_intLit_eq hvq
      subst v
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov vs' hrest hqrest
      exact specConcrete_sound hrowSpec hmSpec
  · -- case16: infinite, constRef k
    intro rows rest qs k ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      have hvc : v = .constRef k := matches_constRef_eq hvq
      subst v
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov vs' hrest hqrest
      exact specConcrete_sound hrowSpec hmSpec
  · -- case17: infinite range, empty
    intro rows rest qs lo hi hempty hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      rcases hasType_infinite_cases htv with ⟨n, rfl⟩ | ⟨k, rfl⟩
      · have hfalse := rangeEmpty_no_match hempty n
        rw [hfalse] at hvq
        simp at hvq
      · simp [symbolicMatchesPat] at hvq
  · -- case18: infinite range, non-empty
    intro rows rest qs lo hi hnotEmpty ih hcov vs hty hm
    rw [coversPatList.eq_def] at hcov
    dsimp only at hcov
    simp only [hnotEmpty] at hcov
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, hrest⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, hqrest⟩ := allMatches_cons.mp hm
      have hvint : ∃ n, v = .int n := by
        rcases hasType_infinite_cases htv with ⟨n, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨n, rfl⟩
        · simp [symbolicMatchesPat] at hvq
      obtain ⟨n, rfl⟩ := hvint
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih hcov vs' hrest hqrest
      obtain ⟨row, hrow, hfun⟩ := rangeCoverRows_sound hrowSpec hmSpec
      exact ⟨row, hrow, hfun n hvq⟩
  · -- case31: infinite, boolLit
    intro rows rest qs b hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      rcases hasType_infinite_cases htv with ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
        simp [symbolicMatchesPat] at hvq
  · -- case32: infinite, variant
    intro rows rest qs tag args hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      rcases hasType_infinite_cases htv with ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
        simp [symbolicMatchesPat] at hvq
  · -- case33: infinite, record
    intro rows rest qs fields hcov vs hty hm
    cases vs with
    | nil => simp [allHasType] at hty
    | cons v vs' =>
      obtain ⟨htv, _⟩ := allHasType_cons.mp hty
      obtain ⟨hvq, _⟩ := allMatches_cons.mp hm
      rcases hasType_infinite_cases htv with ⟨n, rfl⟩ | ⟨k, rfl⟩ <;>
        simp [symbolicMatchesPat] at hvq
  · -- case20: coversOneVariant []
    intro rest qs rows tag qargs hcov huniq vfields args vs hmem htypes hrest hmArgs hmVs
    cases hmem
  · -- case21: coversOneVariant head tag/arity match
    intro rest qs rows tag qargs fst v more htag hlen ih1
    intro hcov huniq vfields args vs hmem htypes hrest hmArgs hmVs
    have hbranch : coversPatList (v ++ rest) (qargs ++ qs)
        (specVariant rows fst v) = true := by
      simpa [coversOneVariant, htag, hlen] using hcov
    have hfstTag : fst = tag := nat_eq_of_decide htag
    have hheadMem : (tag, v) ∈ (fst, v) :: more := by
      rw [hfstTag]
      simp
    have hvfields : vfields = v := huniq tag vfields v hmem hheadMem
    subst vfields
    have hlenArgs : args.length = v.length := allHasType_length htypes
    have hlenQ : args.length = qargs.length := allMatches_length hmArgs
    have htyApp : allHasType (args ++ vs) (v ++ rest) = true := by
      rw [allHasType_append hlenArgs, htypes, hrest]
      rfl
    have hmApp : symbolicAllMatches (args ++ vs) (qargs ++ qs) = true := by
      rw [allMatches_append hlenQ, hmArgs, hmVs]
      rfl
    obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih1 hbranch (args ++ vs) htyApp hmApp
    obtain ⟨row, hrow, hmrow⟩ := specVariant_sound hrowSpec hmSpec htypes
    exact ⟨row, hrow, by simpa [hfstTag] using hmrow⟩
  · -- case22: coversOneVariant head tag match, arity mismatch
    intro rest qs rows tag qargs fst v more htag hne
    intro hcov huniq vfields args vs hmem htypes hrest hmArgs hmVs
    have hfstTag : fst = tag := nat_eq_of_decide htag
    have hheadMem : (tag, v) ∈ (fst, v) :: more := by
      rw [hfstTag]
      simp
    have hvfields : vfields = v := huniq tag vfields v hmem hheadMem
    subst vfields
    have hlenV : args.length = v.length := allHasType_length htypes
    have hlenQ : args.length = qargs.length := allMatches_length hmArgs
    exact False.elim (hne (by rw [← hlenQ, hlenV]))
  · -- case23: coversOneVariant head tag mismatch
    intro rest qs rows tag qargs fst v more hnot hrec
    intro hcov huniq vfields args vs hmem htypes hrest hmArgs hmVs
    have hcovTail : coversOneVariant rest qs rows tag qargs more = true := by
      simpa [coversOneVariant, hnot] using hcov
    have hmemMore : (tag, vfields) ∈ more := by
      rw [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · have htagEq : tag = fst := (Prod.mk.inj hhead).1
        have hbad : decide (fst = tag) = true := by
          rw [decide_eq_true_eq]
          exact htagEq.symm
        exact False.elim (hnot hbad)
      · exact htail
    have huniqMore : tagsUnique more := by
      intro t a b ha hb
      exact huniq t a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
    exact hrec hcovTail huniqMore vfields args vs hmemMore htypes hrest hmArgs hmVs
  · -- case24: coversVariantList []
    intro rest qs rows hcov tag vfields args vs hmem htypes hrest hmVs
    cases hmem
  · -- case25: coversVariantList cons
    intro rest qs rows fst v more ih1 ih3
    intro hcov tag vfields args vs hmem htypes hrest hmVs
    have hcovPair :
        (coversPatList (v ++ rest) (wilds v ++ qs) (specVariant rows fst v) &&
          coversVariantList rest qs rows more) = true := by
      simpa [coversVariantList] using hcov
    have hcovHead := (Bool.and_eq_true_iff.mp hcovPair).1
    have hcovTail := (Bool.and_eq_true_iff.mp hcovPair).2
    rw [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · have htagEq : tag = fst := (Prod.mk.inj hhead).1
      have hvEq : vfields = v := (Prod.mk.inj hhead).2
      have htypes' : allHasType args v = true := by
        simpa [hvEq] using htypes
      have hlenArgs : args.length = v.length := allHasType_length htypes'
      have htyApp : allHasType (args ++ vs) (v ++ rest) = true := by
        rw [allHasType_append hlenArgs, htypes', hrest]
        rfl
      have hlenW : args.length = (wilds v).length := by
        simpa [wilds] using hlenArgs
      have hmWild : symbolicAllMatches args (wilds v) = true :=
        allMatches_wilds.mpr (by simpa [wilds] using hlenArgs)
      have hmApp : symbolicAllMatches (args ++ vs) (wilds v ++ qs) = true := by
        rw [allMatches_append hlenW, hmWild, hmVs]
        rfl
      obtain ⟨rowSpec, hrowSpec, hmSpec⟩ := ih1 hcovHead (args ++ vs) htyApp hmApp
      obtain ⟨row, hrow, hmrow⟩ := specVariant_sound hrowSpec hmSpec htypes'
      exact ⟨row, hrow, by simpa [htagEq.symm] using hmrow⟩
    · exact ih3 hcovTail tag vfields args vs htail htypes hrest hmVs

/-! ## Irrefutability, usefulness completeness, exhaustiveness soundness -/

mutual
  private def patSize : Pat → Nat
    | .wild => 1
    | .boolLit _ => 1
    | .intLit _ => 1
    | .constRef _ => 1
    | .range _ _ => 1
    | .variant _ args => 1 + patsSize args
    | .record fields => 1 + patsSize fields

  private def patsSize : List Pat → Nat
    | [] => 0
    | p :: ps => patSize p + patsSize ps
end

private theorem patsSize_mem_le {p : Pat} {ps : List Pat} (h : p ∈ ps) :
    patSize p ≤ patsSize ps := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | htail
    · simp [patsSize]
    · exact Nat.le_trans (ih htail) (Nat.le_add_left (patsSize qs) (patSize q))

private theorem irrefutable_matches_all_aux :
    ∀ n : Nat, ∀ (p : Pat) (ty : MatchTy) (v : MatchVal),
      patSize p = n →
      patFits ty p = true →
      isIrrefutable p = true →
      hasType v ty = true →
      symbolicMatchesPat v p = true := by
  apply natStrongRec
  intro n ih p ty v hp hfit hirr hty
  cases p with
    | wild => simp only [symbolicMatchesPat]
    | boolLit _ | intLit _ | constRef _ | range _ _ | variant _ _ =>
      simp only [isIrrefutable] at hirr
      exact Bool.noConfusion hirr
    | record fields =>
      simp only [isIrrefutable] at hirr
      cases ty with
      | bool =>
        simp only [patFits] at hfit
        exact Bool.noConfusion hfit
      | infinite =>
        simp only [patFits] at hfit
        exact Bool.noConfusion hfit
      | enumTy _ =>
        simp only [patFits] at hfit
        exact Bool.noConfusion hfit
      | record tys =>
        simp only [patFits] at hfit
        obtain ⟨vals, rfl, htypes⟩ := hasType_record_cases hty
        have hfields : ∀ (ps : List Pat) (ts : List MatchTy) (vs : List MatchVal),
            (∀ q ∈ ps, patSize q < n) →
            allPatFits ts ps = true →
            allIrrefutable ps = true →
            allHasType vs ts = true →
            symbolicAllMatches vs ps = true := by
          intro ps
          induction ps with
          | nil =>
            intro ts vs hsmall hfitL hirrL htyL
            cases ts with
            | nil =>
              cases vs with
              | nil => rfl
              | cons w ws =>
                simp only [allHasType] at htyL
                exact Bool.noConfusion htyL
            | cons t ts' =>
              simp only [allPatFits] at hfitL
              exact Bool.noConfusion hfitL
          | cons q qs ihq =>
            intro ts vs hsmall hfitL hirrL htyL
            cases ts with
            | nil =>
              simp only [allPatFits] at hfitL
              exact Bool.noConfusion hfitL
            | cons t ts' =>
              cases vs with
              | nil =>
                simp only [allHasType] at htyL
                exact Bool.noConfusion htyL
              | cons w ws =>
                obtain ⟨hfitq, hfitrest⟩ := (allPatFits_cons).mp hfitL
                obtain ⟨hirrq, hirrrest⟩ := (allIrrefutable_cons).mp hirrL
                obtain ⟨htyw, htyrest⟩ := (allHasType_cons).mp htyL
                have hqmem : q ∈ q :: qs := List.mem_cons_self
                have hhead := ih (patSize q) (hsmall q hqmem) q t w rfl hfitq hirrq htyw
                have hsmallRest : ∀ r ∈ qs, patSize r < n :=
                  fun r hr => hsmall r (List.mem_cons_of_mem _ hr)
                have htail := ihq ts' ws hsmallRest hfitrest hirrrest htyrest
                change (symbolicMatchesPat w q && symbolicAllMatches ws qs) = true
                rw [hhead, htail]
                rfl
        have hsmall : ∀ q ∈ fields, patSize q < n := by
          intro q hq
          have hle := patsSize_mem_le hq
          have hsize : 1 + patsSize fields = n := by
            simpa only [patSize] using hp
          rw [← hsize]
          have hlt : patSize q < patsSize fields + 1 := Nat.lt_succ_of_le hle
          rw [Nat.add_comm]
          exact hlt
        have hmFields := hfields fields tys vals hsmall hfit hirr htypes
        change symbolicAllMatches vals fields = true
        exact hmFields

/-- If an irrefutable, well-typed pattern is matched against a well-typed
    value, it always matches. (`patFits` ensures record arity aligns.) -/
theorem irrefutable_matches_all (ty : MatchTy) (v : MatchVal) (p : Pat)
    (hfit : patFits ty p = true)
    (hirr : isIrrefutable p = true)
    (hty : hasType v ty = true) :
    symbolicMatchesPat v p = true :=
  irrefutable_matches_all_aux (patSize p) p ty v rfl hfit hirr hty

/-- Full coverage-matrix soundness: any type-correct value tuple matching the
    query patterns is matched by some row. -/
theorem coversPatList_sound (tys : List MatchTy) (qs : List Pat)
    (rows : List (List Pat))
    (hcov : coversPatList tys qs rows = true)
    (vs : List MatchVal)
    (hty : allHasType vs tys = true)
    (hm : symbolicAllMatches vs qs = true) :
    ∃ row ∈ rows, symbolicAllMatches vs row = true :=
  coversPatList_sound_core tys qs rows hcov vs hty hm

/-- Usefulness completeness: a witness value matching `arm` and no prior arm
    makes `isUseful` return `true`. -/
theorem isUseful_complete_witness (ty : MatchTy) (prior : List Pat) (arm : Pat)
    (v : MatchVal)
    (hty : hasType v ty = true)
    (hm : symbolicMatchesPat v arm = true)
    (hnone : ∀ p ∈ prior, symbolicMatchesPat v p = false) :
    isUseful ty prior arm = true := by
  unfold isUseful
  cases hcov : coversPatList [ty] [arm] (prior.map (fun p => [p])) with
  | false => simp
  | true =>
    have htyList : allHasType [v] [ty] = true := by
      simpa [allHasType] using hty
    have hmList : symbolicAllMatches [v] [arm] = true := by
      simpa [symbolicAllMatches] using hm
    obtain ⟨row, hrowMem, hrowMatch⟩ :=
      coversPatList_sound [ty] [arm] (prior.map (fun p => [p])) hcov [v] htyList hmList
    rw [List.mem_map] at hrowMem
    obtain ⟨p, hpMem, rfl⟩ := hrowMem
    have hpMatch : symbolicMatchesPat v p = true := by
      simpa [symbolicAllMatches] using hrowMatch
    have hpFalse := hnone p hpMem
    exfalso
    rw [hpFalse] at hpMatch
    simp at hpMatch

/-- Semantic exhaustiveness soundness: if `isExhaustive` is `true`, every
    well-typed value matches at least one arm. -/
theorem isExhaustive_sound (ty : MatchTy) (arms : List Pat)
    (h : isExhaustive ty arms = true) :
    ∀ v : MatchVal, hasType v ty = true →
      ∃ p ∈ arms, symbolicMatchesPat v p = true := by
  intro v hty
  unfold isExhaustive isUseful at h
  have hcov : coversPatList [ty] [Pat.wild] (arms.map (fun p => [p])) = true := by
    cases hc : coversPatList [ty] [Pat.wild] (arms.map (fun p => [p])) with
    | true => rfl
    | false => simp [hc] at h
  have htyList : allHasType [v] [ty] = true := by
    simpa [allHasType] using hty
  have hmWild : symbolicAllMatches [v] [Pat.wild] = true := by
    simp [symbolicAllMatches, symbolicMatchesPat]
  obtain ⟨row, hrowMem, hrowMatch⟩ :=
    coversPatList_sound [ty] [Pat.wild] (arms.map (fun p => [p])) hcov [v] htyList hmWild
  rw [List.mem_map] at hrowMem
  obtain ⟨p, hpMem, rfl⟩ := hrowMem
  exact ⟨p, hpMem, by simpa [symbolicAllMatches] using hrowMatch⟩

/-- Alias matching the book-facing theorem name. -/
theorem exhaustive_sound (ty : MatchTy) (arms : List Pat)
    (h : isExhaustive ty arms = true) :
    ∀ v : MatchVal, hasType v ty = true →
      ∃ p ∈ arms, symbolicMatchesPat v p = true :=
  isExhaustive_sound ty arms h

/-! ## Wildcard exhaustive completeness -/

private theorem wilds_append (a b : List MatchTy) :
    wilds (a ++ b) = wilds a ++ wilds b := by
  simp [wilds, List.map_append]

private theorem allPatFits_wilds (tys : List MatchTy) :
    allPatFits tys (wilds tys) = true := by
  induction tys with
  | nil => rfl
  | cons t ts ih =>
    have h : allPatFits (t :: ts) (Pat.wild :: wilds ts) = true :=
      (allPatFits_cons (t := t) (ts := ts) (p := Pat.wild) (ps := wilds ts)).mpr
        ⟨rfl, by simpa [wilds] using ih⟩
    simpa [wilds] using h

private theorem allIrrefutable_wilds (tys : List MatchTy) :
    allIrrefutable (wilds tys) = true := by
  induction tys with
  | nil => rfl
  | cons t ts ih =>
    have h : allIrrefutable (Pat.wild :: wilds ts) = true :=
      (allIrrefutable_cons (p := Pat.wild) (ps := wilds ts)).mpr
        ⟨rfl, by simpa [wilds] using ih⟩
    simpa [wilds] using h

private theorem mem_specConcrete_of_wild_cons {v : MatchVal}
    {rows : List (List Pat)} {ps : List Pat}
    (h : Pat.wild :: ps ∈ rows) : ps ∈ specConcrete v rows := by
  unfold specConcrete
  apply List.mem_filterMap.mpr
  exact ⟨Pat.wild :: ps, h, by simp [symbolicMatchesPat]⟩

private theorem mem_specWild_of_wild_cons {rows : List (List Pat)} {ps : List Pat}
    (h : Pat.wild :: ps ∈ rows) : ps ∈ specWild rows := by
  unfold specWild
  apply List.mem_filterMap.mpr
  exact ⟨Pat.wild :: ps, h, by simp⟩

private theorem mem_rangeCoverRows_of_wild_cons {lo : Int} {hi : Option Int}
    {rows : List (List Pat)} {ps : List Pat}
    (h : Pat.wild :: ps ∈ rows) : ps ∈ rangeCoverRows lo hi rows := by
  unfold rangeCoverRows
  apply List.mem_filterMap.mpr
  exact ⟨Pat.wild :: ps, h, by simp⟩

private theorem mem_specRecord_of_wild_cons {rows : List (List Pat)}
    {fields : List MatchTy} {ps : List Pat}
    (h : Pat.wild :: ps ∈ rows) :
    wilds fields ++ ps ∈ specRecord rows fields := by
  unfold specRecord
  apply List.mem_filterMap.mpr
  exact ⟨Pat.wild :: ps, h, by simp⟩

private theorem mem_specRecord_of_record_cons {rows : List (List Pat)}
    {fields : List MatchTy} {pats ps : List Pat}
    (h : Pat.record pats :: ps ∈ rows) (hlen : pats.length = fields.length) :
    pats ++ ps ∈ specRecord rows fields := by
  unfold specRecord
  apply List.mem_filterMap.mpr
  refine ⟨Pat.record pats :: ps, h, ?_⟩
  simp [hlen]

private theorem mem_specVariant_of_wild_cons {rows : List (List Pat)}
    {tag : Nat} {tys : List MatchTy} {ps : List Pat}
    (h : Pat.wild :: ps ∈ rows) :
    wilds tys ++ ps ∈ specVariant rows tag tys := by
  unfold specVariant
  apply List.mem_filterMap.mpr
  exact ⟨Pat.wild :: ps, h, by simp⟩

private theorem allPatFits_append_wilds_left {fields rest : List MatchTy}
    {ps : List Pat}
    (hps : allPatFits rest ps = true) :
    allPatFits (fields ++ rest) (wilds fields ++ ps) = true := by
  rw [allPatFits_append (by simp [wilds])]
  rw [allPatFits_wilds, hps]
  rfl

private theorem allIrrefutable_append_wilds_left (fields : List MatchTy)
    {ps : List Pat} (hps : allIrrefutable ps = true) :
    allIrrefutable (wilds fields ++ ps) = true := by
  rw [allIrrefutable_append]
  rw [allIrrefutable_wilds, hps]
  rfl

private theorem tysSize_lt_cons_of_one {ty : MatchTy} {rest : List MatchTy}
    (hsize : MatchTy.size ty = 1) :
    tysSize rest < tysSize (ty :: rest) := by
  have hrec : tysSize (ty :: rest) = 1 + tysSize rest := by
    simp [tysSize, hsize]
  have hlt : tysSize rest < tysSize rest + 1 := Nat.lt_succ_self _
  rw [hrec]
  simp

private theorem tysSize_append_lt_record (fields rest : List MatchTy) :
    tysSize (fields ++ rest) < tysSize (MatchTy.record fields :: rest) := by
  rw [tysSize_append]
  have hrec : tysSize (MatchTy.record fields :: rest) =
      1 + tysSize fields + tysSize rest := by
    simp [tysSize, MatchTy.size, Nat.add_assoc]
  rw [hrec]
  have hlt : tysSize fields + tysSize rest <
      (tysSize fields + tysSize rest) + 1 := Nat.lt_succ_self _
  have heq : 1 + tysSize fields + tysSize rest =
      (tysSize fields + tysSize rest) + 1 := by
    simp [Nat.add_assoc, Nat.add_comm]
  rw [heq]
  exact hlt

/-- On `.bool`, any fitting irrefutable pattern is `.wild`. -/
private theorem wild_of_fits_bool {p : Pat}
    (hfit : patFits .bool p = true) (hirr : isIrrefutable p = true) :
    p = Pat.wild := by
  cases p with
  | wild => rfl
  | boolLit _ =>
    simp only [isIrrefutable] at hirr
    exact Bool.noConfusion hirr
  | intLit _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | constRef _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | range _ _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | variant _ _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | record _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit

/-- On an enum type, any fitting irrefutable pattern is `.wild`. -/
private theorem wild_of_fits_enum {variants : List (List MatchTy)} {p : Pat}
    (hfit : patFits (.enumTy variants) p = true)
    (hirr : isIrrefutable p = true) :
    p = Pat.wild := by
  cases p with
  | wild => rfl
  | boolLit _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | intLit _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | constRef _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | range _ _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | variant _ _ =>
    simp only [isIrrefutable] at hirr
    exact Bool.noConfusion hirr
  | record _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit

/-- On `.infinite`, any fitting irrefutable pattern is `.wild`. -/
private theorem wild_of_fits_infinite {p : Pat}
    (hfit : patFits .infinite p = true) (hirr : isIrrefutable p = true) :
    p = Pat.wild := by
  cases p with
  | wild => rfl
  | boolLit _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | intLit _ =>
    simp only [isIrrefutable] at hirr
    exact Bool.noConfusion hirr
  | constRef _ =>
    simp only [isIrrefutable] at hirr
    exact Bool.noConfusion hirr
  | range _ _ =>
    simp only [isIrrefutable] at hirr
    exact Bool.noConfusion hirr
  | variant _ _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit
  | record _ =>
    simp only [patFits] at hfit
    exact Bool.noConfusion hfit

private theorem coversPatList_wild_irrefutable_aux :
    ∀ n : Nat, ∀ (tys : List MatchTy), tysSize tys = n →
      ∀ (rows : List (List Pat)) (row : List Pat),
        row ∈ rows →
        allPatFits tys row = true →
        allIrrefutable row = true →
        coversPatList tys (wilds tys) rows = true := by
  apply natStrongRec
  intro n ih tys hn rows row hrow hfit hirr
  cases tys with
    | nil =>
      cases row with
      | nil =>
        rw [coversPatList.eq_def]
        simp only [wilds, List.map_nil]
        exact List.any_eq_true.mpr ⟨[], hrow, rfl⟩
      | cons p ps =>
        simp only [allPatFits] at hfit
        exact Bool.noConfusion hfit
    | cons ty rest =>
      cases row with
      | nil =>
        simp only [allPatFits] at hfit
        exact Bool.noConfusion hfit
      | cons p psTail =>
        obtain ⟨hfitp, hfitRest⟩ := (allPatFits_cons).mp hfit
        obtain ⟨hirrp, hirrRest⟩ := (allIrrefutable_cons).mp hirr
        cases ty with
        | bool =>
          have hp : p = Pat.wild := wild_of_fits_bool hfitp hirrp
          subst p
          have hrowWild : Pat.wild :: psTail ∈ rows := hrow
          have hlt : tysSize rest < n := by
            rw [← hn]
            exact tysSize_lt_cons_of_one (ty := .bool) rfl
          have hFalse := ih (tysSize rest) hlt rest rfl
            (specConcrete (.bool false) rows) psTail
            (mem_specConcrete_of_wild_cons hrowWild) hfitRest hirrRest
          have hTrue := ih (tysSize rest) hlt rest rfl
            (specConcrete (.bool true) rows) psTail
            (mem_specConcrete_of_wild_cons hrowWild) hfitRest hirrRest
          rw [coversPatList.eq_def]
          change (coversPatList rest (wilds rest) (specConcrete (.bool false) rows) &&
            coversPatList rest (wilds rest) (specConcrete (.bool true) rows)) = true
          rw [Bool.and_eq_true]
          exact ⟨hFalse, hTrue⟩
        | record fields =>
          have hlt : tysSize (fields ++ rest) < n := by
            rw [← hn]
            exact tysSize_append_lt_record fields rest
          cases p with
          | wild =>
            have hmem := mem_specRecord_of_wild_cons (fields := fields) hrow
            have hfitNew : allPatFits (fields ++ rest) (wilds fields ++ psTail) = true :=
              allPatFits_append_wilds_left hfitRest
            have hirrNew : allIrrefutable (wilds fields ++ psTail) = true :=
              allIrrefutable_append_wilds_left fields hirrRest
            have hbranch := ih (tysSize (fields ++ rest)) hlt (fields ++ rest) rfl
              (specRecord rows fields) (wilds fields ++ psTail) hmem hfitNew hirrNew
            simpa [coversPatList, wilds, wilds_append] using hbranch
          | record pats =>
            have hfitPats : allPatFits fields pats = true := by
              simpa only [patFits] using hfitp
            have hirrPats : allIrrefutable pats = true := by
              simpa only [isIrrefutable] using hirrp
            have hlenPats : pats.length = fields.length := allPatFits_length hfitPats
            have hmem := mem_specRecord_of_record_cons (fields := fields) hrow hlenPats
            have hfitNew : allPatFits (fields ++ rest) (pats ++ psTail) = true := by
              rw [allPatFits_append hlenPats, hfitPats, hfitRest]
              rfl
            have hirrNew : allIrrefutable (pats ++ psTail) = true := by
              rw [allIrrefutable_append, hirrPats, hirrRest]
              rfl
            have hbranch := ih (tysSize (fields ++ rest)) hlt (fields ++ rest) rfl
              (specRecord rows fields) (pats ++ psTail) hmem hfitNew hirrNew
            simpa [coversPatList, wilds, wilds_append] using hbranch
          | boolLit _ | intLit _ | constRef _ | range _ _ | variant _ _ =>
            simp only [patFits] at hfitp
            exact Bool.noConfusion hfitp
        | enumTy variants =>
          have hp : p = Pat.wild := wild_of_fits_enum hfitp hirrp
          subst p
          have hrowWild : Pat.wild :: psTail ∈ rows := hrow
          have hcovVariants : ∀ (vs : List (List MatchTy)) (start : Nat),
              (∀ w ∈ vs, tysSize (w ++ rest) < n) →
              coversVariantList rest (wilds rest) rows (withIndices vs start) = true := by
            intro vs
            induction vs with
            | nil =>
              intro start hbound
              simp only [withIndices, coversVariantList]
            | cons v vs ihv =>
              intro start hbound
              have hlt : tysSize (v ++ rest) < n :=
                hbound v List.mem_cons_self
              have hmem := mem_specVariant_of_wild_cons (tag := start) (tys := v)
                (rows := rows) (ps := psTail) hrowWild
              have hfitNew : allPatFits (v ++ rest) (wilds v ++ psTail) = true :=
                allPatFits_append_wilds_left hfitRest
              have hirrNew : allIrrefutable (wilds v ++ psTail) = true :=
                allIrrefutable_append_wilds_left v hirrRest
              have hbranch := ih (tysSize (v ++ rest)) hlt (v ++ rest) rfl
                (specVariant rows start v) (wilds v ++ psTail) hmem hfitNew hirrNew
              have hbranch' :
                  coversPatList (v ++ rest) (wilds v ++ wilds rest)
                    (specVariant rows start v) = true := by
                simpa only [wilds_append] using hbranch
              have htail := ihv (start + 1)
                (fun w hw => hbound w (List.mem_cons_of_mem _ hw))
              rw [withIndices, coversVariantList.eq_def]
              simp only [hbranch', htail, Bool.and_true]
          have hbound : ∀ w ∈ variants, tysSize (w ++ rest) < n := by
            intro w hw
            rw [← hn]
            exact tysSize_lt_enum_of_mem w variants hw rest
          have hgoal : coversPatList (MatchTy.enumTy variants :: rest)
              (Pat.wild :: wilds rest) rows = true := by
            rw [coversPatList.eq_def]
            exact hcovVariants variants 0 hbound
          simpa only [wilds, List.map_cons] using hgoal
        | infinite =>
          have hp : p = Pat.wild := wild_of_fits_infinite hfitp hirrp
          subst p
          have hrowWild : Pat.wild :: psTail ∈ rows := hrow
          have hlt : tysSize rest < n := by
            rw [← hn]
            exact tysSize_lt_cons_of_one (ty := .infinite) rfl
          have hgoal : coversPatList (MatchTy.infinite :: rest)
              (Pat.wild :: wilds rest) rows = true := by
            rw [coversPatList.eq_def]
            exact ih (tysSize rest) hlt rest rfl
              (specWild rows) psTail
              (mem_specWild_of_wild_cons hrowWild) hfitRest hirrRest
          simpa only [wilds, List.map_cons] using hgoal

/-- Any well-typed irrefutable arm makes the match exhaustive according to the
    decision procedure. -/
theorem irrefutable_arm_exhaustive (ty : MatchTy) (arms : List Pat) (p : Pat)
    (hmem : p ∈ arms)
    (hfit : patFits ty p = true)
    (hirr : isIrrefutable p = true) :
    isExhaustive ty arms = true := by
  have hrow : [p] ∈ arms.map (fun q => [q]) := by
    apply List.mem_map.mpr
    exact ⟨p, hmem, rfl⟩
  have hfitRow : allPatFits [ty] [p] = true := by
    simpa only [allPatFits, Bool.and_true] using hfit
  have hirrRow : allIrrefutable [p] = true := by
    simpa only [allIrrefutable, Bool.and_true] using hirr
  have hcov := coversPatList_wild_irrefutable_aux (tysSize [ty]) [ty] rfl
    (arms.map (fun q => [q])) [p] hrow hfitRow hirrRow
  have hcov' : coversPatList [ty] [Pat.wild] (arms.map (fun q => [q])) = true := by
    simpa only [wilds, List.map_cons, List.map_nil] using hcov
  unfold isExhaustive isUseful
  simp only [hcov', Bool.not_true, Bool.not_false]

/-- Any arm list containing `.wild` is exhaustive. -/
theorem wildcard_exhaustive (ty : MatchTy) (arms : List Pat)
    (h : Pat.wild ∈ arms) :
    isExhaustive ty arms = true :=
  irrefutable_arm_exhaustive ty arms Pat.wild h rfl rfl

/-! ## Boolean exhaustiveness, missing variants, duplicate literals -/

private theorem specConcrete_singleton_map_any_empty (v : MatchVal) (arms : List Pat) :
    (specConcrete v (arms.map (fun p => [p]))).any (fun row => row.isEmpty) =
      arms.any (fun p => symbolicMatchesPat v p) := by
  induction arms with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons]
    unfold specConcrete
    rw [List.filterMap_cons]
    cases hm : symbolicMatchesPat v p with
    | true =>
      simp only [hm, List.any_cons, Bool.true_or]
      rfl
    | false =>
      simp only [hm, Bool.false_eq_true, ite_false, List.any_cons, Bool.false_or]
      exact ih

private theorem covers_base_specConcrete_bool (b : Bool) (arms : List Pat)
    (hlit : ∀ p ∈ arms, ∃ b', p = Pat.boolLit b') :
    (specConcrete (.bool b) (arms.map (fun p => [p]))).any (fun row => row.isEmpty) = true ↔
      Pat.boolLit b ∈ arms := by
  rw [specConcrete_singleton_map_any_empty]
  induction arms with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨b', rfl⟩ := hlit p (by simp)
    have hrest : ∀ q ∈ ps, ∃ c, q = Pat.boolLit c :=
      fun q hq => hlit q (List.mem_cons_of_mem _ hq)
    have ih' := ih hrest
    by_cases hb : b' = b
    · subst b'
      have hm : symbolicMatchesPat (.bool b) (.boolLit b) = true := by simp [symbolicMatchesPat]
      rw [List.any_cons, hm]
      simp
    · have hdec : decide (b' = b) = false := decide_eq_false hb
      have hm : symbolicMatchesPat (.bool b) (.boolLit b') = false := by
        simp [symbolicMatchesPat, hdec]
      have hneq : Pat.boolLit b ≠ Pat.boolLit b' := by
        intro h
        injection h with h1
        exact hb h1.symm
      have hmem : Pat.boolLit b ∈ Pat.boolLit b' :: ps ↔ Pat.boolLit b ∈ ps := by
        rw [List.mem_cons]
        constructor
        · intro hor
          rcases hor with heq | htail
          · exact False.elim (hneq heq)
          · exact htail
        · intro htail
          exact Or.inr htail
      rw [List.any_cons, hm, Bool.false_or, hmem]
      exact ih'

/-- For `.bool`, a wildcard-free list of boolean-literal arms is exhaustive
    iff both `true` and `false` literals appear. -/
theorem bool_exhaustive_iff (arms : List Pat)
    (hlit : ∀ p ∈ arms, ∃ b : Bool, p = Pat.boolLit b) :
    isExhaustive .bool arms = true ↔
      (Pat.boolLit true ∈ arms ∧ Pat.boolLit false ∈ arms) := by
  unfold isExhaustive isUseful
  simp only [Bool.not_not]
  simp only [coversPatList, Bool.and_eq_true]
  have hFalse := covers_base_specConcrete_bool false arms hlit
  have hTrue := covers_base_specConcrete_bool true arms hlit
  rw [hFalse, hTrue]
  constructor
  · intro ⟨hf, ht⟩
    exact ⟨ht, hf⟩
  · intro ⟨ht, hf⟩
    exact ⟨hf, ht⟩

/-- Semantic form of missing variant: a typed value of the variant that no
    arm matches makes the match non-exhaustive. -/
theorem enum_missing_variant_not_exhaustive
    (variants : List (List MatchTy)) (arms : List Pat)
    (tag : Nat) (vfields : List MatchTy) (args : List MatchVal)
    (hget : listAt? variants tag = some vfields)
    (hargs : allHasType args vfields = true)
    (hnone : ∀ p ∈ arms, symbolicMatchesPat (.variant tag args) p = false) :
    isExhaustive (.enumTy variants) arms = false := by
  cases h : isExhaustive (.enumTy variants) arms with
  | false => rfl
  | true =>
    have hty : hasType (.variant tag args) (.enumTy variants) = true := by
      simp only [hasType, hget]
      exact hargs
    obtain ⟨p, hpMem, hpMatch⟩ :=
      isExhaustive_sound (.enumTy variants) arms h (.variant tag args) hty
    have hfalse := hnone p hpMem
    rw [hfalse] at hpMatch
    simp at hpMatch

/-- Syntactic form of missing variant: no wildcard and no arm naming the
    variant tag. -/
theorem enum_missing_variant_syntactic_not_exhaustive
    (variants : List (List MatchTy)) (arms : List Pat)
    (tag : Nat) (vfields : List MatchTy) (args : List MatchVal)
    (hget : listAt? variants tag = some vfields)
    (hargs : allHasType args vfields = true)
    (hnoWild : ∀ p ∈ arms, p ≠ Pat.wild)
    (hnoTag : ∀ p ∈ arms, ∀ qargs, p = Pat.variant tag qargs → False) :
    isExhaustive (.enumTy variants) arms = false := by
  apply enum_missing_variant_not_exhaustive variants arms tag vfields args hget hargs
  intro p hp
  have hw := hnoWild p hp
  cases p with
  | wild => exact False.elim (hw rfl)
  | variant tag' qargs =>
    by_cases htag : tag' = tag
    · rw [htag] at hp
      exact False.elim (hnoTag (Pat.variant tag qargs) hp qargs rfl)
    · have hdec : decide (tag' = tag) = false := decide_eq_false htag
      simp [symbolicMatchesPat, hdec]
  | boolLit _ | intLit _ | constRef _ | range _ _ | record _ =>
    simp [symbolicMatchesPat]

/-- Repeating the same `constRef` on an infinite type makes the second arm
    unreachable (Bug 1). -/
theorem duplicate_const_unreachable (k : Nat) (prior : List Pat)
    (h : Pat.constRef k ∈ prior) :
    armReachable .infinite prior (.constRef k) = false := by
  have hexact : isExactDupLit .infinite prior (.constRef k) = true := by
    simp only [isExactDupLit]
    exact List.any_eq_true.mpr ⟨Pat.constRef k, h, by simp⟩
  simp [armReachable, hexact]

theorem duplicate_intLit_unreachable (n : Int) (prior : List Pat)
    (h : Pat.intLit n ∈ prior) :
    armReachable .infinite prior (.intLit n) = false := by
  have hexact : isExactDupLit .infinite prior (.intLit n) = true := by
    simp only [isExactDupLit]
    exact List.any_eq_true.mpr ⟨Pat.intLit n, h, by simp⟩
  simp [armReachable, hexact]

theorem duplicate_range_unreachable (lo : Int) (hi : Option Int)
    (prior : List Pat) (h : Pat.range lo hi ∈ prior) :
    armReachable .infinite prior (.range lo hi) = false := by
  have hexact : isExactDupLit .infinite prior (.range lo hi) = true := by
    simp only [isExactDupLit]
    exact List.any_eq_true.mpr ⟨Pat.range lo hi, h, by simp⟩
  simp [armReachable, hexact]

theorem duplicate_const_second_unreachable (k : Nat) :
    armReachable .infinite [Pat.constRef k] (Pat.constRef k) = false :=
  duplicate_const_unreachable k [Pat.constRef k] (by simp)

private theorem armReachable_const_empty (k : Nat) :
    armReachable .infinite [] (Pat.constRef k) = true := by
  have hself : symbolicMatchesPat (.constRef k) (.constRef k) = true := by simp [symbolicMatchesPat]
  have hu : isUseful .infinite [] (.constRef k) = true :=
    isUseful_complete_witness .infinite [] (.constRef k) (.constRef k)
      rfl hself (by intro p hp; simp at hp)
  have hnd : isExactDupLit .infinite [] (.constRef k) = false := by
    simp [isExactDupLit]
  simp [armReachable, hu, hnd]

private theorem armReachable_const_ne (a b : Nat) (h : a ≠ b) :
    armReachable .infinite [Pat.constRef a] (Pat.constRef b) = true := by
  have hself : symbolicMatchesPat (.constRef b) (.constRef b) = true := by simp [symbolicMatchesPat]
  have hnotmatch : symbolicMatchesPat (.constRef b) (.constRef a) = false := by
    simp [symbolicMatchesPat, decide_eq_false h]
  have hu : isUseful .infinite [.constRef a] (.constRef b) = true := by
    apply isUseful_complete_witness .infinite [.constRef a] (.constRef b) (.constRef b) rfl hself
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact hnotmatch
  have hnd : isExactDupLit .infinite [Pat.constRef a] (Pat.constRef b) = false := by
    unfold isExactDupLit
    have hba : decide (b = a) = false := decide_eq_false (fun hba => h hba.symm)
    simp [hba]
  simp [armReachable, hu, hnd]

/-! ## Concrete witnesses (Bug 1, Bug 2, positive and negative) -/

/-- Bug 1 witness: a duplicate `constRef 7` arm is unreachable while a
    different constant remains reachable. -/
theorem bug1_duplicate_const_witness :
    armReachable .infinite [Pat.constRef 7] (Pat.constRef 7) = false ∧
    armReachable .infinite [] (Pat.constRef 7) = true ∧
    armReachable .infinite [Pat.constRef 7] (Pat.constRef 8) = true := by
  refine ⟨duplicate_const_second_unreachable 7, armReachable_const_empty 7, ?_⟩
  exact armReachable_const_ne 7 8 (by decide)

/-- Bug 1 decision query witness: the first unreachable arm is index 1. -/
theorem bug1_first_unreachable_witness :
    firstUnreachableArm .infinite [Pat.constRef 7, Pat.constRef 7] = some 1 := by
  have h0 : armReachable .infinite [] (Pat.constRef 7) = true :=
    armReachable_const_empty 7
  have h1 : armReachable .infinite [Pat.constRef 7] (Pat.constRef 7) = false :=
    duplicate_const_second_unreachable 7
  simp [firstUnreachableArm, firstUnreachableGo, h0, h1]

/-- Bug 2 witness: nested boolean variant patterns are exhaustive. -/
theorem bug2_bool_variant_exhaustive_witness :
    isExhaustive (.enumTy [[.bool], []])
      [.variant 0 [.boolLit true], .variant 0 [.boolLit false], .variant 1 []] = true := by
  simp [isExhaustive, isUseful, coversPatList, coversVariantList,
    withIndices, specConcrete, specVariant, symbolicMatchesPat, wilds]

/-- Bug 2 witness: nested irrefutable record pattern inside a variant is
    exhaustive. -/
theorem bug2_record_variant_exhaustive_witness :
    isExhaustive (.enumTy [[.record [.infinite, .bool]], []])
      [.variant 0 [.record [.wild, .wild]], .variant 1 []] = true := by
  simp [isExhaustive, isUseful, coversPatList, coversVariantList,
    withIndices, specConcrete, specVariant, specRecord, specWild,
    symbolicMatchesPat, wilds]

/-- Bug 2 negative witness: missing `E::A(false)` is not exhaustive. -/
theorem bug2_incomplete_variant_not_exhaustive_witness :
    isExhaustive (.enumTy [[.bool], []])
      [.variant 0 [.boolLit true], .variant 1 []] = false := by
  simp [isExhaustive, isUseful, coversPatList, coversVariantList,
    withIndices, specConcrete, specVariant, symbolicMatchesPat, wilds]

/-- Bug 2 negative witness: a repeated variant-literal arm is unreachable. -/
theorem bug2_duplicate_arm_unreachable_witness :
    firstUnreachableArm (.enumTy [[.bool], []])
      [.variant 0 [.boolLit true], .variant 0 [.boolLit true], .variant 1 []] = some 1 := by
  simp [firstUnreachableArm, firstUnreachableGo, armReachable, isUseful, isExactDupLit,
    coversPatList, coversOneVariant, withIndices, specConcrete,
    specVariant, symbolicMatchesPat, wilds]

/-- Duplicate `intLit` and exact duplicate `range` are unreachable on infinite
    types, mirroring the Bug 1 duplicate-arm rule. -/
theorem duplicate_int_and_range_witness :
    armReachable .infinite [Pat.intLit 5] (Pat.intLit 5) = false ∧
    armReachable .infinite [Pat.range 0 (some 3)] (Pat.range 0 (some 3)) = false := by
  refine ⟨?_, ?_⟩
  · exact duplicate_intLit_unreachable 5 [Pat.intLit 5] (by simp)
  · exact duplicate_range_unreachable 0 (some 3) [Pat.range 0 (some 3)] (by simp)

/-- Positive wildcard witness and negative missing-wildcard witness. -/
theorem wildcard_and_missing_wildcard_witness :
    isExhaustive .bool [Pat.wild] = true ∧
    isExhaustive .bool [Pat.boolLit true] = false := by
  constructor
  · exact wildcard_exhaustive .bool [Pat.wild] (by simp)
  · simp [isExhaustive, isUseful, coversPatList, specConcrete, symbolicMatchesPat]

theorem constant_pattern_matches_iff (constants : Nat → Option RuntimeVal)
    (name : Nat) (subject : RuntimeVal) :
    matchesPat constants subject (.constRef name) = true ↔
      ∃ value, constants name = some value ∧ subject.same value = true := by
  cases hc : constants name <;> simp [matchesPat, hc]

theorem constant_pattern_matches_integer (n k : Int) :
    matchesPat (fun _ => some (.int k)) (.int n) (.constRef 0) = true ↔ n = k := by
  simp [matchesPat, RuntimeVal.same]

theorem unit_success_and_named_fault_coverage :
    let ty : FallibleSubject := ⟨1, true, [some (.record [.infinite]), none]⟩
    let arms : List FalliblePat := [.unit, .named 0 (.record [.wild]), .unnamed]
    fallibleExhaustive ty arms = true ∧
      fallibleExhaustive ty (arms.take 2) = false ∧
      firstUnreachableFallible ty (arms ++ [.unnamed]) = some 3 := by decide +kernel

end Formal.Proofs.Match
