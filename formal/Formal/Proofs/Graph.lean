import Formal.Spec.Graph

namespace Formal.Graph

/-! ## Sorted list helpers -/

theorem strictSorted_nil : StrictSorted [] := List.Pairwise.nil

theorem strictSorted_singleton (x : Nat) : StrictSorted [x] :=
  List.pairwise_singleton _ _

theorem mem_insertSorted (a x : Nat) (xs : List Nat) :
    x ∈ insertSorted a xs ↔ x = a ∨ x ∈ xs := by
  induction xs with
  | nil => exact List.mem_cons
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact List.mem_cons
    · split
      · rename_i heq
        cases Nat.eq_of_beq_eq_true heq
        exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ List.mem_cons_self) id⟩
      · constructor
        · intro h
          cases List.mem_cons.mp h with
          | inl hy => exact Or.inr (hy ▸ List.mem_cons_self)
          | inr hrest =>
            exact (ih.mp hrest).elim Or.inl fun h => Or.inr (List.mem_cons_of_mem _ h)
        · intro h
          cases h with
          | inl ha => exact List.mem_cons_of_mem _ (ih.mpr (Or.inl ha))
          | inr hmem =>
            cases List.mem_cons.mp hmem with
            | inl hy => exact hy ▸ List.mem_cons_self
            | inr hys => exact List.mem_cons_of_mem _ (ih.mpr (Or.inr hys))

theorem strictSorted_insertSorted (a : Nat) {xs : List Nat}
    (h : StrictSorted xs) : StrictSorted (insertSorted a xs) := by
  induction xs with
  | nil => exact strictSorted_singleton a
  | cons y ys ih =>
    unfold insertSorted
    have ⟨hy, hys⟩ := List.pairwise_cons.mp h
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      cases hz with
      | head => exact hlt
      | tail _ hz' => exact Nat.lt_trans hlt (hy z hz')
    · split
      · exact h
      · rename_i hnotlt hnoteq
        have hya : y < a := by
          refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnotlt) fun same => hnoteq ?_
          rw [same]
          exact Nat.beq_refl a
        refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
        intro z hz
        rw [mem_insertSorted] at hz
        cases hz with
        | inl hza => subst hza; exact hya
        | inr hz' => exact hy z hz'

theorem mem_unionSorted (x : Nat) (xs ys : List Nat) :
    x ∈ unionSorted xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold unionSorted
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    constructor
    · rintro (has | rfl | hys)
      · exact Or.inl (Or.inr has)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hys
    · rintro ((rfl | has) | hys)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl has
      · exact Or.inr (Or.inr hys)

theorem strictSorted_unionSorted {xs ys : List Nat}
    (_hx : StrictSorted xs) (hy : StrictSorted ys) : StrictSorted (unionSorted xs ys) := by
  unfold unionSorted
  induction xs generalizing ys with
  | nil => exact hy
  | cons a as ih =>
    simp only [List.foldl_cons]
    exact ih (List.pairwise_cons.mp _hx).2 (strictSorted_insertSorted a hy)

theorem mem_diffSorted (x : Nat) (xs ys : List Nat) :
    x ∈ diffSorted xs ys ↔ x ∈ xs ∧ x ∉ ys := by
  simp [diffSorted, List.mem_filter]

theorem strictSorted_diffSorted {xs ys : List Nat}
    (hx : StrictSorted xs) : StrictSorted (diffSorted xs ys) :=
  List.Pairwise.filter _ hx

theorem strictSorted_eq_of_mem_iff {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys)
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    cases ys with
    | nil =>
      have : a ∈ ([] : List Nat) := (hmem a).mp (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have ⟨ha, has⟩ := List.pairwise_cons.mp hx
      have ⟨hb, hbs⟩ := List.pairwise_cons.mp hy
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        cases ha_in with
        | head => rfl
        | tail _ ha_bs =>
          have hba : b < a := hb a ha_bs
          cases hb_in with
          | head => omega
          | tail _ hb_as =>
            have hab' : a < b := ha b hb_as
            omega
      subst hab
      congr 1
      apply ih has hbs
      intro z
      by_cases hz : z = a
      · subst hz
        constructor
        · intro h1; exact absurd (ha z h1) (Nat.lt_irrefl z)
        · intro h2; exact absurd (hb z h2) (Nat.lt_irrefl z)
      · have := hmem z
        simp only [List.mem_cons, hz, false_or] at this
        exact this

theorem length_le_of_strictSorted_subset {xs ys : List Nat}
    (hx : StrictSorted xs) (hsub : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha, has⟩ := List.pairwise_cons.mp hx
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ z ∈ as, z ∈ ys.erase a := by
      intro z hz
      have hz_ne : z ≠ a := by
        intro hza
        subst hza
        exact Nat.lt_irrefl z (ha z hz)
      exact (List.mem_erase_of_ne hz_ne).mpr (hsub z (List.mem_cons_of_mem a hz))
    have hle := ih has hsub'
    have hlen : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < ys.length := List.length_pos_of_mem ha_in
    simp only [List.length_cons]
    omega

theorem length_lt_of_strictSorted_ssubset {xs ys : List Nat}
    (hx : StrictSorted xs)
    (hsub : ∀ z ∈ xs, z ∈ ys)
    (w : Nat) (hw_in : w ∈ ys) (hw_not : w ∉ xs) : xs.length < ys.length := by
  have hsub' : ∀ z ∈ xs, z ∈ ys.erase w := by
    intro z hz
    have hz_ne : z ≠ w := by
      intro hzw
      subst hzw
      exact hw_not hz
    exact (List.mem_erase_of_ne hz_ne).mpr (hsub z hz)
  have hle := length_le_of_strictSorted_subset hx hsub'
  have hlen : (ys.erase w).length = ys.length - 1 := List.length_erase_of_mem hw_in
  have hpos : 0 < ys.length := List.length_pos_of_mem hw_in
  omega

theorem not_eq_implies_exists_diff {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys)
    (hsub : ∀ z ∈ xs, z ∈ ys)
    (hne : xs ≠ ys) : ∃ w ∈ ys, w ∉ xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact absurd rfl hne
    | cons b bs => exact ⟨b, List.mem_cons_self .., by simp⟩
  | cons a as ih =>
    cases ys with
    | nil =>
      have : a ∈ ([] : List Nat) := hsub a (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have ⟨ha, has⟩ := List.pairwise_cons.mp hx
      have ⟨hb, hbs⟩ := List.pairwise_cons.mp hy
      have ha_in : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
      cases ha_in with
      | head =>
        have hsub' : ∀ z ∈ as, z ∈ bs := by
          intro z hz
          have hz_in := hsub z (List.mem_cons_of_mem a hz)
          cases hz_in with
          | head => exact absurd (ha a hz) (Nat.lt_irrefl a)
          | tail _ hz' => exact hz'
        have hne' : as ≠ bs := by
          intro heq
          apply hne
          rw [heq]
        obtain ⟨w, hw_in, hw_not⟩ := ih has hbs hsub' hne'
        refine ⟨w, List.mem_cons_of_mem a hw_in, ?_⟩
        intro hw_cons
        cases hw_cons with
        | head => exact absurd (hb a hw_in) (Nat.lt_irrefl a)
        | tail _ hw_as => exact hw_not hw_as
      | tail _ ha_bs =>
        refine ⟨b, List.mem_cons_self .., ?_⟩
        intro hb_cons
        have hba : b < a := hb a ha_bs
        cases hb_cons with
        | head => omega
        | tail _ hb_as =>
          have hab : a < b := ha b hb_as
          omega

theorem length_lt_of_strictSorted_subset_ne {xs ys : List Nat}
    (hx : StrictSorted xs) (hy : StrictSorted ys)
    (hsub : ∀ z ∈ xs, z ∈ ys) (hne : xs ≠ ys) : xs.length < ys.length := by
  obtain ⟨w, hw_in, hw_not⟩ := not_eq_implies_exists_diff hx hy hsub hne
  exact length_lt_of_strictSorted_ssubset hx hsub w hw_in hw_not

/-! ## Region `outlives` theorems -/

theorem outlivesFuel_mono (g : Graph) (outer inner : Nat) {k m : Nat}
    (hkm : k ≤ m) (h : outlivesFuel g outer inner k = true) :
    outlivesFuel g outer inner m = true := by
  induction k generalizing inner m with
  | zero => simp [outlivesFuel] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [outlivesFuel] at h ⊢
      split
      · rfl
      · rename_i hne
        simp only [hne] at h
        cases hg : g.regions[inner]? with
        | none => simp [hg] at h
        | some opt =>
          cases opt with
          | none => simp [hg] at h
          | some p =>
            simp only [hg] at h
            exact ih p (by omega) h

theorem outlivesFuel_le_of_wf (g : Graph) (hwf : WellFormed g)
    (outer inner : Nat) (hinner : inner < g.regions.size) {k : Nat}
    (h : outlivesFuel g outer inner k = true) : outer ≤ inner := by
  induction k generalizing inner with
  | zero => simp [outlivesFuel] at h
  | succ k ih =>
    simp only [outlivesFuel] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      exact Nat.le_of_eq heq.symm
    · cases hg : g.regions[inner]? with
      | none => simp [hg] at h
      | some opt =>
        cases opt with
        | none => simp [hg] at h
        | some p =>
          simp only [hg] at h
          have hp_eq : g.regions[inner] = some p := by
            rw [Array.getElem?_eq_getElem hinner] at hg
            exact Option.some.inj hg
          have hp_lt : p < inner := hwf.parent_lt inner hinner p hp_eq
          have hp_sz : p < g.regions.size := Nat.lt_trans hp_lt hinner
          have hle : outer ≤ p := ih p hp_sz h
          exact Nat.le_trans hle (Nat.le_of_lt hp_lt)

theorem outlivesFuel_enough_of_wf (g : Graph) (hwf : WellFormed g)
    (outer inner : Nat) (hinner : inner < g.regions.size) {k m : Nat}
    (hk : inner + 1 ≤ k) (h : outlivesFuel g outer inner m = true) :
    outlivesFuel g outer inner k = true := by
  induction m generalizing inner k with
  | zero => simp [outlivesFuel] at h
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [outlivesFuel] at h ⊢
      split
      · rfl
      · rename_i hne
        simp only [hne] at h
        cases hg : g.regions[inner]? with
        | none => simp [hg] at h
        | some opt =>
          cases opt with
          | none => simp [hg] at h
          | some p =>
            simp only [hg] at h
            have hp_eq : g.regions[inner] = some p := by
              rw [Array.getElem?_eq_getElem hinner] at hg
              exact Option.some.inj hg
            have hp_lt : p < inner := hwf.parent_lt inner hinner p hp_eq
            have hp_sz : p < g.regions.size := Nat.lt_trans hp_lt hinner
            have hpk : p + 1 ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.succ_lt_succ hp_lt) hk)
            exact ih p hp_sz hpk h

theorem outlivesFuel_trans (g : Graph) (a b c : Nat) {k m : Nat}
    (hab : outlivesFuel g a b k = true)
    (hbc : outlivesFuel g b c m = true) :
    outlivesFuel g a c (m + k) = true := by
  induction m generalizing c with
  | zero => simp [outlivesFuel] at hbc
  | succ m ih =>
    simp only [outlivesFuel] at hbc
    split at hbc
    · rename_i heq
      simp only [beq_iff_eq] at heq
      subst heq
      exact outlivesFuel_mono g a c (by omega) hab
    · have hsum : m + 1 + k = (m + k) + 1 := by omega
      rw [hsum]
      simp only [outlivesFuel]
      split
      · rfl
      · cases hg : g.regions[c]? with
        | none => simp [hg] at hbc
        | some opt =>
          cases opt with
          | none => simp [hg] at hbc
          | some p =>
            simp only [hg] at hbc
            exact ih p hbc

theorem outlivesFuel_eq_of_oob (g : Graph) (outer inner : Nat)
    (h : g.regions.size ≤ inner) {k : Nat}
    (ho : outlivesFuel g outer inner k = true) : inner = outer := by
  cases k with
  | zero => simp [outlivesFuel] at ho
  | succ k =>
    simp only [outlivesFuel] at ho
    split at ho
    · rename_i heq
      simpa using heq
    · have hnone : g.regions[inner]? = none := Array.getElem?_eq_none h
      simp [hnone] at ho

/-- 1. `outlives` is reflexive for every graph and every region. -/
theorem outlives_refl (g : Graph) (r : RegionId) : outlives g r r = true := by
  simp [outlives, outlivesFuel]

/-- 2. `outlives` is transitive on well-formed graphs. -/
theorem outlives_trans (g : Graph) (hwf : WellFormed g) (a b c : RegionId)
    (hab : outlives g a b = true) (hbc : outlives g b c = true) :
    outlives g a c = true := by
  by_cases hc : c < g.regions.size
  · have hlong := outlivesFuel_trans g a b c hab hbc
    exact outlivesFuel_enough_of_wf g hwf a c hc (Nat.succ_le_succ (Nat.le_of_lt hc)) hlong
  · have hcb : c = b := outlivesFuel_eq_of_oob g b c (Nat.le_of_not_lt hc) hbc
    subst hcb
    exact hab

/-- 3. `outlives` is antisymmetric on well-formed graphs. -/
theorem outlives_antisymm (g : Graph) (hwf : WellFormed g) (a b : RegionId)
    (hab : outlives g a b = true) (hba : outlives g b a = true) : a = b := by
  dsimp only [RegionId] at *
  by_cases hb : b < g.regions.size
  · have hle1 : a ≤ b := outlivesFuel_le_of_wf g hwf a b hb hab
    have ha : a < g.regions.size := Nat.lt_of_le_of_lt hle1 hb
    have hle2 : b ≤ a := outlivesFuel_le_of_wf g hwf b a ha hba
    exact Nat.le_antisymm hle1 hle2
  · exact (outlivesFuel_eq_of_oob g a b (Nat.le_of_not_lt hb) hab).symm

/-- 4. `outlives` is not symmetric: an outer region outlives a child, not vice versa. -/
theorem outlives_not_symm :
    ∃ (g : Graph) (a b : RegionId),
      WellFormed g ∧ a < g.regions.size ∧ b < g.regions.size ∧
      outlives g a b = true ∧ outlives g b a = false := by
  refine ⟨{ blocks := #[], regions := #[none, some 0] }, 0, 1, ?_, by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  · intro r hr p hp
    match r, hr with
    | 0, _ => simp at hp
    | 1, _ =>
      have hp0 : p = 0 := by simpa using hp.symm
      rw [hp0]
      decide

/-! ## `readsAndWrites` and `allBindings` invariants -/

private def rwStep (st : List Nat × List Nat) (instr : SimpleInstr) : List Nat × List Nat :=
  match instr with
  | .load x => if st.2.contains x then st else (insertSorted x st.1, st.2)
  | .store x => (st.1, insertSorted x st.2)
  | .other => st

private def abStep (acc : List Nat) (instr : SimpleInstr) : List Nat :=
  match instr with
  | .load x => insertSorted x acc
  | .store x => insertSorted x acc
  | .other => acc

theorem readsAndWrites_foldl_sorted (instrs : List SimpleInstr)
    (reads writes : List Nat)
    (hr : StrictSorted reads) (hw : StrictSorted writes) :
    StrictSorted (instrs.foldl rwStep (reads, writes)).1 ∧
    StrictSorted (instrs.foldl rwStep (reads, writes)).2 := by
  induction instrs generalizing reads writes with
  | nil => exact ⟨hr, hw⟩
  | cons instr rest ih =>
    simp only [List.foldl_cons]
    cases instr with
    | load x =>
      dsimp only [rwStep]
      split
      · exact ih reads writes hr hw
      · exact ih (insertSorted x reads) writes (strictSorted_insertSorted x hr) hw
    | store x =>
      exact ih reads (insertSorted x writes) hr (strictSorted_insertSorted x hw)
    | other =>
      exact ih reads writes hr hw

theorem insertAll_sorted (xs acc : List Nat) (h : StrictSorted acc) :
    StrictSorted (insertAll xs acc) := by
  unfold insertAll
  induction xs generalizing acc with
  | nil => exact h
  | cons x rest ih => exact ih _ (strictSorted_insertSorted x h)

theorem mem_insertAll (z : Nat) (xs acc : List Nat) :
    z ∈ insertAll xs acc ↔ z ∈ xs ∨ z ∈ acc := by
  unfold insertAll
  induction xs generalizing acc with
  | nil => exact ⟨Or.inr, fun h => h.elim (fun h => nomatch h) id⟩
  | cons x rest ih =>
    refine (ih (insertSorted x acc)).trans ?_
    constructor
    · rintro (h | h)
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · cases (mem_insertSorted x z acc).mp h with
        | inl same => subst same; exact Or.inl List.mem_cons_self
        | inr old => exact Or.inr old
    · rintro (h | h)
      · cases h with
        | head => exact Or.inr ((mem_insertSorted z z acc).mpr (Or.inl rfl))
        | tail _ h => exact Or.inl h
      · exact Or.inr ((mem_insertSorted x z acc).mpr (Or.inr h))

theorem readsAndWrites_sorted (b : Block) :
    StrictSorted (readsAndWrites b).1 ∧ StrictSorted (readsAndWrites b).2 := by
  have heq : readsAndWrites b = b.instrs.foldl rwStep (insertAll b.needs [], []) := by
    unfold readsAndWrites
    congr 1
  rw [heq]
  exact readsAndWrites_foldl_sorted b.instrs _ []
    (insertAll_sorted b.needs [] strictSorted_nil) strictSorted_nil

theorem insert_foldl_allBindings_sub (instrs : List SimpleInstr) (acc : List Nat) :
    ∀ z ∈ acc, z ∈ instrs.foldl abStep acc := by
  induction instrs generalizing acc with
  | nil => intro z hz; exact hz
  | cons instr rest ih =>
    simp only [List.foldl_cons, abStep]
    intro z hz
    cases instr with
    | load x => exact ih (insertSorted x acc) z ((mem_insertSorted x z acc).mpr (Or.inr hz))
    | store x => exact ih (insertSorted x acc) z ((mem_insertSorted x z acc).mpr (Or.inr hz))
    | other => exact ih acc z hz

theorem mem_reads_foldl_imp_instr (instrs : List SimpleInstr)
    (reads writes : List Nat) (z : Nat)
    (hz : z ∈ (instrs.foldl rwStep (reads, writes)).1) :
    z ∈ reads ∨ SimpleInstr.load z ∈ instrs := by
  induction instrs generalizing reads writes with
  | nil => exact Or.inl hz
  | cons instr rest ih =>
    simp only [List.foldl_cons] at hz
    cases instr with
    | load x =>
      dsimp only [rwStep] at hz
      split at hz
      · cases ih reads writes hz with
        | inl h1 => exact Or.inl h1
        | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)
      · cases ih (insertSorted x reads) writes hz with
        | inl h1 =>
          cases (mem_insertSorted x z reads).mp h1 with
          | inl hzx => subst hzx; exact Or.inr (List.mem_cons_self ..)
          | inr hr => exact Or.inl hr
        | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)
    | store x =>
      cases ih reads (insertSorted x writes) hz with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)
    | other =>
      cases ih reads writes hz with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (List.mem_cons_of_mem _ h2)

theorem load_mem_foldl_allBindings (instrs : List SimpleInstr) (acc : List Nat)
    (z : Nat) (hz : SimpleInstr.load z ∈ instrs) :
    z ∈ instrs.foldl abStep acc := by
  induction instrs generalizing acc with
  | nil => cases hz
  | cons instr rest ih =>
    simp only [List.foldl_cons, abStep]
    cases hz with
    | head =>
      exact insert_foldl_allBindings_sub rest (insertSorted z acc) z
        ((mem_insertSorted z z acc).mpr (Or.inl rfl))
    | tail _ hrest =>
      cases instr with
      | load x => exact ih (insertSorted x acc) hrest
      | store x => exact ih (insertSorted x acc) hrest
      | other => exact ih acc hrest

theorem blocks_foldl_allBindings_sub (bs : List Block) (acc : List Nat)
    (z : Nat) (hz : z ∈ acc) :
    z ∈ bs.foldl (fun a blk => blk.instrs.foldl abStep (insertAll blk.needs a)) acc := by
  induction bs generalizing acc with
  | nil => exact hz
  | cons b rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (insert_foldl_allBindings_sub b.instrs _ z
      ((mem_insertAll z b.needs acc).mpr (Or.inr hz)))

theorem mem_allBindings_of_read (bs : List Block) (acc : List Nat)
    (blk : Block) (hblk : blk ∈ bs) (z : Nat)
    (hz : z ∈ blk.needs ∨ SimpleInstr.load z ∈ blk.instrs) :
    z ∈ bs.foldl (fun a b => b.instrs.foldl abStep (insertAll b.needs a)) acc := by
  induction bs generalizing acc with
  | nil => cases hblk
  | cons b rest ih =>
    simp only [List.foldl_cons]
    cases hblk with
    | head =>
      apply blocks_foldl_allBindings_sub rest _ z
      cases hz with
      | inl need =>
        exact insert_foldl_allBindings_sub blk.instrs _ z
          ((mem_insertAll z blk.needs acc).mpr (Or.inl need))
      | inr load => exact load_mem_foldl_allBindings blk.instrs _ z load
    | tail _ hrest =>
      exact ih _ hrest

theorem reads_subset_allBindings (g : Graph) (i : Nat) (hi : i < g.blocks.size)
    (z : Nat) (hz : z ∈ (readsAndWrites g.blocks[i]).1) :
    z ∈ allBindings g := by
  have hrw_eq : readsAndWrites g.blocks[i] =
      g.blocks[i].instrs.foldl rwStep (insertAll g.blocks[i].needs [], []) := by
    unfold readsAndWrites
    congr 1
  rw [hrw_eq] at hz
  have hread : z ∈ g.blocks[i].needs ∨ SimpleInstr.load z ∈ g.blocks[i].instrs := by
    cases mem_reads_foldl_imp_instr g.blocks[i].instrs _ [] z hz with
    | inl h =>
      cases (mem_insertAll z g.blocks[i].needs []).mp h with
      | inl need => exact Or.inl need
      | inr none => cases none
    | inr h => exact Or.inr h
  have hab_eq : allBindings g = g.blocks.toList.foldl
      (fun a blk => blk.instrs.foldl abStep (insertAll blk.needs a)) [] := by
    unfold allBindings
    rw [← Array.foldl_toList]
    rfl
  rw [hab_eq]
  have hmem : g.blocks[i] ∈ g.blocks.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  exact mem_allBindings_of_read g.blocks.toList [] g.blocks[i] hmem z hread

/-! ## Array `getD` and `setIfInBounds` helpers -/

theorem getD_eq_getElem_of_lt {α : Type} [Inhabited α] (arr : Array α) (i : Nat)
    (hi : i < arr.size) (d : α) : arr.getD i d = arr[i] := by
  simp [Array.getD, hi]

theorem getD_eq_default_of_ge {α : Type} [Inhabited α] (arr : Array α) (i : Nat)
    (hi : arr.size ≤ i) (d : α) : arr.getD i d = d := by
  have hn : ¬ i < arr.size := Nat.not_lt_of_ge hi
  simp [Array.getD, hn]

theorem getD_setIfInBounds_self {α : Type} [Inhabited α] (arr : Array α) (i : Nat)
    (hi : i < arr.size) (v : α) (d : α) :
    (arr.setIfInBounds i v).getD i d = v := by
  rw [getD_eq_getElem_of_lt _ i (by simp [hi]) d]
  simp [Array.setIfInBounds, hi]

theorem getD_setIfInBounds_ne {α : Type} [Inhabited α] (arr : Array α) (i j : Nat)
    (hne : j ≠ i) (v : α) (d : α) :
    (arr.setIfInBounds i v).getD j d = arr.getD j d := by
  by_cases hi : i < arr.size
  · have heq : arr.setIfInBounds i v = arr.set i v hi := by
      unfold Array.setIfInBounds
      simp only [hi, ↓reduceDIte]
    rw [heq]
    by_cases hj : j < arr.size
    · rw [getD_eq_getElem_of_lt _ j (by simp [hj]) d, getD_eq_getElem_of_lt _ j hj d]
      exact Array.getElem_set_ne hi (by simp [hj]) hne.symm
    · rw [getD_eq_default_of_ge _ j (by simp; omega) d, getD_eq_default_of_ge _ j (by omega) d]
  · simp [Array.setIfInBounds, hi]

theorem getD_facts (g : Graph) (i : Nat) (hi : i < g.blocks.size) :
    (g.blocks.map readsAndWrites).getD i ([], []) = readsAndWrites g.blocks[i] := by
  rw [getD_eq_getElem_of_lt _ i (by simp [hi])]
  simp

theorem getD_blocks (g : Graph) (i : Nat) (hi : i < g.blocks.size) :
    g.blocks.getD i default = g.blocks[i] :=
  getD_eq_getElem_of_lt g.blocks i hi default

/-! ## Fixpoint analysis of `reachable` -/

/-- Step function for block live-out. -/
def stepOut (g : Graph) (into : Array (List Nat)) (i : Nat) : List Nat :=
  (g.blocks.getD i default).succs.foldl (fun acc s => unionSorted acc (into.getD s [])) []

/-- Step function for block live-in. -/
def stepIn (facts : Array (List Nat × List Nat))
    (after : List Nat) (i : Nat) : List Nat :=
  let (reads, writes) := facts.getD i ([], [])
  unionSorted reads (diffSorted after writes)

theorem mem_foldl_unionSorted (succs : List Nat) (into : Array (List Nat))
    (acc : List Nat) (b : Nat) :
    b ∈ succs.foldl (fun a s => unionSorted a (into.getD s [])) acc ↔
      b ∈ acc ∨ ∃ s ∈ succs, b ∈ into.getD s [] := by
  induction succs generalizing acc with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, mem_unionSorted, List.mem_cons]
    constructor
    · rintro ((hb | hs) | ⟨t, ht, hbt⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨s, Or.inl rfl, hs⟩
      · exact Or.inr ⟨t, Or.inr ht, hbt⟩
    · rintro (hb | ⟨t, (rfl | ht), hbt⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hbt)
      · exact Or.inr ⟨t, ht, hbt⟩

theorem strictSorted_foldl_unionSorted (succs : List Nat) (into : Array (List Nat))
    (acc : List Nat)
    (hacc : StrictSorted acc)
    (hinto : ∀ s, StrictSorted (into.getD s [])) :
    StrictSorted (succs.foldl (fun a s => unionSorted a (into.getD s [])) acc) := by
  induction succs generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
    exact ih (unionSorted acc (into.getD s []))
      (strictSorted_unionSorted hacc (hinto s))

theorem mem_stepOut (g : Graph) (into : Array (List Nat)) (i b : Nat) :
    b ∈ stepOut g into i ↔ ∃ s ∈ (g.blocks.getD i default).succs, b ∈ into.getD s [] := by
  unfold stepOut
  rw [mem_foldl_unionSorted]
  simp

theorem mem_stepIn (facts : Array (List Nat × List Nat))
    (after : List Nat) (i b : Nat) :
    b ∈ stepIn facts after i ↔
      b ∈ (facts.getD i ([], [])).1 ∨ (b ∈ after ∧ b ∉ (facts.getD i ([], [])).2) := by
  unfold stepIn
  rw [mem_unionSorted, mem_diffSorted]

/-- Sum of lengths of the first `k` entries of an array of lists. -/
def prefixLen (arr : Array (List Nat)) : Nat → Nat
  | 0 => 0
  | k + 1 => prefixLen arr k + (arr.getD k []).length

theorem prefixLen_mono (a b : Array (List Nat)) (k : Nat)
    (h : ∀ i < k, (a.getD i []).length ≤ (b.getD i []).length) :
    prefixLen a k ≤ prefixLen b k := by
  induction k with
  | zero => simp [prefixLen]
  | succ k ih =>
    simp only [prefixLen]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem prefixLen_lt_of_step (a b : Array (List Nat)) (k j : Nat)
    (hj : j < k)
    (h : ∀ i < k, (a.getD i []).length ≤ (b.getD i []).length)
    (hlt : (a.getD j []).length < (b.getD j []).length) :
    prefixLen a k < prefixLen b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prefixLen]
    by_cases hjk : j = k
    · subst hjk
      have h1 := prefixLen_mono a b j (fun i hi => h i (Nat.lt_succ_of_lt hi))
      omega
    · have hj' : j < k := by omega
      have h1 := ih hj' (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h k (Nat.lt_succ_self k)
      omega

theorem prefixLen_le_bound (arr : Array (List Nat)) (k bound : Nat)
    (h : ∀ i < k, (arr.getD i []).length ≤ bound) :
    prefixLen arr k ≤ k * bound := by
  induction k with
  | zero => simp [prefixLen]
  | succ k ih =>
    simp only [prefixLen, Nat.succ_mul]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem prefixLen_replicate_nil (k : Nat) :
    prefixLen (Array.replicate k ([] : List Nat)) k = 0 := by
  suffices ∀ m, m ≤ k → prefixLen (Array.replicate k ([] : List Nat)) m = 0 from
    this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixLen, ih (Nat.le_of_succ_le hm)]
    rw [getD_eq_getElem_of_lt _ m (by simp; omega)]
    simp

/-- State potential used to prove termination of `reachableLoop` before fuel runs out. -/
def potential (n : Nat) (into out : Array (List Nat)) : Nat :=
  prefixLen into n + prefixLen out n

/-- Core invariant preserved throughout `reachablePass` and `reachableLoop`. -/
structure ReachInv (g : Graph) (into out : Array (List Nat)) : Prop where
  into_size : into.size = g.blocks.size
  out_size : out.size = g.blocks.size
  into_sorted : ∀ i, StrictSorted (into.getD i [])
  out_sorted : ∀ i, StrictSorted (out.getD i [])
  into_sub : ∀ i < g.blocks.size, ∀ b ∈ into.getD i [], b ∈ allBindings g
  out_sub : ∀ i < g.blocks.size, ∀ b ∈ out.getD i [], b ∈ allBindings g
  into_live : ∀ i < g.blocks.size, ∀ b ∈ into.getD i [], LiveAlong g b i
  infl : ∀ i < g.blocks.size,
    (∀ b ∈ out.getD i [], b ∈ stepOut g into i) ∧
    (∀ b ∈ into.getD i [], b ∈ stepIn (g.blocks.map readsAndWrites) (stepOut g into i) i)

theorem reachInv_init (g : Graph) :
    ReachInv g (Array.replicate g.blocks.size []) (Array.replicate g.blocks.size []) where
  into_size := by simp
  out_size := by simp
  into_sorted := fun i => by
    by_cases hi : i < g.blocks.size
    · rw [getD_eq_getElem_of_lt _ i (by simp [hi])]; simp [strictSorted_nil]
    · rw [getD_eq_default_of_ge _ i (by simp; omega)]; exact strictSorted_nil
  out_sorted := fun i => by
    by_cases hi : i < g.blocks.size
    · rw [getD_eq_getElem_of_lt _ i (by simp [hi])]; simp [strictSorted_nil]
    · rw [getD_eq_default_of_ge _ i (by simp; omega)]; exact strictSorted_nil
  into_sub := fun i hi b hb => by
    rw [getD_eq_getElem_of_lt _ i (by simp [hi])] at hb; simp at hb
  out_sub := fun i hi b hb => by
    rw [getD_eq_getElem_of_lt _ i (by simp [hi])] at hb; simp at hb
  into_live := fun i hi b hb => by
    rw [getD_eq_getElem_of_lt _ i (by simp [hi])] at hb; simp at hb
  infl := fun i hi =>
    ⟨fun b hb => by rw [getD_eq_getElem_of_lt _ i (by simp [hi])] at hb; simp at hb,
     fun b hb => by rw [getD_eq_getElem_of_lt _ i (by simp [hi])] at hb; simp at hb⟩

theorem potential_le_bound (g : Graph) {into out : Array (List Nat)}
    (hinv : ReachInv g into out) :
    potential g.blocks.size into out ≤ 2 * g.blocks.size * (allBindings g).length := by
  have h1 : prefixLen into g.blocks.size ≤ g.blocks.size * (allBindings g).length :=
    prefixLen_le_bound into g.blocks.size (allBindings g).length fun i hi =>
      length_le_of_strictSorted_subset (hinv.into_sorted i) (hinv.into_sub i hi)
  have h2 : prefixLen out g.blocks.size ≤ g.blocks.size * (allBindings g).length :=
    prefixLen_le_bound out g.blocks.size (allBindings g).length fun i hi =>
      length_le_of_strictSorted_subset (hinv.out_sorted i) (hinv.out_sub i hi)
  unfold potential
  rw [Nat.mul_assoc]
  have hsum := Nat.add_le_add h1 h2
  rw [← Nat.two_mul] at hsum
  exact hsum

theorem stepOut_mono (g : Graph) {a b : Array (List Nat)}
    (h : ∀ i, ∀ z ∈ a.getD i [], z ∈ b.getD i []) (i : Nat) :
    ∀ z ∈ stepOut g a i, z ∈ stepOut g b i := by
  intro z hz
  rw [mem_stepOut] at hz ⊢
  obtain ⟨s, hs, hzs⟩ := hz
  exact ⟨s, hs, h s z hzs⟩

theorem stepIn_mono (facts : Array (List Nat × List Nat))
    {a b : List Nat} (h : ∀ z ∈ a, z ∈ b) (i : Nat) :
    ∀ z ∈ stepIn facts a i, z ∈ stepIn facts b i := by
  intro z hz
  rw [mem_stepIn] at hz ⊢
  cases hz with
  | inl hr => exact Or.inl hr
  | inr hw => exact Or.inr ⟨h z hw.1, hw.2⟩

theorem reachablePass_step_eq (g : Graph) (facts : Array (List Nat × List Nat))
    (no : Nat) (into out : Array (List Nat)) (changed : Bool) :
    reachablePass g facts (no + 1) into out changed =
    let after := stepOut g into no
    let before := stepIn facts after no
    if (after != out.getD no []) || (before != into.getD no []) then
      reachablePass g facts no (into.setIfInBounds no before) (out.setIfInBounds no after) true
    else
      reachablePass g facts no into out changed := rfl

theorem reachablePass_spec (g : Graph) (no : Nat) (hno : no ≤ g.blocks.size)
    (into out : Array (List Nat)) (changed : Bool)
    (hinv : ReachInv g into out) :
    let res := reachablePass g (g.blocks.map readsAndWrites) no into out changed
    ReachInv g res.1 res.2.1 ∧
    (∀ i, ∀ z ∈ into.getD i [], z ∈ res.1.getD i []) ∧
    (∀ i, ∀ z ∈ out.getD i [], z ∈ res.2.1.getD i []) ∧
    (changed = true → res.2.2 = true) ∧
    (res.2.2 = false →
      res.1 = into ∧ res.2.1 = out ∧
      ∀ i < no,
        out.getD i [] = stepOut g into i ∧
        into.getD i [] = stepIn (g.blocks.map readsAndWrites) (out.getD i []) i) ∧
    (changed = false → res.2.2 = true →
      potential g.blocks.size into out < potential g.blocks.size res.1 res.2.1) := by
  induction no generalizing into out changed with
  | zero =>
    simp only [reachablePass]
    refine ⟨hinv, fun _ _ h => h, fun _ _ h => h, fun h => h, ?_, ?_⟩
    · intro _; exact ⟨trivial, trivial, fun i hi => by omega⟩
    · intro h1 h2; rw [h1] at h2; cases h2
  | succ no ih =>
    have hlt : no < g.blocks.size := by omega
    let facts := g.blocks.map readsAndWrites
    let after := stepOut g into no
    let before := stepIn facts after no
    have hfacts_eq : facts.getD no ([], []) = readsAndWrites g.blocks[no] := getD_facts g no hlt
    have hblk_eq : g.blocks.getD no default = g.blocks[no] := getD_blocks g no hlt
    have hafter_sorted : StrictSorted after :=
      strictSorted_foldl_unionSorted _ into [] strictSorted_nil hinv.into_sorted
    have hbefore_sorted : StrictSorted before := by
      have ⟨hr_s, _⟩ := readsAndWrites_sorted g.blocks[no]
      change StrictSorted (unionSorted (facts.getD no ([], [])).1 (diffSorted after (facts.getD no ([], [])).2))
      rw [hfacts_eq]
      exact strictSorted_unionSorted hr_s (strictSorted_diffSorted hafter_sorted)
    have hafter_sup : ∀ z ∈ out.getD no [], z ∈ after := (hinv.infl no hlt).1
    have hbefore_sup : ∀ z ∈ into.getD no [], z ∈ before := (hinv.infl no hlt).2
    show ReachInv g (reachablePass g facts (no + 1) into out changed).1
      (reachablePass g facts (no + 1) into out changed).2.1 ∧ _
    rw [reachablePass_step_eq g facts no into out changed]
    dsimp only
    by_cases hdiff : ((after != out.getD no []) || (before != into.getD no [])) = true
    · simp only [show ((stepOut g into no != out.getD no []) || (stepIn facts (stepOut g into no) no != into.getD no [])) = true from hdiff, ↓reduceIte]
      let into1 := into.setIfInBounds no before
      let out1 := out.setIfInBounds no after
      have hno_in : no < into.size := by rw [hinv.into_size]; exact hlt
      have hno_out : no < out.size := by rw [hinv.out_size]; exact hlt
      have hmono_in : ∀ i, ∀ z ∈ into.getD i [], z ∈ into1.getD i [] := by
        intro i z hz
        by_cases hi : i = no
        · rw [hi, getD_setIfInBounds_self into no hno_in before []]
          rw [hi] at hz
          exact hbefore_sup z hz
        · rw [getD_setIfInBounds_ne into no i hi before []]
          exact hz
      have hmono_out : ∀ i, ∀ z ∈ out.getD i [], z ∈ out1.getD i [] := by
        intro i z hz
        by_cases hi : i = no
        · rw [hi, getD_setIfInBounds_self out no hno_out after []]
          rw [hi] at hz
          exact hafter_sup z hz
        · rw [getD_setIfInBounds_ne out no i hi after []]
          exact hz
      have hinv1 : ReachInv g into1 out1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [into1, hinv.into_size]
        · simp [out1, hinv.out_size]
        · intro i
          by_cases hi : i = no
          · rw [hi, getD_setIfInBounds_self into no hno_in before []]; exact hbefore_sorted
          · rw [getD_setIfInBounds_ne into no i hi before []]; exact hinv.into_sorted i
        · intro i
          by_cases hi : i = no
          · rw [hi, getD_setIfInBounds_self out no hno_out after []]; exact hafter_sorted
          · rw [getD_setIfInBounds_ne out no i hi after []]; exact hinv.out_sorted i
        · intro i hi z hz
          by_cases hino : i = no
          · rw [hino, getD_setIfInBounds_self into no hno_in before []] at hz
            rw [mem_stepIn, hfacts_eq] at hz
            cases hz with
            | inl hr => exact reads_subset_allBindings g no hlt z hr
            | inr hw =>
              rw [mem_stepOut] at hw
              obtain ⟨s, _, hzs⟩ := hw.1
              by_cases hsb : s < g.blocks.size
              · exact hinv.into_sub s hsb z hzs
              · rw [getD_eq_default_of_ge into s (by rw [hinv.into_size]; exact Nat.le_of_not_lt hsb)] at hzs
                cases hzs
          · rw [getD_setIfInBounds_ne into no i hino before []] at hz
            exact hinv.into_sub i hi z hz
        · intro i hi z hz
          by_cases hino : i = no
          · rw [hino, getD_setIfInBounds_self out no hno_out after []] at hz
            rw [mem_stepOut] at hz
            obtain ⟨s, _, hzs⟩ := hz
            by_cases hsb : s < g.blocks.size
            · exact hinv.into_sub s hsb z hzs
            · rw [getD_eq_default_of_ge into s (by rw [hinv.into_size]; exact Nat.le_of_not_lt hsb)] at hzs
              cases hzs
          · rw [getD_setIfInBounds_ne out no i hino after []] at hz
            exact hinv.out_sub i hi z hz
        · intro i hi z hz
          by_cases hino : i = no
          · rw [hino]
            rw [hino, getD_setIfInBounds_self into no hno_in before []] at hz
            rw [mem_stepIn, hfacts_eq] at hz
            cases hz with
            | inl hr => exact LiveAlong.read hlt hr
            | inr hw =>
              rw [mem_stepOut, hblk_eq] at hw
              obtain ⟨s, hs, hzs⟩ := hw.1
              by_cases hsb : s < g.blocks.size
              · exact LiveAlong.step hlt hs hw.2 (hinv.into_live s hsb z hzs)
              · rw [getD_eq_default_of_ge into s (by rw [hinv.into_size]; exact Nat.le_of_not_lt hsb)] at hzs
                cases hzs
          · rw [getD_setIfInBounds_ne into no i hino before []] at hz
            exact hinv.into_live i hi z hz
        · intro i hi
          constructor
          · intro z hz
            by_cases hino : i = no
            · rw [hino]
              rw [hino, getD_setIfInBounds_self out no hno_out after []] at hz
              exact stepOut_mono g hmono_in no z hz
            · rw [getD_setIfInBounds_ne out no i hino after []] at hz
              exact stepOut_mono g hmono_in i z ((hinv.infl i hi).1 z hz)
          · intro z hz
            by_cases hino : i = no
            · rw [hino]
              rw [hino, getD_setIfInBounds_self into no hno_in before []] at hz
              exact stepIn_mono facts (stepOut_mono g hmono_in no) no z hz
            · rw [getD_setIfInBounds_ne into no i hino before []] at hz
              exact stepIn_mono facts (stepOut_mono g hmono_in i) i z ((hinv.infl i hi).2 z hz)
      have hpot_inc : potential g.blocks.size into out < potential g.blocks.size into1 out1 := by
        have hlen_in : ∀ i < g.blocks.size, (into.getD i []).length ≤ (into1.getD i []).length :=
          fun i _ => length_le_of_strictSorted_subset (hinv.into_sorted i) (hmono_in i)
        have hlen_out : ∀ i < g.blocks.size, (out.getD i []).length ≤ (out1.getD i []).length :=
          fun i _ => length_le_of_strictSorted_subset (hinv.out_sorted i) (hmono_out i)
        have hple_in := prefixLen_mono into into1 g.blocks.size hlen_in
        have hple_out := prefixLen_mono out out1 g.blocks.size hlen_out
        simp only [Bool.or_eq_true, bne_iff_ne] at hdiff
        unfold potential
        cases hdiff with
        | inl hne_out =>
          have hlt_out : (out.getD no []).length < (out1.getD no []).length := by
            rw [getD_setIfInBounds_self out no hno_out after []]
            exact length_lt_of_strictSorted_subset_ne (hinv.out_sorted no) hafter_sorted
              hafter_sup (Ne.symm hne_out)
          have := prefixLen_lt_of_step out out1 g.blocks.size no hlt hlen_out hlt_out
          omega
        | inr hne_in =>
          have hlt_in : (into.getD no []).length < (into1.getD no []).length := by
            rw [getD_setIfInBounds_self into no hno_in before []]
            exact length_lt_of_strictSorted_subset_ne (hinv.into_sorted no) hbefore_sorted
              hbefore_sup (Ne.symm hne_in)
          have := prefixLen_lt_of_step into into1 g.blocks.size no hlt hlen_in hlt_in
          omega
      have hrec := ih (by omega) into1 out1 true hinv1
      obtain ⟨hinv', hm_in', hm_out', hch', _, _⟩ := hrec
      refine ⟨hinv',
        fun i z hz => hm_in' i z (hmono_in i z hz),
        fun i z hz => hm_out' i z (hmono_out i z hz),
        fun _ => hch' rfl,
        ?_,
        fun _ _ => ?_⟩
      · intro hc
        exact absurd (hch' rfl) (by rw [hc]; decide)
      have hlen_in' : ∀ i < g.blocks.size,
          (into1.getD i []).length ≤ ((reachablePass g facts no into1 out1 true).1.getD i []).length :=
        fun i _ => length_le_of_strictSorted_subset (hinv1.into_sorted i) (hm_in' i)
      have hlen_out' : ∀ i < g.blocks.size,
          (out1.getD i []).length ≤ ((reachablePass g facts no into1 out1 true).2.1.getD i []).length :=
        fun i _ => length_le_of_strictSorted_subset (hinv1.out_sorted i) (hm_out' i)
      have h1 := prefixLen_mono into1 (reachablePass g facts no into1 out1 true).1 g.blocks.size hlen_in'
      have h2 := prefixLen_mono out1 (reachablePass g facts no into1 out1 true).2.1 g.blocks.size hlen_out'
      exact Nat.lt_of_lt_of_le hpot_inc (Nat.add_le_add h1 h2)
    · simp only [Bool.not_eq_true] at hdiff
      simp only [show ((stepOut g into no != out.getD no []) || (stepIn facts (stepOut g into no) no != into.getD no [])) = false from hdiff, Bool.false_eq_true, ↓reduceIte]
      have hnot_or : after = out.getD no [] ∧ before = into.getD no [] := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hdiff
        exact hdiff
      have hrec := ih (by omega) into out changed hinv
      obtain ⟨hinv', hm_in', hm_out', hch', hfalse', hpot'⟩ := hrec
      refine ⟨hinv', hm_in', hm_out', hch', ?_, hpot'⟩
      intro hc
      obtain ⟨heq_in, heq_out, hall⟩ := hfalse' hc
      refine ⟨heq_in, heq_out, fun i hi => ?_⟩
      by_cases hino : i = no
      · rw [hino]
        exact ⟨hnot_or.1.symm, by rw [← hnot_or.1]; exact hnot_or.2.symm⟩
      · exact hall i (by omega)

theorem reachableLoop_spec (g : Graph) (fuel : Nat)
    (into out : Array (List Nat)) (rounds : Nat)
    (hinv : ReachInv g into out)
    (hfuel : 2 * g.blocks.size * (allBindings g).length + 1 ≤ fuel + potential g.blocks.size into out) :
    let res := reachableLoop g (g.blocks.map readsAndWrites) fuel into out rounds
    ReachInv g res.into res.out ∧
    IsFixpoint g res := by
  induction fuel generalizing into out rounds with
  | zero =>
    have hb := potential_le_bound g hinv
    omega
  | succ fuel ih =>
    simp only [reachableLoop]
    have hpass := reachablePass_spec g g.blocks.size (Nat.le_refl _) into out false hinv
    generalize hres : reachablePass g (g.blocks.map readsAndWrites) g.blocks.size into out false = p at hpass ⊢
    rcases p with ⟨into', out', changed⟩
    obtain ⟨hinv', _, _, _, hfalse, hpot⟩ := hpass
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨heq_in, heq_out, hall⟩ := hfalse rfl
      subst heq_in; subst heq_out
      refine ⟨hinv, hinv.into_size, hinv.out_size, fun i hi => ?_⟩
      have ⟨hout_eq, hin_eq⟩ := hall i hi
      constructor
      · intro b
        rw [hout_eq, mem_stepOut, getD_blocks g i hi]
      · intro b
        rw [hin_eq, mem_stepIn, getD_facts g i hi]
    | true =>
      simp only [ite_true]
      have hinc : potential g.blocks.size into out < potential g.blocks.size into' out' := hpot rfl rfl
      exact ih into' out' (rounds + 1) hinv' (by omega)

theorem reachable_inv (g : Graph) : ReachInv g (reachable g).into (reachable g).out := by
  unfold reachable
  refine (reachableLoop_spec g _ _ _ 0 (reachInv_init g) ?_).1
  simp only [potential, prefixLen_replicate_nil]
  omega

/-- 5. `reachable g` always satisfies the backward dataflow fixpoint equations. -/
theorem reachable_is_fixpoint (g : Graph) (_hwf : WellFormed g) :
    IsFixpoint g (reachable g) := by
  unfold reachable
  refine (reachableLoop_spec g _ _ _ 0 (reachInv_init g) ?_).2
  simp only [potential, prefixLen_replicate_nil]
  omega

/-- 6. Soundness: every binding in `(reachable g).into[i]` is genuinely live along some path. -/
theorem reachable_sound (g : Graph) (i : BlockId) (hi : i < g.blocks.size) (b : BindingId)
    (hb : b ∈ (reachable g).into.getD i []) : LiveAlong g b i :=
  (reachable_inv g).into_live i hi b hb

/-- Upper bound relation against any fixpoint `r`. -/
def LeFix (r : Reach) (into out : Array (List Nat)) : Prop :=
  (∀ i < r.into.size, ∀ b ∈ into.getD i [], b ∈ r.into.getD i []) ∧
  (∀ i < r.out.size, ∀ b ∈ out.getD i [], b ∈ r.out.getD i [])

theorem reachablePass_leFix (g : Graph) (r : Reach) (hfix : IsFixpoint g r)
    (no : Nat) (hno : no ≤ g.blocks.size)
    (into out : Array (List Nat)) (changed : Bool)
    (hsize_in : into.size = g.blocks.size) (hsize_out : out.size = g.blocks.size)
    (hle : LeFix r into out) :
    let res := reachablePass g (g.blocks.map readsAndWrites) no into out changed
    res.1.size = g.blocks.size ∧ res.2.1.size = g.blocks.size ∧ LeFix r res.1 res.2.1 := by
  induction no generalizing into out changed with
  | zero => exact ⟨hsize_in, hsize_out, hle⟩
  | succ no ih =>
    have hlt : no < g.blocks.size := by omega
    let facts := g.blocks.map readsAndWrites
    let after := stepOut g into no
    let before := stepIn facts after no
    show (reachablePass g facts (no + 1) into out changed).1.size = g.blocks.size ∧ _
    rw [reachablePass_step_eq g facts no into out changed]
    dsimp only
    by_cases hdiff : ((after != out.getD no []) || (before != into.getD no [])) = true
    · simp only [show ((stepOut g into no != out.getD no []) || (stepIn facts (stepOut g into no) no != into.getD no [])) = true from hdiff, ↓reduceIte]
      have hno_in : no < into.size := by rw [hsize_in]; exact hlt
      have hno_out : no < out.size := by rw [hsize_out]; exact hlt
      have hafter_sub : ∀ b ∈ after, b ∈ r.out.getD no [] := by
        intro b hb
        rw [mem_stepOut, getD_blocks g no hlt] at hb
        obtain ⟨s, hs, hbs⟩ := hb
        by_cases hsb : s < r.into.size
        · exact ((hfix.2.2 no hlt).1 b).mpr ⟨s, hs, hle.1 s hsb b hbs⟩
        · rw [getD_eq_default_of_ge into s (by rw [hsize_in, ← hfix.1]; exact Nat.le_of_not_lt hsb)] at hbs
          cases hbs
      have hbefore_sub : ∀ b ∈ before, b ∈ r.into.getD no [] := by
        intro b hb
        rw [mem_stepIn, getD_facts g no hlt] at hb
        refine ((hfix.2.2 no hlt).2 b).mpr ?_
        cases hb with
        | inl hr => exact Or.inl hr
        | inr hw => exact Or.inr ⟨hafter_sub b hw.1, hw.2⟩
      apply ih (by omega)
      · simp [hsize_in]
      · simp [hsize_out]
      · refine ⟨?_, ?_⟩
        · intro i hi b hb
          by_cases hino : i = no
          · rw [hino, getD_setIfInBounds_self into no hno_in before []] at hb
            rw [hino]
            exact hbefore_sub b hb
          · rw [getD_setIfInBounds_ne into no i hino before []] at hb
            exact hle.1 i hi b hb
        · intro i hi b hb
          by_cases hino : i = no
          · rw [hino, getD_setIfInBounds_self out no hno_out after []] at hb
            rw [hino]
            exact hafter_sub b hb
          · rw [getD_setIfInBounds_ne out no i hino after []] at hb
            exact hle.2 i hi b hb
    · simp only [Bool.not_eq_true] at hdiff
      simp only [show ((stepOut g into no != out.getD no []) || (stepIn facts (stepOut g into no) no != into.getD no [])) = false from hdiff, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) into out changed hsize_in hsize_out hle

theorem reachableLoop_leFix (g : Graph) (r : Reach) (hfix : IsFixpoint g r)
    (fuel : Nat) (into out : Array (List Nat)) (rounds : Nat)
    (hsize_in : into.size = g.blocks.size) (hsize_out : out.size = g.blocks.size)
    (hle : LeFix r into out) :
    LeFix r (reachableLoop g (g.blocks.map readsAndWrites) fuel into out rounds).into
            (reachableLoop g (g.blocks.map readsAndWrites) fuel into out rounds).out := by
  induction fuel generalizing into out rounds with
  | zero => exact hle
  | succ fuel ih =>
    simp only [reachableLoop]
    have hpass := reachablePass_leFix g r hfix g.blocks.size (Nat.le_refl _) into out false
      hsize_in hsize_out hle
    generalize hres : reachablePass g (g.blocks.map readsAndWrites) g.blocks.size into out false = p at hpass ⊢
    rcases p with ⟨into', out', changed⟩
    cases changed with
    | false => exact hpass.2.2
    | true => exact ih into' out' (rounds + 1) hpass.1 hpass.2.1 hpass.2.2

/-- 7. Minimality: `reachable g` is contained in every fixpoint `r`. -/
theorem reachable_least (g : Graph) (r : Reach) (hfix : IsFixpoint g r)
    (i : BlockId) (hi : i < g.blocks.size) (b : BindingId) :
    (b ∈ (reachable g).into.getD i [] → b ∈ r.into.getD i []) ∧
    (b ∈ (reachable g).out.getD i [] → b ∈ r.out.getD i []) := by
  have hle : LeFix r (reachable g).into (reachable g).out := by
    unfold reachable
    apply reachableLoop_leFix g r hfix
    · simp
    · simp
    · refine ⟨?_, ?_⟩
      · intro j hj z hz
        have hlt : j < g.blocks.size := by rw [← hfix.1]; exact hj
        rw [getD_eq_getElem_of_lt _ j (by simp; exact hlt)] at hz
        simp at hz
      · intro j hj z hz
        have hlt : j < g.blocks.size := by rw [← hfix.2.1]; exact hj
        rw [getD_eq_getElem_of_lt _ j (by simp; exact hlt)] at hz
        simp at hz
  exact ⟨hle.1 i (by rw [hfix.1]; exact hi) b, hle.2 i (by rw [hfix.2.1]; exact hi) b⟩

/-! ## Store-before-load and loop witness -/

theorem store_before_load_reads_writes (reg : Nat) (succs needs : List Nat) (b : Nat) :
    readsAndWrites { region := reg, succs, instrs := [.store b, .load b], needs } =
      (insertAll needs [], [b]) := by
  simp [readsAndWrites, insertSorted]

/-- 8. In a block whose instructions are `[store b, load b]`, `b` is not live-in,
    unless the block reads it through a register of another block. -/
theorem store_before_load_not_live_in (g : Graph) (i : BlockId) (hi : i < g.blocks.size)
    (b : BindingId) (hinstrs : g.blocks[i].instrs = [.store b, .load b])
    (hneeds : b ∉ g.blocks[i].needs) :
    b ∉ (reachable g).into.getD i [] := by
  have hrw : readsAndWrites g.blocks[i] = (insertAll g.blocks[i].needs [], [b]) := by
    cases hb_eq : g.blocks[i] with
    | mk reg succs instrs needs =>
      simp only [hb_eq] at hinstrs
      subst hinstrs
      exact store_before_load_reads_writes reg succs needs b
  intro hmem
  have hlive : LiveAlong g b i := reachable_sound g i hi b hmem
  cases hlive with
  | read _ hr =>
    rw [hrw] at hr
    cases (mem_insertAll b g.blocks[i].needs []).mp hr with
    | inl need => exact hneeds need
    | inr none => cases none
  | step _ _ hnotw _ =>
    rw [hrw] at hnotw
    exact hnotw (List.mem_cons_self ..)

private def loopGraph : Graph := {
  blocks := #[
    { region := 0, succs := [1], instrs := [.load 0] },
    { region := 0, succs := [0], instrs := [] }
  ],
  regions := #[none]
}

private theorem loopGraph_facts :
    loopGraph.blocks.map readsAndWrites = #[([0], []), ([], [])] := by
  apply Array.toList_inj.mp
  rw [Array.toList_map]
  simp [loopGraph, readsAndWrites, insertAll, insertSorted]

private theorem loopGraph_allBindings : allBindings loopGraph = [0] := by
  unfold allBindings
  rw [← Array.foldl_toList]
  simp [loopGraph, insertAll, insertSorted]

private theorem unionSorted_nil_left (xs : List Nat) : unionSorted [] xs = xs := by
  simp [unionSorted]

private theorem diffSorted_nil_right (xs : List Nat) : diffSorted xs [] = xs := by
  simp [diffSorted]

private theorem loopGraph_pass (into out : Array (List Nat))
    (in0 in1 out0 out1 : List Nat)
    (hi0 : into = #[in0, in1]) (ho0 : out = #[out0, out1]) :
    reachablePass loopGraph #[([0], []), ([], [])] 2 into out false =
      let after1 := in0
      let before1 := in0
      let ch1 := (after1 != out1) || (before1 != in1)
      let in1' := if ch1 then before1 else in1
      let out1' := if ch1 then after1 else out1
      let after0 := in1'
      let before0 := unionSorted [0] in1'
      let ch0 := (after0 != out0) || (before0 != in0)
      let in0' := if ch0 then before0 else in0
      let out0' := if ch0 then after0 else out0
      (#[in0', in1'], #[out0', out1'], ch0 || ch1) := by
  subst hi0; subst ho0
  have h1 : ∀ (a b : List Nat), (#[a, b] : Array (List Nat)).getD 1 [] = b := fun _ _ => rfl
  have h0 : ∀ (a b : List Nat), (#[a, b] : Array (List Nat)).getD 0 [] = a := fun _ _ => rfl
  have s1 : ∀ (a b v : List Nat), (#[a, b] : Array (List Nat)).setIfInBounds 1 v = #[a, v] :=
    fun _ _ _ => by simp [Array.setIfInBounds]
  have s0 : ∀ (a b v : List Nat), (#[a, b] : Array (List Nat)).setIfInBounds 0 v = #[v, b] :=
    fun _ _ _ => by simp [Array.setIfInBounds]
  rw [reachablePass_step_eq, show stepOut loopGraph #[in0, in1] 1 = in0 by
        unfold stepOut; simp [loopGraph, unionSorted_nil_left]]
  dsimp only
  rw [show stepIn #[([0], []), ([], [])] in0 1 = in0 by
        unfold stepIn; simp [diffSorted_nil_right, unionSorted_nil_left]]
  rw [h1, h1]
  by_cases hc1 : ((in0 != out1) || (in0 != in1)) = true
  · simp only [hc1, ↓reduceIte, s1]
    rw [reachablePass_step_eq, show stepOut loopGraph #[in0, in0] 0 = in0 by
          unfold stepOut; simp [loopGraph, unionSorted_nil_left]]
    dsimp only
    rw [show stepIn #[([0], []), ([], [])] in0 0 = unionSorted [0] in0 by
          unfold stepIn; simp [diffSorted_nil_right]]
    rw [h0, h0]
    by_cases hc0 : ((in0 != out0) || (unionSorted [0] in0 != in0)) = true
    · simp only [hc0, ↓reduceIte, s0]; rfl
    · simp only [Bool.not_eq_true] at hc0
      simp only [hc0, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [Bool.not_eq_true] at hc1
    simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    rw [reachablePass_step_eq, show stepOut loopGraph #[in0, in1] 0 = in1 by
          unfold stepOut; simp [loopGraph, unionSorted_nil_left]]
    dsimp only
    rw [show stepIn #[([0], []), ([], [])] in1 0 = unionSorted [0] in1 by
          unfold stepIn; simp [diffSorted_nil_right]]
    rw [h0, h0]
    by_cases hc0 : ((in1 != out0) || (unionSorted [0] in1 != in0)) = true
    · simp only [hc0, ↓reduceIte, s0]; rfl
    · simp only [Bool.not_eq_true] at hc0
      simp only [hc0, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem loopGraph_reachable_eq :
    reachable loopGraph = { into := #[[0], [0]], out := #[[0], [0]], rounds := 3 } := by
  have hu0 : unionSorted [0] [] = [0] := by simp [unionSorted, insertSorted]
  have hu00 : unionSorted [0] [0] = [0] := by simp [unionSorted, insertSorted]
  unfold reachable
  rw [loopGraph_facts, loopGraph_allBindings]
  have hsz : loopGraph.blocks.size = 2 := rfl
  rw [hsz]
  change reachableLoop loopGraph #[([0], []), ([], [])] 6 #[[], []] #[[], []] 0 = _
  unfold reachableLoop
  rw [hsz, loopGraph_pass #[[], []] #[[], []] [] [] [] [] rfl rfl]
  simp only [hu0, bne_self_eq_false, Bool.false_or, Bool.or_false,
    Bool.false_eq_true, show (([0] : List Nat) != []) = true from rfl, ↓reduceIte]
  unfold reachableLoop
  rw [hsz, loopGraph_pass #[[0], []] #[[], []] [0] [] [] [] rfl rfl]
  simp only [hu00, bne_self_eq_false, Bool.or_false, Bool.or_true,
    show (([0] : List Nat) != []) = true from rfl, ↓reduceIte]
  unfold reachableLoop
  rw [hsz, loopGraph_pass #[[0], [0]] #[[0], [0]] [0] [0] [0] [0] rfl rfl]
  simp only [hu00, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- 9. Loop witness: a two-block loop requires multiple rounds and propagates liveness around the back-edge. -/
theorem loop_witness :
    ∃ (g : Graph),
      WellFormed g ∧
      2 ≤ (reachable g).rounds ∧
      0 ∈ (reachable g).into.getD 1 [] ∧
      LiveAlong g 0 1 := by
  have hwf : WellFormed loopGraph := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi s hs
      match i, hi with
      | 0, _ =>
        have hs1 : s = 1 := by simpa [loopGraph] using hs
        rw [hs1]; decide
      | 1, _ =>
        have hs0 : s = 0 := by simpa [loopGraph] using hs
        rw [hs0]; decide
    · intro i hi
      match i, hi with
      | 0, _ => show 0 < 1; decide
      | 1, _ => show 0 < 1; decide
    · intro r hr p hp
      match r, hr with
      | 0, _ => simp [loopGraph] at hp
  have hr : 0 ∈ (reachable loopGraph).into.getD 1 [] := by
    rw [loopGraph_reachable_eq]
    simp [Array.getD]
  have hrounds : 2 ≤ (reachable loopGraph).rounds := by
    rw [loopGraph_reachable_eq]
    decide
  exact ⟨loopGraph, hwf, hrounds, hr, reachable_sound loopGraph 1 (by decide) 0 hr⟩

/-! ## `endsOnEdge` specification -/

/-- 10. Exact characterization of bindings ending on outgoing edges of `fromBlk`. -/
theorem endsOnEdge_spec (g : Graph) (r : Reach) (fromBlk toBlk : BlockId) (ids : List BindingId) :
    (toBlk, ids) ∈ endsOnEdge g r fromBlk ↔
      (∃ (h : fromBlk < g.blocks.size), toBlk ∈ g.blocks[fromBlk].succs) ∧
      ids = diffSorted (r.out.getD fromBlk []) (r.into.getD toBlk []) ∧
      ids ≠ [] := by
  unfold endsOnEdge
  by_cases hf : fromBlk < g.blocks.size
  · simp only [Array.getElem?_eq_getElem hf, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, hopt⟩
      split at hopt
      · cases hopt
      · rename_i hne
        simp only [Option.some.injEq, Prod.mk.injEq] at hopt
        rcases hopt with ⟨rfl, rfl⟩
        refine ⟨⟨hf, hs⟩, rfl, ?_⟩
        intro hempty
        have htrue : (diffSorted (r.out.getD fromBlk []) (r.into.getD s [])).isEmpty = true := by
          rw [hempty]; rfl
        exact hne htrue
    · rintro ⟨⟨_, hs⟩, rfl, hne⟩
      refine ⟨toBlk, hs, ?_⟩
      cases h : diffSorted (r.out.getD fromBlk []) (r.into.getD toBlk []) with
      | nil => exact absurd h hne
      | cons hd tl => simp
  · have hnone : g.blocks[fromBlk]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hf)
    simp only [hnone, List.not_mem_nil, false_iff]
    rintro ⟨⟨hlt, _⟩, _, _⟩
    exact hf hlt

/-! ## `lastNeeded` specification -/

theorem lastTouchingIndex_go_spec (instrs : List SimpleInstr) (bindings : List Nat)
    (start : Nat) (acc : Option Nat) (idx : Nat) :
    lastTouchingIndex.go bindings start acc instrs = some idx ↔
      ((idx ≥ start ∧ idx < start + instrs.length ∧
        (∃ b ∈ bindings, instrTouches (instrs.getD (idx - start) .other) b = true) ∧
        (∀ j, idx < j → j < start + instrs.length →
          ∀ b ∈ bindings, instrTouches (instrs.getD (j - start) .other) b = false)) ∨
       (acc = some idx ∧
        (∀ j, j < instrs.length →
          ∀ b ∈ bindings, instrTouches (instrs.getD j .other) b = false))) := by
  induction instrs generalizing start acc with
  | nil =>
    simp [lastTouchingIndex.go]
    omega
  | cons instr rest ih =>
    simp only [lastTouchingIndex.go, List.length_cons]
    by_cases ht : bindings.any (instrTouches instr) = true
    · simp only [ht, ite_true]
      rw [ih (start + 1) (some start)]
      simp only [List.any_eq_true] at ht
      constructor
      · rintro (⟨hge, hlt, htouch, hlater⟩ | ⟨heq, hnone⟩)
        · left
          refine ⟨by omega, by omega, ?_, ?_⟩
          · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
            rw [hsub]
            exact htouch
          · intro j hj1 hj2 b hb
            have hsub : j - start = (j - (start + 1)) + 1 := by omega
            rw [hsub]
            exact hlater j hj1 (by omega) b hb
        · left
          have hidx : idx = start := by cases heq; rfl
          refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [hidx, Nat.sub_self]; simpa using ht
          · intro j hj1 hj2 b hb
            have hsub : j - start = (j - (start + 1)) + 1 := by omega
            rw [hsub]
            exact hnone (j - (start + 1)) (by omega) b hb
      · rintro (⟨hge, hlt, htouch, hlater⟩ | ⟨_, hnone⟩)
        · by_cases heq : idx = start
          · right
            refine ⟨by rw [heq], fun j hj b hb => ?_⟩
            have := hlater (start + 1 + j) (by omega) (by omega) b hb
            have hsub : start + 1 + j - start = j + 1 := by omega
            rw [hsub] at this
            simpa using this
          · left
            refine ⟨by omega, by omega, ?_, ?_⟩
            · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
              rw [hsub] at htouch
              exact htouch
            · intro j hj1 hj2 b hb
              have hsub : j - start = (j - (start + 1)) + 1 := by omega
              have := hlater j hj1 (by omega) b hb
              rw [hsub] at this
              exact this
        · exfalso
          obtain ⟨b, hb, hbt⟩ := ht
          have := hnone 0 (by omega) b hb
          simp at this
          rw [this] at hbt
          cases hbt
    · simp only [ht, Bool.false_eq_true, ite_false]
      rw [ih (start + 1) acc]
      have hall_false : ∀ b ∈ bindings, instrTouches instr b = false := by
        intro b hb
        cases h : instrTouches instr b with
        | false => rfl
        | true =>
          exfalso
          apply ht
          exact List.any_eq_true.mpr ⟨b, hb, h⟩
      constructor
      · rintro (⟨hge, hlt, htouch, hlater⟩ | ⟨heq, hnone⟩)
        · left
          refine ⟨by omega, by omega, ?_, ?_⟩
          · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
            rw [hsub]
            exact htouch
          · intro j hj1 hj2 b hb
            have hsub : j - start = (j - (start + 1)) + 1 := by omega
            rw [hsub]
            exact hlater j hj1 (by omega) b hb
        · right
          refine ⟨heq, fun j hj b hb => ?_⟩
          cases j with
          | zero => exact hall_false b hb
          | succ j' => exact hnone j' (by omega) b hb
      · rintro (⟨hge, hlt, htouch, hlater⟩ | ⟨heq, hnone⟩)
        · by_cases heq : idx = start
          · exfalso
            obtain ⟨b, hb, hbt⟩ := htouch
            rw [heq, Nat.sub_self] at hbt
            simp [hall_false b hb] at hbt
          · left
            refine ⟨by omega, by omega, ?_, ?_⟩
            · have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
              rw [hsub] at htouch
              exact htouch
            · intro j hj1 hj2 b hb
              have hsub : j - start = (j - (start + 1)) + 1 := by omega
              have := hlater j hj1 (by omega) b hb
              rw [hsub] at this
              exact this
        · right
          refine ⟨heq, fun j hj b hb => hnone (j + 1) (by omega) b hb⟩

/-- 11. Exact characterization of `lastNeeded`: a block/index pair is reported iff no binding
    is live-out, at least one is live-in or written, and `idx` is the last touching instruction. -/
theorem lastNeeded_spec (g : Graph) (r : Reach) (bindings : List BindingId)
    (blk : BlockId) (idx : Nat) :
    (blk, idx) ∈ lastNeeded g r bindings ↔
      ∃ (h : blk < g.blocks.size),
        (∀ b ∈ bindings, b ∉ r.out.getD blk []) ∧
        (∃ b ∈ bindings, b ∈ r.into.getD blk [] ∨
          g.blocks[blk].instrs.any (fun i => instrWrites i b) = true) ∧
        idx < g.blocks[blk].instrs.length ∧
        (∃ b ∈ bindings, instrTouches (g.blocks[blk].instrs.getD idx .other) b = true) ∧
        (∀ j, idx < j → j < g.blocks[blk].instrs.length →
          ∀ b ∈ bindings, instrTouches (g.blocks[blk].instrs.getD j .other) b = false) := by
  unfold lastNeeded
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨no, hno_range, hopt⟩
    have hno : no < g.blocks.size := List.mem_range.mp hno_range
    rw [getD_blocks g no hno] at hopt
    by_cases hout : bindings.any (fun b => (r.out.getD no []).contains b) = true
    · rw [ite_eq_left hout] at hopt; cases hopt
    · rw [ite_eq_right hout] at hopt
      by_cases ht : bindings.any (fun b =>
          (r.into.getD no []).contains b || g.blocks[no].instrs.any (fun i => instrWrites i b)) = true
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false] at hopt
        cases hlast : lastTouchingIndex g.blocks[no].instrs bindings with
        | none => simp [hlast] at hopt
        | some atIdx =>
          simp only [hlast, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, rfl⟩
          have hspec := (lastTouchingIndex_go_spec g.blocks[no].instrs bindings 0 none atIdx).mp hlast
          have ⟨hidx_lt, htouch, hlater⟩ :
              atIdx < g.blocks[no].instrs.length ∧
              (∃ b ∈ bindings, instrTouches (g.blocks[no].instrs.getD atIdx .other) b = true) ∧
              (∀ j, atIdx < j → j < g.blocks[no].instrs.length →
                ∀ b ∈ bindings, instrTouches (g.blocks[no].instrs.getD j .other) b = false) := by
            cases hspec with
            | inl h =>
              refine ⟨by simpa [Nat.zero_add] using h.2.1,
                      by simpa [Nat.sub_zero] using h.2.2.1,
                      fun j hj1 hj2 b hb => by simpa [Nat.sub_zero] using h.2.2.2 j hj1 (by simpa [Nat.zero_add] using hj2) b hb⟩
            | inr h => cases h.1
          refine ⟨hno, ?_, ?_, hidx_lt, htouch, hlater⟩
          · intro b hb hbin
            apply hout
            exact List.any_eq_true.mpr ⟨b, hb, by simpa using hbin⟩
          · obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp ht
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hbt
            exact ⟨b, hb, hbt⟩
      · have htf : bindings.any (fun b =>
            (r.into.getD no []).contains b || g.blocks[no].instrs.any (fun i => instrWrites i b)) = false :=
          Bool.eq_false_iff.mpr ht
        simp only [htf, Bool.not_false, ↓reduceIte] at hopt
        cases hopt
  · rintro ⟨hblk, hout, htouch_blk, hidx_lt, htouch_idx, hlater⟩
    refine ⟨blk, List.mem_range.mpr hblk, ?_⟩
    rw [getD_blocks g blk hblk]
    have hout_false : bindings.any (fun b => (r.out.getD blk []).contains b) = false := by
      cases h : bindings.any (fun b => (r.out.getD blk []).contains b) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨b, hb, hbin⟩ := List.any_eq_true.mp h
        exact hout b hb (by simpa using hbin)
    have htouch_true : bindings.any (fun b =>
        (r.into.getD blk []).contains b || g.blocks[blk].instrs.any (fun i => instrWrites i b)) = true := by
      obtain ⟨b, hb, hbt⟩ := htouch_blk
      refine List.any_eq_true.mpr ⟨b, hb, ?_⟩
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact hbt
    have hlast : lastTouchingIndex g.blocks[blk].instrs bindings = some idx := by
      unfold lastTouchingIndex
      exact (lastTouchingIndex_go_spec g.blocks[blk].instrs bindings 0 none idx).mpr
        (Or.inl ⟨Nat.zero_le _, by simpa [Nat.zero_add] using hidx_lt,
          by simpa [Nat.sub_zero] using htouch_idx,
          fun j hj1 hj2 b hb => by
            simpa [Nat.sub_zero] using hlater j hj1 (by simpa [Nat.zero_add] using hj2) b hb⟩)
    simp only [hout_false, Bool.false_eq_true, ↓reduceIte, htouch_true, Bool.not_true, hlast, Option.map_some]

/-! ## `leaves` soundness and counterexample witness -/

def neededOutsideStep (g : Graph) (reached : List BlockId) (fromReg : Nat)
    (worst : Option Nat) (no : Nat) : Option Nat :=
  let reg := (g.blocks.getD no default).region
  if !reached.contains no || outlives g fromReg reg then
    worst
  else
    match worst with
    | none => some reg
    | some w => if outlives g reg w then some reg else some w

theorem neededOutside_foldl_none (g : Graph) (reached : List BlockId) (fromReg : Nat)
    (idxs : List Nat) (init : Option Nat)
    (h : idxs.foldl (neededOutsideStep g reached fromReg) init = none) :
    init = none ∧ ∀ no ∈ idxs, reached.contains no = true →
      outlives g fromReg (g.blocks.getD no default).region = true := by
  induction idxs generalizing init with
  | nil => exact ⟨h, fun _ hmem => by cases hmem⟩
  | cons no rest ih =>
    simp only [List.foldl_cons] at h
    have ⟨hstep_none, hrest⟩ := ih _ h
    dsimp only [neededOutsideStep] at hstep_none
    generalize hreg_def : (g.blocks.getD no default).region = reg at hstep_none ⊢
    cases hneed : reached.contains no <;> cases hout : outlives g fromReg reg
    · simp only [hneed, hout, Bool.not_false, Bool.true_or, ite_true] at hstep_none
      exact ⟨hstep_none, fun m hm hmneed => by
        cases hm with
        | head => rw [hneed] at hmneed; cases hmneed
        | tail _ hm' => exact hrest m hm' hmneed⟩
    · simp only [hneed, hout, Bool.not_false, Bool.true_or, ite_true] at hstep_none
      exact ⟨hstep_none, fun m hm hmneed => by
        cases hm with
        | head => rw [hneed] at hmneed; cases hmneed
        | tail _ hm' => exact hrest m hm' hmneed⟩
    · simp only [hneed, hout, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at hstep_none
      cases init with
      | none => cases hstep_none
      | some w =>
        cases hcmp : outlives g reg w <;> simp only [hcmp, ↓reduceIte, Bool.false_eq_true] at hstep_none
        · cases hstep_none
        · cases hstep_none
    · simp only [hneed, hout, Bool.not_true, Bool.false_or, ite_true] at hstep_none
      exact ⟨hstep_none, fun m hm hmneed => by
        cases hm with
        | head => rw [hreg_def]; exact hout
        | tail _ hm' => exact hrest m hm' hmneed⟩

theorem neededOutside_foldl_some (g : Graph) (reached : List BlockId) (fromReg : Nat)
    (idxs : List Nat) (init : Option Nat) (toReg : Nat)
    (h : idxs.foldl (neededOutsideStep g reached fromReg) init = some toReg) :
    init = some toReg ∨
    ∃ useBlk ∈ idxs,
      (g.blocks.getD useBlk default).region = toReg ∧
      reached.contains useBlk = true ∧
      outlives g fromReg toReg = false := by
  induction idxs generalizing init with
  | nil => exact Or.inl h
  | cons no rest ih =>
    simp only [List.foldl_cons] at h
    cases ih _ h with
    | inr hex =>
      obtain ⟨useBlk, hmem, hreg, hneed, hout⟩ := hex
      exact Or.inr ⟨useBlk, List.mem_cons_of_mem _ hmem, hreg, hneed, hout⟩
    | inl hstep =>
      dsimp only [neededOutsideStep] at hstep
      generalize hreg_def : (g.blocks.getD no default).region = reg at hstep ⊢
      cases hneed : reached.contains no <;> cases hout : outlives g fromReg reg
      · simp only [hneed, hout, Bool.not_false, Bool.true_or, ite_true] at hstep
        exact Or.inl hstep
      · simp only [hneed, hout, Bool.not_false, Bool.true_or, ite_true] at hstep
        exact Or.inl hstep
      · simp only [hneed, hout, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at hstep
        cases init with
        | none =>
          simp only [Option.some.injEq] at hstep
          exact Or.inr ⟨no, List.mem_cons_self .., hreg_def.trans hstep, hneed, hstep ▸ hout⟩
        | some w =>
          cases hcmp : outlives g reg w <;> simp only [hcmp] at hstep
          · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            exact Or.inl hstep
          · simp only [↓reduceIte, Option.some.injEq] at hstep
            exact Or.inr ⟨no, List.mem_cons_self .., hreg_def.trans hstep, hneed, hstep ▸ hout⟩
      · simp only [hneed, hout, Bool.not_true, Bool.false_or, ite_true] at hstep
        exact Or.inl hstep

private theorem instrAt?_eq_getElem (xs : List SimpleInstr) (i : Nat) (hi : i < xs.length) :
    instrAt? xs i = some xs[i] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

/-- 12. If `leaves g r` is empty, every store's region outlives every region reached by that store. -/
theorem leaves_empty_sound (g : Graph) (r : Reach) (hl : leaves g r = [])
    (no : BlockId) (hno : no < g.blocks.size)
    (atIdx : Nat) (hat : atIdx < g.blocks[no].instrs.length)
    (b : BindingId) (hb : g.blocks[no].instrs[atIdx] = .store b)
    (useBlk : BlockId) (huse : useBlk < g.blocks.size)
    (hneed : storeReaches g r no atIdx b useBlk = true) :
    outlives g g.blocks[no].region g.blocks[useBlk].region = true := by
  have hnone : neededOutside g r no atIdx b g.blocks[no].region = none := by
    cases ho : neededOutside g r no atIdx b g.blocks[no].region with
    | none => rfl
    | some toReg =>
      exfalso
      have hmem : { binding := b, fromReg := g.blocks[no].region, toReg := toReg } ∈ leaves g r := by
        unfold leaves
        rw [List.mem_flatMap]
        refine ⟨no, List.mem_range.mpr hno, ?_⟩
        rw [getD_blocks g no hno]
        rw [List.mem_filterMap]
        refine ⟨atIdx, List.mem_range.mpr hat, ?_⟩
        rw [instrAt?_eq_getElem _ atIdx hat, hb]
        simp [ho]
      rw [hl] at hmem
      cases hmem
  have hall := (neededOutside_foldl_none g (storeReached g r no atIdx b) g.blocks[no].region
    (List.range g.blocks.size) none hnone).2
  have := hall useBlk (List.mem_range.mpr huse) hneed
  rw [getD_blocks g useBlk huse] at this
  exact this

/-- 13. Every entry in `leaves g r` witnesses a store and a reached block whose region is not outlived. -/
theorem leaves_witness_invalid (g : Graph) (r : Reach) (lv : Leave) (hlv : lv ∈ leaves g r) :
    ∃ (storeBlk storeAt useBlk : BlockId)
      (hs : storeBlk < g.blocks.size)
      (hat : storeAt < g.blocks[storeBlk].instrs.length)
      (hu : useBlk < g.blocks.size),
      g.blocks[storeBlk].instrs[storeAt] = SimpleInstr.store lv.binding ∧
      g.blocks[storeBlk].region = lv.fromReg ∧
      g.blocks[useBlk].region = lv.toReg ∧
      storeReaches g r storeBlk storeAt lv.binding useBlk = true ∧
      outlives g lv.fromReg lv.toReg = false := by
  unfold leaves at hlv
  rw [List.mem_flatMap] at hlv
  obtain ⟨storeBlk, hstore_range, hinstr_mem⟩ := hlv
  have hstore_lt : storeBlk < g.blocks.size := List.mem_range.mp hstore_range
  rw [getD_blocks g storeBlk hstore_lt] at hinstr_mem
  rw [List.mem_filterMap] at hinstr_mem
  obtain ⟨storeAt, hat_range, hopt⟩ := hinstr_mem
  have hat_lt : storeAt < g.blocks[storeBlk].instrs.length := List.mem_range.mp hat_range
  rw [instrAt?_eq_getElem _ storeAt hat_lt] at hopt
  cases hi : g.blocks[storeBlk].instrs[storeAt] with
  | load _ => rw [hi] at hopt; cases hopt
  | other => rw [hi] at hopt; cases hopt
  | store b =>
    rw [hi] at hopt
    cases ho : neededOutside g r storeBlk storeAt b g.blocks[storeBlk].region with
    | none => simp [ho] at hopt
    | some toReg =>
      simp only [ho, Option.map_some, Option.some.injEq] at hopt
      subst hopt
      have hsome := neededOutside_foldl_some g (storeReached g r storeBlk storeAt b)
        g.blocks[storeBlk].region (List.range g.blocks.size) none toReg ho
      cases hsome with
      | inl hfalse => cases hfalse
      | inr hex =>
        obtain ⟨useBlk, huse_range, huse_reg, hneed, hout⟩ := hex
        have huse_lt : useBlk < g.blocks.size := List.mem_range.mp huse_range
        rw [getD_blocks g useBlk huse_lt] at huse_reg
        exact ⟨storeBlk, storeAt, useBlk, hstore_lt, hat_lt, huse_lt,
          hi, rfl, huse_reg, hneed, hout⟩

private def escapeGraph : Graph := {
  blocks := #[
    { region := 1, succs := [1], instrs := [.store 0] },
    { region := 0, succs := [], instrs := [.load 0] }
  ],
  regions := #[none, some 0]
}

private theorem escapeGraph_facts :
    escapeGraph.blocks.map readsAndWrites = #[([], [0]), ([0], [])] := by
  apply Array.toList_inj.mp
  rw [Array.toList_map]
  simp [escapeGraph, readsAndWrites, insertAll, insertSorted]

private theorem escapeGraph_allBindings : allBindings escapeGraph = [0] := by
  unfold allBindings
  rw [← Array.foldl_toList]
  simp [escapeGraph, insertAll, insertSorted]

private theorem escapeGraph_pass (into out : Array (List Nat))
    (in0 in1 out0 out1 : List Nat)
    (hi0 : into = #[in0, in1]) (ho0 : out = #[out0, out1]) :
    reachablePass escapeGraph #[([], [0]), ([0], [])] 2 into out false =
      let after1 : List Nat := []
      let before1 : List Nat := [0]
      let ch1 := (after1 != out1) || (before1 != in1)
      let in1' := if ch1 then before1 else in1
      let out1' := if ch1 then after1 else out1
      let after0 := in1'
      let before0 := diffSorted after0 [0]
      let ch0 := (after0 != out0) || (before0 != in0)
      let in0' := if ch0 then before0 else in0
      let out0' := if ch0 then after0 else out0
      (#[in0', in1'], #[out0', out1'], ch0 || ch1) := by
  subst hi0; subst ho0
  have h1 : ∀ (a b : List Nat), (#[a, b] : Array (List Nat)).getD 1 [] = b := fun _ _ => rfl
  have h0 : ∀ (a b : List Nat), (#[a, b] : Array (List Nat)).getD 0 [] = a := fun _ _ => rfl
  have s1 : ∀ (a b v : List Nat), (#[a, b] : Array (List Nat)).setIfInBounds 1 v = #[a, v] :=
    fun _ _ _ => by simp [Array.setIfInBounds]
  have s0 : ∀ (a b v : List Nat), (#[a, b] : Array (List Nat)).setIfInBounds 0 v = #[v, b] :=
    fun _ _ _ => by simp [Array.setIfInBounds]
  rw [reachablePass_step_eq, show stepOut escapeGraph #[in0, in1] 1 = [] by
        unfold stepOut; simp [escapeGraph]]
  dsimp only
  rw [show stepIn #[([], [0]), ([0], [])] [] 1 = [0] by
        unfold stepIn; simp [diffSorted, unionSorted, insertSorted]]
  rw [h1, h1]
  by_cases hc1 : ((([] : List Nat) != out1) || (([0] : List Nat) != in1)) = true
  · simp only [hc1, ↓reduceIte, s1]
    rw [reachablePass_step_eq, show stepOut escapeGraph #[in0, [0]] 0 = [0] by
          unfold stepOut; simp [escapeGraph, unionSorted_nil_left]]
    dsimp only
    rw [show stepIn #[([], [0]), ([0], [])] [0] 0 = [] by
          unfold stepIn; simp [diffSorted, unionSorted_nil_left]]
    rw [h0, h0]
    by_cases hc0 : ((([0] : List Nat) != out0) || (([] : List Nat) != in0)) = true
    · simp only [hc0, ↓reduceIte, s0, reachablePass,
        show diffSorted [0] [0] = [] from by simp [diffSorted], Bool.or_true]
    · simp only [Bool.not_eq_true] at hc0
      simp only [hc0, Bool.false_eq_true, ↓reduceIte, reachablePass,
        show diffSorted [0] [0] = [] from by simp [diffSorted], Bool.or_true]
  · simp only [Bool.not_eq_true] at hc1
    simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    rw [reachablePass_step_eq, show stepOut escapeGraph #[in0, in1] 0 = in1 by
          unfold stepOut; simp [escapeGraph, unionSorted_nil_left]]
    dsimp only
    rw [show stepIn #[([], [0]), ([0], [])] in1 0 = diffSorted in1 [0] by
          unfold stepIn; simp [unionSorted_nil_left]]
    rw [h0, h0]
    by_cases hc0 : ((in1 != out0) || (diffSorted in1 [0] != in0)) = true
    · simp only [hc0, ↓reduceIte, s0]; rfl
    · simp only [Bool.not_eq_true] at hc0
      simp only [hc0, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem escapeGraph_reachable_eq :
    reachable escapeGraph = { into := #[[], [0]], out := #[[0], []], rounds := 2 } := by
  unfold reachable
  rw [escapeGraph_facts, escapeGraph_allBindings]
  have hsz : escapeGraph.blocks.size = 2 := rfl
  rw [hsz]
  change reachableLoop escapeGraph #[([], [0]), ([0], [])] 6 #[[], []] #[[], []] 0 = _
  unfold reachableLoop
  rw [hsz, escapeGraph_pass #[[], []] #[[], []] [] [] [] [] rfl rfl]
  simp only [show diffSorted [0] [0] = [] from by simp [diffSorted],
    bne_self_eq_false, Bool.or_false, Bool.or_true,
    show (([0] : List Nat) != []) = true from rfl, ↓reduceIte]
  unfold reachableLoop
  rw [hsz, escapeGraph_pass #[[], [0]] #[[0], []] [] [0] [0] [] rfl rfl]
  simp only [show diffSorted [0] [0] = [] from by simp [diffSorted],
    bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem escapeGraph_leaves_eq :
    leaves escapeGraph (reachable escapeGraph) = [{ binding := 0, fromReg := 1, toReg := 0 }] := by
  rw [escapeGraph_reachable_eq]
  decide

/-- 14. Concrete witness: storing a binding in an inner region and loading it in an outer region
    is reported by `leaves`. -/
theorem escaping_store_reported :
    ∃ (g : Graph),
      WellFormed g ∧
      { binding := 0, fromReg := 1, toReg := 0 } ∈ leaves g (reachable g) := by
  have hwf : WellFormed escapeGraph := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi s hs
      match i, hi with
      | 0, _ =>
        have hs1 : s = 1 := by simpa [escapeGraph] using hs
        rw [hs1]; decide
      | 1, _ => simp [escapeGraph] at hs
    · intro i hi
      match i, hi with
      | 0, _ => show 1 < 2; decide
      | 1, _ => show 0 < 2; decide
    · intro r hr p hp
      match r, hr with
      | 0, _ => simp [escapeGraph] at hp
      | 1, _ =>
        have hp0 : p = 0 := by simpa [escapeGraph] using hp.symm
        rw [hp0]
        decide
  have hmem : { binding := 0, fromReg := 1, toReg := 0 } ∈ leaves escapeGraph (reachable escapeGraph) := by
    rw [escapeGraph_leaves_eq]
    exact List.mem_cons_self ..
  exact ⟨escapeGraph, hwf, hmem⟩

end Formal.Graph
