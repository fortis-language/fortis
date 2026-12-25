import Formal.Spec.FreeingReg
import Formal.Proofs.Graph
import Formal.Proofs.Freeing
import Formal.Proofs.FreeingViews

/-!
Proofs for register-aware freeing (`Formal.FreeingReg`).
All theorems have 0 `sorryAx`, 0 `native_decide`, and do not use `omega`.
-/

namespace Formal.Proofs.FreeingReg

open Formal.Graph Formal.Freeing Formal.FreeingViews Formal.FreeingReg

/-! ## Constructive helper equivalences -/

private theorem natMem_iff_mem (x : Nat) (xs : List Nat) :
    natMem x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natMem]
  | cons y ys ih =>
    simp only [natMem, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private theorem anyIn_iff_exists (xs seen : List Nat) :
    anyIn xs seen = true ↔ ∃ r ∈ xs, r ∈ seen := by
  induction xs with
  | nil => simp [anyIn]
  | cons r rs ih =>
    simp only [anyIn, Bool.or_eq_true, natMem_iff_mem, ih, List.mem_cons]
    constructor
    · rintro (hr | ⟨r', hr', hmem⟩)
      · exact ⟨r, Or.inl rfl, hr⟩
      · exact ⟨r', Or.inr hr', hmem⟩
    · rintro ⟨r', (rfl | hr'), hmem⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨r', hr', hmem⟩

private theorem natAny_eq_any (p : Nat → Bool) (xs : List Nat) :
    natAny p xs = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [natAny, ih]

private theorem regTouches_eq_any (instr : RegInstr) (bs : List BindingId) :
    regTouches instr bs = bs.any (instrTouches instr.simple) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [regTouches, ih]

private theorem listGetOpt_eq_getElem? {α : Type} (xs : List α) (i : Nat) :
    listGetOpt xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

private theorem dropList_eq_drop {α : Type} (n : Nat) (xs : List α) :
    dropList n xs = xs.drop n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem getElem?_toList_eq_getElem? {α : Type} (arr : Array α) (i : Nat) :
    arr.toList[i]? = arr[i]? := by
  by_cases hi : i < arr.size
  · simp [hi]
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    simp [hi]

private theorem getRegBlock_eq_getD (rg : RegGraph) (i : Nat) :
    getRegBlock rg i = rg.blocks.getD i default := by
  unfold getRegBlock
  rw [listGetOpt_eq_getElem?, getElem?_toList_eq_getElem?]
  cases h : rg.blocks[i]? with
  | none => simp [Array.getD_eq_getD_getElem?, h]
  | some blk => simp [Array.getD_eq_getD_getElem?, h]

private theorem getReachInto_eq_getD (r : Reach) (i : Nat) :
    getReachInto r i = r.into.getD i [] := by
  unfold getReachInto
  rw [listGetOpt_eq_getElem?, getElem?_toList_eq_getElem?]
  cases h : r.into[i]? with
  | none => simp [Array.getD_eq_getD_getElem?, h]
  | some xs => simp [Array.getD_eq_getD_getElem?, h]

private theorem eraseInstrs_eq_map (xs : List RegInstr) :
    eraseInstrs xs = xs.map RegInstr.simple := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [eraseInstrs, ih]

private theorem eraseRegs_getD_instrs (rg : RegGraph) (blk : Nat) :
    ((eraseRegs rg).blocks.getD blk default).instrs =
      (rg.blocks.getD blk default).instrs.map RegInstr.simple := by
  unfold eraseRegs
  by_cases h : blk < rg.blocks.size
  · simp [Array.getD_eq_getD_getElem?, h, eraseRegsBlock, eraseInstrs_eq_map]
  · simp [Array.getD_eq_getD_getElem?, h]
    change ([] : List SimpleInstr) = List.map RegInstr.simple []
    rfl

private theorem eraseRegs_blocks_size (rg : RegGraph) :
    (eraseRegs rg).blocks.size = rg.blocks.size := by
  simp [eraseRegs]

private theorem mem_insertFreed {f point : Freed} {xs : List Freed} :
    f ∈ insertFreed point xs ↔ f = point ∨ f ∈ xs := by
  induction xs with
  | nil => simp [insertFreed]
  | cons next rest ih =>
    simp only [insertFreed]
    split
    · simp
    · simp [List.mem_cons, ih, or_left_comm]

private theorem mem_sort {f : Freed} {xs : List Freed} :
    f ∈ xs.foldr insertFreed [] ↔ f ∈ xs := by
  induction xs <;> simp_all [mem_insertFreed]

/-! ## `usedUntil` properties -/

private theorem sub_eq_sub_succ_add_one {a b : Nat} (h : a < b) :
    b - a = (b - (a + 1)) + 1 := by
  rw [Nat.sub_add_eq]
  have hpos : 1 ≤ b - a := by
    have : a + 1 ≤ b := Nat.succ_le_of_lt h
    exact Nat.sub_pos_of_lt h
  exact (Nat.sub_add_cancel hpos).symm

private theorem usedUntilStep_ge {seen : List RegId} {untilIdx idx : Nat}
    {instr : RegInstr} (h : untilIdx ≤ idx) :
    untilIdx ≤ (usedUntilStep seen untilIdx idx instr).2 := by
  unfold usedUntilStep
  split
  · cases instr.dest with
    | none => exact h
    | some _ => dsimp only; split <;> exact h
  · exact Nat.le_refl untilIdx

private theorem usedUntilStep_le_succ {seen : List RegId} {untilIdx idx : Nat}
    {instr : RegInstr} (h : untilIdx ≤ idx) :
    (usedUntilStep seen untilIdx idx instr).2 ≤ idx + 1 := by
  unfold usedUntilStep
  split
  · cases instr.dest with
    | none => exact Nat.le_succ idx
    | some _ => dsimp only; split <;> exact Nat.le_succ idx
  · exact Nat.le_trans h (Nat.le_succ idx)

private theorem usedUntilStep_seen_sub {seen : List RegId} {untilIdx idx : Nat}
    {instr : RegInstr} :
    ∀ r ∈ seen, r ∈ (usedUntilStep seen untilIdx idx instr).1 := by
  intro r hr
  unfold usedUntilStep
  split
  · cases instr.dest with
    | none => exact hr
    | some d' =>
      dsimp only
      split
      · exact List.mem_cons_of_mem d' hr
      · exact hr
  · exact hr

private theorem usedUntilStep_lt_end {seen : List RegId} {untilIdx idx endIdx : Nat}
    {instr : RegInstr} (hu : untilIdx < endIdx) (hi : idx < endIdx) :
    (usedUntilStep seen untilIdx idx instr).2 < endIdx := by
  unfold usedUntilStep
  split
  · cases instr.dest with
    | none => exact hi
    | some _ => dsimp only; split <;> exact hi
  · exact hu

private theorem usedUntilLoop_ge (endIdx idx : Nat) (rest : List RegInstr)
    (seen : List RegId) (untilIdx : Nat) (h : untilIdx ≤ idx) :
    untilIdx ≤ usedUntilLoop endIdx idx rest seen untilIdx := by
  induction rest generalizing idx seen untilIdx with
  | nil => exact Nat.le_refl untilIdx
  | cons instr tl ih =>
    unfold usedUntilLoop
    split
    · exact Nat.le_trans (usedUntilStep_ge h) (ih (idx + 1) _ _ (usedUntilStep_le_succ h))
    · exact Nat.le_refl untilIdx

private theorem usedUntilLoop_lt_end (endIdx idx : Nat) (rest : List RegInstr)
    (seen : List RegId) (untilIdx : Nat) (hu : untilIdx < endIdx) :
    usedUntilLoop endIdx idx rest seen untilIdx < endIdx := by
  induction rest generalizing idx seen untilIdx with
  | nil => exact hu
  | cons instr tl ih =>
    unfold usedUntilLoop
    split
    · rename_i hlt
      exact ih (idx + 1) _ _ (usedUntilStep_lt_end hu hlt)
    · exact hu

private theorem usedUntilLoop_ge_of_mem_use (endIdx idx target : Nat)
    (rest : List RegInstr) (seen : List RegId) (untilIdx : Nat)
    (useInstr : RegInstr)
    (hidx : idx ≤ target) (htarget : target < endIdx)
    (hget : rest[target - idx]? = some useInstr)
    (hseen : ∃ r ∈ seen, r ∈ useInstr.operands)
    (hu : untilIdx ≤ idx) :
    target ≤ usedUntilLoop endIdx idx rest seen untilIdx := by
  induction rest generalizing idx seen untilIdx with
  | nil => simp at hget
  | cons hd tl ih =>
    unfold usedUntilLoop
    have hlt : idx < endIdx := Nat.lt_of_le_of_lt hidx htarget
    rw [ite_eq_left hlt]
    by_cases heq : idx = target
    · subst heq
      have hhd : hd = useInstr := by
        simpa [Nat.sub_self] using hget
      subst hhd
      have hany : anyIn hd.operands seen = true := by
        obtain ⟨r, hrs, hro⟩ := hseen
        exact (anyIn_iff_exists hd.operands seen).mpr ⟨r, hro, hrs⟩
      have hstep : ∃ seen', usedUntilStep seen untilIdx idx hd = (seen', idx) := by
        unfold usedUntilStep
        rw [ite_eq_left hany]
        cases hd.dest with
        | none => exact ⟨seen, rfl⟩
        | some d' =>
          dsimp only
          split
          · exact ⟨d' :: seen, rfl⟩
          · exact ⟨seen, rfl⟩
      obtain ⟨seen', hst⟩ := hstep
      rw [hst]
      exact usedUntilLoop_ge endIdx (idx + 1) tl seen' idx (Nat.le_succ idx)
    · have hlt_t : idx < target := Nat.lt_of_le_of_ne hidx heq
      have hget' : tl[target - (idx + 1)]? = some useInstr := by
        rw [sub_eq_sub_succ_add_one hlt_t] at hget
        simpa using hget
      have hseen' : ∃ r ∈ (usedUntilStep seen untilIdx idx hd).1, r ∈ useInstr.operands := by
        obtain ⟨r, hrs, hro⟩ := hseen
        exact ⟨r, usedUntilStep_seen_sub r hrs, hro⟩
      exact ih (idx + 1) _ _ (Nat.succ_le_of_lt hlt_t) hget' hseen' (usedUntilStep_le_succ hu)

private theorem usedUntilLoop_ge_of_view_then_use (endIdx idx j k : Nat)
    (rest : List RegInstr) (seen : List RegId) (untilIdx : Nat)
    (viewInstr useInstr : RegInstr) (v : RegId)
    (hij : idx ≤ j) (hjk : j < k) (hk : k < endIdx)
    (hgetj : rest[j - idx]? = some viewInstr)
    (hdestj : viewInstr.dest = some v)
    (hopj : ∃ r ∈ seen, r ∈ viewInstr.operands)
    (hvsj : ∃ r ∈ seen, r ∈ viewInstr.viewSources)
    (hgetk : rest[k - idx]? = some useInstr)
    (husek : v ∈ useInstr.operands)
    (hu : untilIdx ≤ idx) :
    k ≤ usedUntilLoop endIdx idx rest seen untilIdx := by
  induction rest generalizing idx seen untilIdx with
  | nil => simp at hgetj
  | cons hd tl ih =>
    unfold usedUntilLoop
    have hlt : idx < endIdx := Nat.lt_of_le_of_lt hij (Nat.lt_trans hjk hk)
    rw [ite_eq_left hlt]
    by_cases heq : idx = j
    · subst heq
      have hhd : hd = viewInstr := by
        simpa [Nat.sub_self] using hgetj
      subst hhd
      have hanyOp : anyIn hd.operands seen = true := by
        obtain ⟨r, hrs, hro⟩ := hopj
        exact (anyIn_iff_exists hd.operands seen).mpr ⟨r, hro, hrs⟩
      have hanyVs : anyIn hd.viewSources seen = true := by
        obtain ⟨r, hrs, hrv⟩ := hvsj
        exact (anyIn_iff_exists hd.viewSources seen).mpr ⟨r, hrv, hrs⟩
      have hstep : usedUntilStep seen untilIdx idx hd = (v :: seen, idx) := by
        unfold usedUntilStep
        rw [ite_eq_left hanyOp, hdestj]
        dsimp only
        rw [ite_eq_left hanyVs]
      rw [hstep]
      have hgetk' : tl[k - (idx + 1)]? = some useInstr := by
        rw [sub_eq_sub_succ_add_one hjk] at hgetk
        simpa using hgetk
      exact usedUntilLoop_ge_of_mem_use endIdx (idx + 1) k tl (v :: seen) idx useInstr
        (Nat.succ_le_of_lt hjk) hk hgetk' ⟨v, List.mem_cons_self, husek⟩ (Nat.le_succ idx)
    · have hltj : idx < j := Nat.lt_of_le_of_ne hij heq
      have hltk : idx < k := Nat.lt_trans hltj hjk
      have hgetj' : tl[j - (idx + 1)]? = some viewInstr := by
        rw [sub_eq_sub_succ_add_one hltj] at hgetj
        simpa using hgetj
      have hgetk' : tl[k - (idx + 1)]? = some useInstr := by
        rw [sub_eq_sub_succ_add_one hltk] at hgetk
        simpa using hgetk
      have hopj' : ∃ r ∈ (usedUntilStep seen untilIdx idx hd).1, r ∈ viewInstr.operands := by
        obtain ⟨r, hrs, hro⟩ := hopj
        exact ⟨r, usedUntilStep_seen_sub r hrs, hro⟩
      have hvsj' : ∃ r ∈ (usedUntilStep seen untilIdx idx hd).1, r ∈ viewInstr.viewSources := by
        obtain ⟨r, hrs, hrv⟩ := hvsj
        exact ⟨r, usedUntilStep_seen_sub r hrs, hrv⟩
      exact ih (idx + 1) _ _ (Nat.succ_le_of_lt hltj) hgetj' hopj' hvsj' hgetk' (usedUntilStep_le_succ hu)

/-- 1. `usedUntil` never returns an index before `atIdx`. -/
theorem usedUntil_ge_at (instrs : List RegInstr) (atIdx endIdx : Nat) :
    atIdx ≤ usedUntil instrs atIdx endIdx := by
  unfold usedUntil
  cases listGetOpt instrs atIdx with
  | none => exact Nat.le_refl atIdx
  | some instr =>
    dsimp only
    cases instr.dest with
    | none => exact Nat.le_refl atIdx
    | some d =>
      exact usedUntilLoop_ge endIdx (atIdx + 1) (dropList (atIdx + 1) instrs) [d] atIdx
        (Nat.le_succ atIdx)

/-- 2. Whenever `atIdx < endIdx`, `usedUntil` stays strictly below `endIdx`. -/
theorem usedUntil_lt_end (instrs : List RegInstr) (atIdx endIdx : Nat)
    (h : atIdx < endIdx) :
    usedUntil instrs atIdx endIdx < endIdx := by
  unfold usedUntil
  cases listGetOpt instrs atIdx with
  | none => exact h
  | some instr =>
    dsimp only
    cases instr.dest with
    | none => exact h
    | some d =>
      exact usedUntilLoop_lt_end endIdx (atIdx + 1) (dropList (atIdx + 1) instrs) [d] atIdx h

/-- 3. An instruction without a destination register cannot extend `usedUntil`. -/
theorem usedUntil_no_dest (instrs : List RegInstr) (atIdx endIdx : Nat) (instr : RegInstr)
    (hget : listGetOpt instrs atIdx = some instr) (hdest : instr.dest = none) :
    usedUntil instrs atIdx endIdx = atIdx := by
  simp [usedUntil, hget, hdest]

/-- 4. Soundness against direct register reads: no use-after-free when a later
    instruction before `endIdx` reads `d = defInstr.dest`. -/
theorem usedUntil_respects_direct_use (instrs : List RegInstr) (atIdx idx endIdx : Nat)
    (defInstr useInstr : RegInstr) (d : RegId)
    (hdef : listGetOpt instrs atIdx = some defInstr)
    (hdest : defInstr.dest = some d)
    (hlt : atIdx < idx) (hend : idx < endIdx)
    (huse : listGetOpt instrs idx = some useInstr)
    (hread : d ∈ useInstr.operands) :
    idx ≤ usedUntil instrs atIdx endIdx := by
  unfold usedUntil
  rw [hdef]
  dsimp only
  rw [hdest, dropList_eq_drop]
  rw [listGetOpt_eq_getElem?] at huse
  have hget : (instrs.drop (atIdx + 1))[idx - (atIdx + 1)]? = some useInstr := by
    rw [List.getElem?_drop]
    have hadd : atIdx + 1 + (idx - (atIdx + 1)) = idx :=
      Nat.add_sub_cancel' (Nat.succ_le_of_lt hlt)
    rw [hadd]
    exact huse
  exact usedUntilLoop_ge_of_mem_use endIdx (atIdx + 1) idx (instrs.drop (atIdx + 1)) [d] atIdx
    useInstr (Nat.succ_le_of_lt hlt) hend hget ⟨d, List.mem_cons_self, hread⟩ (Nat.le_succ atIdx)

/-- 5. Soundness against derived view registers: if `viewInstr` at `j` derives
    `v` as a view from `d`, and `useInstr` at `k` reads `v`, then `k ≤ usedUntil`. -/
theorem usedUntil_respects_view_use (instrs : List RegInstr) (atIdx j k endIdx : Nat)
    (defInstr viewInstr useInstr : RegInstr) (d v : RegId)
    (hdef : listGetOpt instrs atIdx = some defInstr)
    (hdest : defInstr.dest = some d)
    (h1 : atIdx < j) (h2 : j < k) (h3 : k < endIdx)
    (hview : listGetOpt instrs j = some viewInstr)
    (hvdest : viewInstr.dest = some v)
    (hvop : d ∈ viewInstr.operands)
    (hvsrc : d ∈ viewInstr.viewSources)
    (huse : listGetOpt instrs k = some useInstr)
    (hread : v ∈ useInstr.operands) :
    k ≤ usedUntil instrs atIdx endIdx := by
  unfold usedUntil
  rw [hdef]
  dsimp only
  rw [hdest, dropList_eq_drop]
  rw [listGetOpt_eq_getElem?] at hview huse
  have hgetj : (instrs.drop (atIdx + 1))[j - (atIdx + 1)]? = some viewInstr := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.succ_le_of_lt h1)]
    exact hview
  have hgetk : (instrs.drop (atIdx + 1))[k - (atIdx + 1)]? = some useInstr := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' (Nat.succ_le_of_lt (Nat.lt_trans h1 h2))]
    exact huse
  exact usedUntilLoop_ge_of_view_then_use endIdx (atIdx + 1) j k (instrs.drop (atIdx + 1))
    [d] atIdx viewInstr useInstr v
    (Nat.succ_le_of_lt h1) h2 h3 hgetj hvdest
    ⟨d, List.mem_cons_self, hvop⟩
    ⟨d, List.mem_cons_self, hvsrc⟩
    hgetk hread (Nat.le_succ atIdx)

/-! ## `neededUntil` properties -/

private theorem neededUntilGo_ge_best (instrs : List RegInstr) (fromIdx last endIdx : Nat)
    (allBindings : List BindingId) (idx : Nat) (rest : List RegInstr) (best : Nat) :
    best ≤ neededUntilGo instrs fromIdx last endIdx allBindings idx rest best := by
  induction rest generalizing idx best with
  | nil => exact Nat.le_refl best
  | cons instr tl ih =>
    unfold neededUntilGo
    split
    · split
      · exact Nat.le_trans (Nat.le_max_left _ _) (ih (idx + 1) _)
      · exact ih (idx + 1) best
    · exact Nat.le_refl best

private theorem neededUntilGo_lt_end (instrs : List RegInstr) (fromIdx last endIdx : Nat)
    (allBindings : List BindingId) (idx : Nat) (rest : List RegInstr) (best : Nat)
    (hlast : last < endIdx) (hbest : best < endIdx) :
    neededUntilGo instrs fromIdx last endIdx allBindings idx rest best < endIdx := by
  induction rest generalizing idx best with
  | nil => exact hbest
  | cons instr tl ih =>
    unfold neededUntilGo
    split
    · rename_i hle
      split
      · apply ih (idx + 1)
        exact Nat.max_lt.mpr ⟨hbest, usedUntil_lt_end instrs idx endIdx (Nat.lt_of_le_of_lt hle hlast)⟩
      · exact ih (idx + 1) best hbest
    · exact hbest

private theorem neededUntilGo_no_dests_eq_best (instrs : List RegInstr)
    (fromIdx last endIdx : Nat) (allBindings : List BindingId)
    (idx : Nat) (rest : List RegInstr) (best : Nat)
    (hnodest : ∀ i ∈ instrs, i.dest = none)
    (hrest : ∀ i ∈ rest, i.dest = none)
    (hlast : last ≤ best) :
    neededUntilGo instrs fromIdx last endIdx allBindings idx rest best = best := by
  induction rest generalizing idx best with
  | nil => rfl
  | cons instr tl ih =>
    unfold neededUntilGo
    split
    · rename_i hle
      have htl : ∀ i ∈ tl, i.dest = none := fun i hi => hrest i (List.mem_cons_of_mem _ hi)
      split
      · have hu : usedUntil instrs idx endIdx = idx := by
          cases hg : listGetOpt instrs idx with
          | none => simp [usedUntil, hg]
          | some i0 =>
            have hmem : i0 ∈ instrs := List.mem_of_getElem? (by rwa [← listGetOpt_eq_getElem?])
            exact usedUntil_no_dest instrs idx endIdx i0 hg (hnodest i0 hmem)
        dsimp only
        rw [hu, show best.max idx = best from Nat.max_eq_left (Nat.le_trans hle hlast)]
        exact ih (idx + 1) best htl hlast
      · exact ih (idx + 1) best htl hlast
    · rfl

private theorem neededUntilGo_ge_touch (instrs : List RegInstr)
    (fromIdx last endIdx target : Nat) (allBindings : List BindingId)
    (idx : Nat) (rest : List RegInstr) (best : Nat) (instr : RegInstr)
    (hfrom : fromIdx ≤ target) (hidx : idx ≤ target) (hlast : target ≤ last)
    (hget : rest[target - idx]? = some instr)
    (htouch : regTouches instr allBindings = true) :
    usedUntil instrs target endIdx ≤
      neededUntilGo instrs fromIdx last endIdx allBindings idx rest best := by
  induction rest generalizing idx best with
  | nil => simp at hget
  | cons hd tl ih =>
    unfold neededUntilGo
    have hle : idx ≤ last := Nat.le_trans hidx hlast
    rw [ite_eq_left hle]
    by_cases heq : idx = target
    · subst heq
      have hhd : hd = instr := by
        simpa [Nat.sub_self] using hget
      subst hhd
      have hcond : (fromIdx ≤ idx && regTouches hd allBindings) = true := by
        simp [hfrom, htouch]
      rw [ite_eq_left hcond]
      exact Nat.le_trans (Nat.le_max_right best _) (neededUntilGo_ge_best _ _ _ _ _ _ _ _)
    · have hlt : idx < target := Nat.lt_of_le_of_ne hidx heq
      have hget' : tl[target - (idx + 1)]? = some instr := by
        rw [sub_eq_sub_succ_add_one hlt] at hget
        simpa using hget
      exact ih (idx + 1) _ (Nat.succ_le_of_lt hlt) hget'

/-- 6. `neededUntil` is always at least `last`. -/
theorem neededUntil_ge_last (instrs : List RegInstr) (last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId) :
    last ≤ neededUntil instrs last endIdx owner allBindings := by
  unfold neededUntil
  exact neededUntilGo_ge_best _ _ _ _ _ _ _ _

/-- 7. Whenever `last < endIdx`, `neededUntil` stays strictly below `endIdx`. -/
theorem neededUntil_lt_end (instrs : List RegInstr) (last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId) (h : last < endIdx) :
    neededUntil instrs last endIdx owner allBindings < endIdx := by
  unfold neededUntil
  exact neededUntilGo_lt_end _ _ _ _ _ _ _ _ h h

/-- 8. If no instruction in the block has a destination register, `neededUntil`
    collapses to `last`. -/
theorem neededUntil_no_dests_eq_last (instrs : List RegInstr) (last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId)
    (hnodest : ∀ i ∈ instrs, i.dest = none) :
    neededUntil instrs last endIdx owner allBindings = last := by
  unfold neededUntil
  exact neededUntilGo_no_dests_eq_best instrs _ last endIdx allBindings 0 instrs last
    hnodest hnodest (Nat.le_refl last)

/-- 9. Every touching instruction in `[lastWriteBefore, last]` has its `usedUntil`
    bounded by `neededUntil`. -/
theorem usedUntil_le_neededUntil (instrs : List RegInstr) (atIdx last endIdx : Nat)
    (owner : BindingId) (allBindings : List BindingId) (instr : RegInstr)
    (hfrom : lastWriteBefore instrs last owner ≤ atIdx)
    (hlast : atIdx ≤ last)
    (hget : listGetOpt instrs atIdx = some instr)
    (htouch : regTouches instr allBindings = true) :
    usedUntil instrs atIdx endIdx ≤ neededUntil instrs last endIdx owner allBindings := by
  unfold neededUntil
  rw [listGetOpt_eq_getElem?] at hget
  exact neededUntilGo_ge_touch instrs _ last endIdx atIdx allBindings 0 instrs last instr
    hfrom (Nat.zero_le atIdx) hlast (by simpa using hget) htouch

/-! ## Origin lemmas for `freeingReg` -/

private theorem overwriteBlockReg_origin {g : Graph} {allInstrs : List RegInstr}
    {owner : BindingId} {allBindings : List BindingId} {givenPts : List (BlockId × Nat)}
    {blk start : Nat} {owned : Bool} {seen : Option Nat}
    {rest : List RegInstr} {f : Freed}
    (hseen : ∀ last, seen = some last → last < start)
    (hf : f ∈ overwriteBlockReg g allInstrs owner allBindings givenPts blk start owned seen rest) :
    ∃ last atStore u, f = ⟨owner, .after blk u⟩ ∧
      last ≤ u ∧ u < atStore ∧
      (∀ offset, atStore = start + offset →
        (rest.drop offset).head? = some (rest.getD offset default) ∧
        instrWrites (rest.getD offset default).simple owner = true) ∧
      (∃ offset, atStore = start + offset ∧
        ((rest.map RegInstr.simple).drop offset).head? = some (.store owner)) ∧
      givesBinding g givenPts blk last owner = false := by
  induction rest generalizing start owned seen with
  | nil => simp [overwriteBlockReg] at hf
  | cons instr tl ih =>
    have step {nextOwned : Bool} {nextSeen : Option Nat}
        (hnext : ∀ last, nextSeen = some last → last < start + 1)
        (hmem : f ∈ overwriteBlockReg g allInstrs owner allBindings givenPts blk
          (start + 1) nextOwned nextSeen tl) :
        ∃ last atStore u, f = ⟨owner, .after blk u⟩ ∧
          last ≤ u ∧ u < atStore ∧
          (∀ offset, atStore = start + offset →
            ((instr :: tl).drop offset).head? = some ((instr :: tl).getD offset default) ∧
            instrWrites ((instr :: tl).getD offset default).simple owner = true) ∧
          (∃ offset, atStore = start + offset ∧
            (((instr :: tl).map RegInstr.simple).drop offset).head? = some (.store owner)) ∧
          givesBinding g givenPts blk last owner = false := by
      obtain ⟨last, atStore, u, heq, hlu, hua, hwt, ⟨off, hoff, hst⟩, hgiven⟩ := ih hnext hmem
      have hoff' : atStore = start + (off + 1) := by
        rw [hoff, ← Nat.add_assoc, Nat.add_right_comm start off 1]
      refine ⟨last, atStore, u, heq, hlu, hua, ?_, ⟨off + 1, hoff', hst⟩, hgiven⟩
      intro offset ho
      have heqo : offset = off + 1 := by
        have h1 : start + offset = start + (off + 1) := by rw [← ho, hoff']
        exact Nat.add_left_cancel h1
      subst heqo
      exact hwt off hoff
    have current : ∀ last, some start = some last → last < start + 1 := by
      intro last h
      cases h
      exact Nat.lt_succ_self start
    by_cases hw : instrWrites instr.simple owner = true
    · have hstore : instr.simple = .store owner := by
        cases h : instr.simple <;> simp_all [instrWrites]
      rw [overwriteBlockReg.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_left hw] at hf
      cases seen with
      | none => exact step current hf
      | some last =>
        by_cases hemit : (owned && !(givesBinding g givenPts blk last owner)) = true
        · simp only [ite_eq_left hemit, List.mem_cons] at hf
          rcases hf with heq | htail
          · refine ⟨last, start, neededUntil allInstrs last start owner allBindings,
              heq,
              neededUntil_ge_last allInstrs last start owner allBindings,
              neededUntil_lt_end allInstrs last start owner allBindings (hseen last rfl),
              ?_,
              ⟨0, (Nat.add_zero start).symm, by simp [hstore]⟩,
              by simpa using (Bool.and_eq_true_iff.mp hemit).2⟩
            intro offset ho
            have h0 : offset = 0 := Nat.add_left_cancel (n := start) (by simpa using ho.symm)
            subst h0
            simp [hw]
          · exact step current htail
        · exact step current (by simpa only [ite_eq_right hemit] using hf)
    · rw [overwriteBlockReg.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_right hw] at hf
      by_cases ht : (owned && regTouches instr allBindings) = true
      · exact step current (by simpa only [ite_eq_left ht] using hf)
      · apply step (fun last h => Nat.lt_succ_of_lt (hseen last h))
        simpa only [ite_eq_right ht] using hf

private theorem overwrittenReg_origin {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ overwrittenReg rg r vm owner givenPts) :
    ∃ blk last atStore u, f = ⟨owner, .after blk u⟩ ∧
      last ≤ u ∧ u < atStore ∧
      (((eraseRegs rg).blocks.getD blk default).instrs.drop atStore).head? = some (.store owner) ∧
      givesBinding (eraseRegs rg) givenPts blk last owner = false := by
  obtain ⟨blk, _, hblk⟩ := List.mem_flatMap.mp h
  obtain ⟨last, atStore, u, heq, hlu, hua, _, ⟨off, hoff, hst⟩, hgiven⟩ :=
    overwriteBlockReg_origin (by simp) hblk
  have hzero : off = atStore := by simpa using hoff.symm
  subst hzero
  rw [getRegBlock_eq_getD] at hst
  rw [← eraseRegs_getD_instrs] at hst
  exact ⟨blk, last, off, u, heq, hlu, hua, hst, hgiven⟩

private theorem lastNeededFreeingReg_origin {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ lastNeededFreeingReg rg r vm owner givenPts) :
    ∃ blk idx u, f = ⟨owner, .after blk u⟩ ∧
      (blk, idx) ∈ lastNeeded (eraseRegs rg) r (allBindingsWithViews vm owner) ∧
      givesBinding (eraseRegs rg) givenPts blk idx owner = false ∧
      u = neededUntil (getRegBlock rg blk).instrs idx (getRegBlock rg blk).instrs.length
        owner (allBindingsWithViews vm owner) := by
  obtain ⟨⟨blk, idx⟩, hlast, hf⟩ := List.mem_filterMap.mp h
  by_cases hgiven : givesBinding (eraseRegs rg) givenPts blk idx owner = true
  · simp [hgiven] at hf
  · simp only [hgiven, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf
    exact ⟨blk, idx, _, hf.symm, hlast, Bool.eq_false_iff.mpr hgiven, rfl⟩

private theorem edgeFreeingWithViews_origin {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ edgeFreeingWithViews g r vm owner givenPts) :
    ∃ fromBlk toBlk gone, f = ⟨owner, .onEdge fromBlk toBlk⟩ ∧
      (toBlk, gone) ∈ endsOnEdge g r fromBlk ∧
      (∃ b ∈ allBindingsWithViews vm owner, b ∈ gone) ∧
      (∀ b ∈ allBindingsWithViews vm owner, b ∉ r.into.getD toBlk []) := by
  obtain ⟨fromBlk, _, hf⟩ := List.mem_flatMap.mp h
  dsimp only at hf
  split at hf
  · simp at hf
  · obtain ⟨⟨toBlk, gone⟩, hedge, hpoint⟩ := List.mem_filterMap.mp hf
    dsimp only at hpoint
    split at hpoint
    · rename_i hkeep
      have ⟨hgoneB, hnotLive⟩ := Bool.and_eq_true_iff.mp hkeep
      refine ⟨fromBlk, toBlk, gone, (Option.some.inj hpoint).symm, hedge, ?_, ?_⟩
      · obtain ⟨b, hb, hmem⟩ := List.any_eq_true.mp hgoneB
        exact ⟨b, hb, List.contains_iff_mem.mp hmem⟩
      · intro b hb hlive
        have htrue :
            (allBindingsWithViews vm owner).any (fun x => (r.into.getD toBlk []).contains x) = true :=
          List.any_eq_true.mpr ⟨b, hb, List.contains_iff_mem.mpr hlive⟩
        rw [htrue] at hnotLive
        simp at hnotLive
    · contradiction

private theorem endsOnEdge_origin {g : Graph} {r : Reach} {fromBlk toBlk : BlockId}
    {gone : List BindingId} (h : (toBlk, gone) ∈ endsOnEdge g r fromBlk) :
    toBlk ∈ (g.blocks.getD fromBlk default).succs ∧
      gone = diffSorted (r.out.getD fromBlk []) (r.into.getD toBlk []) := by
  unfold endsOnEdge at h
  cases hb : g.blocks[fromBlk]? with
  | none => simp [hb] at h
  | some blk =>
    rw [hb] at h
    obtain ⟨target, hsucc, hpoint⟩ := List.mem_filterMap.mp h
    dsimp only at hpoint
    split at hpoint
    · contradiction
    · cases Option.some.inj hpoint
      exact ⟨by simpa [← Array.getD_getElem?, hb] using hsucc, rfl⟩

private theorem mem_freeingReg_touched {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (ht : untouchedWithViews (eraseRegs rg) r vm owner = false) :
    f ∈ freeingReg rg r vm owner givenPts ↔
      (f ∈ overwrittenReg rg r vm owner givenPts ∨
       f ∈ lastNeededFreeingReg rg r vm owner givenPts) ∨
      f ∈ edgeFreeingWithViews (eraseRegs rg) r vm owner givenPts := by
  simp only [freeingReg, ht, Bool.false_eq_true, ↓reduceIte, mem_sort, List.mem_append]

/-! ## Core `freeingReg` theorems -/

/-- 10. When `owner` and all its views are untouched, freeing occurs only at entry. -/
theorem freeingReg_untouched_only_entry {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)}
    (h : untouchedWithViews (eraseRegs rg) r vm owner = true) :
    freeingReg rg r vm owner givenPts = [⟨owner, .entry⟩] := by
  simp [freeingReg, h]

/-- 11. Entry release occurs if and only if neither `owner` nor any view is touched. -/
theorem freeingReg_entry_iff_untouched {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} :
    ⟨owner, .entry⟩ ∈ freeingReg rg r vm owner givenPts ↔
      untouchedWithViews (eraseRegs rg) r vm owner = true := by
  cases ht : untouchedWithViews (eraseRegs rg) r vm owner with
  | true => simp [freeingReg_untouched_only_entry ht]
  | false =>
    rw [mem_freeingReg_touched ht]
    constructor
    · rintro ((hw | hl) | he)
      · obtain ⟨_, _, _, _, heq, _⟩ := overwrittenReg_origin hw
        cases heq
      · obtain ⟨_, _, _, heq, _⟩ := lastNeededFreeingReg_origin hl
        cases heq
      · obtain ⟨_, _, _, heq, _⟩ := edgeFreeingWithViews_origin he
        cases heq
    · intro hfalse
      contradiction

/-- 12. Every emitted release targets `owner` itself, never a view binding. -/
theorem freeingReg_all_same_binding {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ freeingReg rg r vm owner givenPts) :
    f.binding = owner := by
  cases ht : untouchedWithViews (eraseRegs rg) r vm owner with
  | true =>
    rw [freeingReg_untouched_only_entry ht, List.mem_singleton] at h
    cases h
    rfl
  | false =>
    rcases (mem_freeingReg_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, _, rfl, _⟩ := overwrittenReg_origin hw
      rfl
    · obtain ⟨_, _, _, rfl, _⟩ := lastNeededFreeingReg_origin hl
      rfl
    · obtain ⟨_, _, _, rfl, _⟩ := edgeFreeingWithViews_origin he
      rfl

/-- 13. A non-overwrite block-end release never fires while `owner` or any view
    remains live-out at `blk`. -/
theorem freeingReg_never_while_view_live {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {blk u : Nat}
    (h : ⟨owner, .after blk u⟩ ∈ freeingReg rg r vm owner givenPts)
    (hnot : ⟨owner, .after blk u⟩ ∉ overwrittenReg rg r vm owner givenPts) :
    ∀ b ∈ allBindingsWithViews vm owner, b ∉ r.out.getD blk [] := by
  cases ht : untouchedWithViews (eraseRegs rg) r vm owner with
  | true => simp [freeingReg_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingReg_touched ht).mp h with (hw | hl) | he
    · exact (hnot hw).elim
    · obtain ⟨_, idx, _, heq, hlast, _, _⟩ := lastNeededFreeingReg_origin hl
      cases heq
      obtain ⟨no, _, hp⟩ := List.mem_filterMap.mp hlast
      dsimp only at hp
      split at hp
      · contradiction
      · rename_i hout
        split at hp
        · contradiction
        · cases hh : lastTouchingIndex ((eraseRegs rg).blocks.getD no default).instrs
              (allBindingsWithViews vm owner) with
          | none => rw [hh] at hp; contradiction
          | some index =>
            simp only [hh, Option.map_some] at hp
            cases Option.some.inj hp
            intro b hb hlive
            have htrue :
                (allBindingsWithViews vm owner).any (fun x => (r.out.getD blk []).contains x) = true :=
              List.any_eq_true.mpr ⟨b, hb, List.contains_iff_mem.mpr hlive⟩
            exact hout htrue
    · obtain ⟨_, _, _, heq, _⟩ := edgeFreeingWithViews_origin he
      cases heq

/-- 14. An edge release fires only when `owner` or a view is live-out at `fromBlk`
    and neither `owner` nor any view is live-in at `toBlk`. -/
theorem freeingReg_onEdge_dead_owner_and_views {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {fromBlk toBlk : BlockId}
    (h : ⟨owner, .onEdge fromBlk toBlk⟩ ∈ freeingReg rg r vm owner givenPts) :
    (∃ b ∈ allBindingsWithViews vm owner, b ∈ r.out.getD fromBlk []) ∧
    (∀ b ∈ allBindingsWithViews vm owner, b ∉ r.into.getD toBlk []) := by
  cases ht : untouchedWithViews (eraseRegs rg) r vm owner with
  | true => simp [freeingReg_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingReg_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, _, heq, _⟩ := overwrittenReg_origin hw
      cases heq
    · obtain ⟨_, _, _, heq, _⟩ := lastNeededFreeingReg_origin hl
      cases heq
    · obtain ⟨_, _, gone, heq, hedge, ⟨b, hb, hgone⟩, hdead⟩ := edgeFreeingWithViews_origin he
      cases heq
      rw [(endsOnEdge_origin hedge).2] at hgone
      have hliveOut : b ∈ r.out.getD fromBlk [] :=
        (List.mem_filter.mp hgone).1
      exact ⟨⟨b, hb, hliveOut⟩, hdead⟩

/-- 15. Every edge release corresponds to an actual CFG successor edge. -/
theorem freeingReg_onEdge_succ_exists {rg : RegGraph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {fromBlk toBlk : BlockId}
    (h : ⟨owner, .onEdge fromBlk toBlk⟩ ∈ freeingReg rg r vm owner givenPts) :
    toBlk ∈ ((eraseRegs rg).blocks.getD fromBlk default).succs := by
  cases ht : untouchedWithViews (eraseRegs rg) r vm owner with
  | true => simp [freeingReg_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingReg_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, _, heq, _⟩ := overwrittenReg_origin hw
      cases heq
    · obtain ⟨_, _, _, heq, _⟩ := lastNeededFreeingReg_origin hl
      cases heq
    · obtain ⟨_, _, _, heq, hedge, _⟩ := edgeFreeingWithViews_origin he
      cases heq
      exact (endsOnEdge_origin hedge).1

/-- 16. Every overwrite release in `overwrittenReg` lands at `u` with `last ≤ u < atStore`,
    strictly preceding the overwriting store instruction at `atStore`. -/
theorem freeingReg_overwritten_strictly_precedes_store {rg : RegGraph} {r : Reach}
    {vm : ViewMap} {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ overwrittenReg rg r vm owner givenPts) :
    ∃ blk last atStore u, f = ⟨owner, .after blk u⟩ ∧
      last ≤ u ∧ u < atStore ∧
      (((eraseRegs rg).blocks.getD blk default).instrs.drop atStore).head? = some (.store owner) ∧
      givesBinding (eraseRegs rg) givenPts blk last owner = false :=
  overwrittenReg_origin h

/-! ## Exact reduction when no instruction defines a register -/

private theorem overwriteBlockReg_no_dests_eq (g : Graph) (allInstrs : List RegInstr)
    (owner : BindingId) (allBindings : List BindingId) (givenPts : List (BlockId × Nat))
    (blk idx : Nat) (owned : Bool) (seen : Option Nat) (rest : List RegInstr)
    (hnodest : ∀ i ∈ allInstrs, i.dest = none) :
    overwriteBlockReg g allInstrs owner allBindings givenPts blk idx owned seen rest =
      overwriteBlockWithViews g owner allBindings givenPts blk idx owned seen
        (rest.map RegInstr.simple) := by
  induction rest generalizing idx owned seen with
  | nil => rfl
  | cons instr tl ih =>
    simp only [overwriteBlockReg, overwriteBlockWithViews, List.map_cons,
      regTouches_eq_any]
    split
    · rw [ih]
      cases seen with
      | none => rfl
      | some last =>
        dsimp only
        split
        · rw [neededUntil_no_dests_eq_last allInstrs last idx owner allBindings hnodest]
        · rfl
    · split
      · exact ih _ _ _
      · exact ih _ _ _

private theorem mem_getRegBlock_instrs_of_all {rg : RegGraph}
    (hnodest : ∀ blk ∈ rg.blocks.toList, ∀ i ∈ blk.instrs, i.dest = none)
    (blk : Nat) :
    ∀ i ∈ (getRegBlock rg blk).instrs, i.dest = none := by
  rw [getRegBlock_eq_getD]
  by_cases h : blk < rg.blocks.size
  · have hmem : rg.blocks[blk] ∈ rg.blocks.toList := by
      simp
    have hget : rg.blocks.getD blk default = rg.blocks[blk] := by
      simp [Array.getD_eq_getD_getElem?, h]
    rw [hget]
    exact hnodest rg.blocks[blk] hmem
  · have hget : rg.blocks.getD blk default = default := by
      simp [Array.getD_eq_getD_getElem?, h]
    rw [hget]
    intro i hi
    exact nomatch hi

/-- 17. When no instruction in `rg` writes a register destination (`dest = none`),
    `freeingReg` agrees identically with `freeingWithViews (eraseRegs rg)`. -/
theorem freeingReg_no_regs_eq_freeingViews (rg : RegGraph) (r : Reach) (vm : ViewMap)
    (owner : BindingId) (givenPts : List (BlockId × Nat))
    (hnodest : ∀ blk ∈ rg.blocks.toList, ∀ i ∈ blk.instrs, i.dest = none) :
    freeingReg rg r vm owner givenPts =
      freeingWithViews (eraseRegs rg) r vm owner givenPts := by
  have hov : overwrittenReg rg r vm owner givenPts =
      overwrittenWithViews (eraseRegs rg) r vm owner givenPts := by
    unfold overwrittenReg overwrittenWithViews
    rw [eraseRegs_blocks_size]
    dsimp only
    apply congrArg (fun f => List.flatMap f (List.range rg.blocks.size))
    funext blk
    rw [getRegBlock_eq_getD, getReachInto_eq_getD, natAny_eq_any]
    have hmem : ∀ b xs, natMem b xs = xs.contains b := by
      intro b xs
      cases hm : natMem b xs with
      | true =>
        exact (List.contains_iff_mem.mpr ((natMem_iff_mem b xs).mp hm)).symm
      | false =>
        cases hc : xs.contains b with
        | false => rfl
        | true =>
          have : natMem b xs = true := (natMem_iff_mem b xs).mpr (List.contains_iff_mem.mp hc)
          rw [hm] at this
          contradiction
    have hfun : (fun b => natMem b (r.into.getD blk [])) =
        (fun b => (r.into.getD blk []).contains b) := funext fun b => hmem b _
    rw [hfun, eraseRegs_getD_instrs]
    have hnd : ∀ i ∈ (rg.blocks.getD blk default).instrs, i.dest = none := by
      rw [← getRegBlock_eq_getD]
      exact mem_getRegBlock_instrs_of_all hnodest blk
    exact overwriteBlockReg_no_dests_eq (eraseRegs rg) (rg.blocks.getD blk default).instrs
      owner (allBindingsWithViews vm owner) givenPts blk 0
      ((allBindingsWithViews vm owner).any fun b => (r.into.getD blk []).contains b)
      none (rg.blocks.getD blk default).instrs hnd
  have hln : lastNeededFreeingReg rg r vm owner givenPts =
      lastNeededFreeingWithViews (eraseRegs rg) r vm owner givenPts := by
    unfold lastNeededFreeingReg lastNeededFreeingWithViews
    dsimp only
    apply congrArg (fun f => List.filterMap f (lastNeeded (eraseRegs rg) r (allBindingsWithViews vm owner)))
    funext pair
    cases pair with
    | mk blk idx =>
      dsimp only
      split
      · rfl
      · rw [neededUntil_no_dests_eq_last _ idx _ owner _ (mem_getRegBlock_instrs_of_all hnodest blk)]
  unfold freeingReg freeingWithViews
  rw [hov, hln]

/-! ## Concrete witnesses -/

/-- Witness matching `list_basics.ft`:
    instr 0: `r0 := load 0`
    instr 1: `r1 := call(r0)` (reads `r0`, not a view)
    Without register tracking, release is placed at `after 0 0` (use-after-free!).
    With register tracking, `freeingReg` delays release to `after 0 1`. -/
def listBasicsWitnessGraph : RegGraph :=
  { blocks := #[{
      region := 0
      succs := []
      instrs := [
        { simple := .load 0, dest := some 0, operands := [], viewSources := [] },
        { simple := .other,  dest := some 1, operands := [0], viewSources := [] }
      ]
    }]
    regions := #[none] }

/-- Witness for derived view register chain (`Load -> Field view -> Call`):
    instr 0: `r0 := load 0`
    instr 1: `r1 := field(r0)` (`operands = [0]`, `viewSources = [0]`)
    instr 2: `r2 := call(r1)` (`operands = [1]`, `viewSources = []`) -/
def viewChainWitnessGraph : RegGraph :=
  { blocks := #[{
      region := 0
      succs := []
      instrs := [
        { simple := .load 0, dest := some 0, operands := [], viewSources := [] },
        { simple := .other,  dest := some 1, operands := [0], viewSources := [0] },
        { simple := .other,  dest := some 2, operands := [1], viewSources := [] }
      ]
    }]
    regions := #[none] }

/-- Negative control: same shape as `viewChainWitnessGraph`, except instr 1 has
    `viewSources = []` (does not inherit a view from `r0`). Reading `r1` at instr 2
    must NOT delay freeing beyond instr 1. -/
def nonViewChainWitnessGraph : RegGraph :=
  { blocks := #[{
      region := 0
      succs := []
      instrs := [
        { simple := .load 0, dest := some 0, operands := [], viewSources := [] },
        { simple := .other,  dest := some 1, operands := [0], viewSources := [] },
        { simple := .other,  dest := some 2, operands := [1], viewSources := [] }
      ]
    }]
    regions := #[none] }

/-- Overwrite witness:
    instr 0: `r0 := load 0`
    instr 1: `r1 := call(r0)`
    instr 2: `store 0` (overwrites binding 0)
    instr 3: `r2 := load 0`
    The overwritten value frees at `after 0 1` (delayed past `call(r0)`, strictly before `store 0` at 2),
    and the new value frees at `after 0 3`. -/
def overwriteRegWitnessGraph : RegGraph :=
  { blocks := #[{
      region := 0
      succs := []
      instrs := [
        { simple := .load 0,  dest := some 0, operands := [], viewSources := [] },
        { simple := .other,   dest := some 1, operands := [0], viewSources := [] },
        { simple := .store 0, dest := none,   operands := [], viewSources := [] },
        { simple := .load 0,  dest := some 2, operands := [], viewSources := [] }
      ]
    }]
    regions := #[none] }

private theorem erase_listBasics :
    eraseRegs listBasicsWitnessGraph =
      { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other] }],
        regions := #[none] } := by
  simp [eraseRegs, listBasicsWitnessGraph, eraseRegsBlock, eraseInstrs]

private theorem erase_viewChain :
    eraseRegs viewChainWitnessGraph =
      { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .other] }],
        regions := #[none] } := by
  simp [eraseRegs, viewChainWitnessGraph, eraseRegsBlock, eraseInstrs]

private theorem erase_nonViewChain :
    eraseRegs nonViewChainWitnessGraph =
      { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .other] }],
        regions := #[none] } := by
  simp [eraseRegs, nonViewChainWitnessGraph, eraseRegsBlock, eraseInstrs]

private theorem erase_overwriteReg :
    eraseRegs overwriteRegWitnessGraph =
      { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .store 0, .load 0] }],
        regions := #[none] } := by
  simp [eraseRegs, overwriteRegWitnessGraph, eraseRegsBlock, eraseInstrs]

/-- 18. Register use delays freeing from instruction 0 to instruction 1 (`list_basics.ft`). -/
theorem reg_use_delays_freeing_witness :
    let r := reachable (eraseRegs listBasicsWitnessGraph)
    freeingWithViews (eraseRegs listBasicsWitnessGraph) r [] 0 [] = [⟨0, .after 0 0⟩] ∧
    freeingReg listBasicsWitnessGraph r [] 0 [] = [⟨0, .after 0 1⟩] := by
  dsimp only
  rw [erase_listBasics]
  have hr : reachable { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other] }],
                        regions := #[none] } =
      { into := #[[0]], out := #[[]], rounds := 2 } := by
    simp [reachable, reachableLoop, reachablePass, readsAndWrites,
      insertSorted, unionSorted, diffSorted]
  rw [hr]
  constructor
  · simp [freeingWithViews, untouchedWithViews, overwrittenWithViews, lastNeededFreeingWithViews,
      edgeFreeingWithViews, allBindingsWithViews, viewsOf, overwriteBlockWithViews, lastNeeded,
      lastTouchingIndex, lastTouchingIndex.go, endsOnEdge, insertFreed,
      instrWrites, instrTouches, givesBinding]
  · change freeingReg listBasicsWitnessGraph { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = _
    unfold freeingReg
    dsimp only
    rw [erase_listBasics]
    have hln : lastNeededFreeingReg listBasicsWitnessGraph
        { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = [⟨0, .after 0 1⟩] := by
      unfold lastNeededFreeingReg
      dsimp only
      rw [erase_listBasics]
      simp [allBindingsWithViews, viewsOf, lastNeeded, lastTouchingIndex, lastTouchingIndex.go,
        instrWrites, instrTouches, givesBinding, getRegBlock, listGetOpt, neededUntil,
        lastWriteBefore, lastWriteBeforeGo, neededUntilGo, usedUntil, usedUntilLoop,
        usedUntilStep, dropList, anyIn, natMem, regTouches, listBasicsWitnessGraph]
    rw [hln]
    simp [untouchedWithViews, overwrittenReg, edgeFreeingWithViews,
      allBindingsWithViews, viewsOf, getRegBlock, getReachInto, listGetOpt, natAny, natMem,
      overwriteBlockReg, endsOnEdge, insertFreed, instrWrites, instrTouches, regTouches,
      listBasicsWitnessGraph]

/-- 19. View register chain (`Load -> Field view -> Call`) delays freeing to instruction 2. -/
theorem view_reg_chain_delays_freeing_witness :
    let r := reachable (eraseRegs viewChainWitnessGraph)
    freeingWithViews (eraseRegs viewChainWitnessGraph) r [] 0 [] = [⟨0, .after 0 0⟩] ∧
    freeingReg viewChainWitnessGraph r [] 0 [] = [⟨0, .after 0 2⟩] := by
  dsimp only
  rw [erase_viewChain]
  have hr : reachable { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .other] }],
                        regions := #[none] } =
      { into := #[[0]], out := #[[]], rounds := 2 } := by
    simp [reachable, reachableLoop, reachablePass, readsAndWrites,
      insertSorted, unionSorted, diffSorted]
  rw [hr]
  constructor
  · simp [freeingWithViews, untouchedWithViews, overwrittenWithViews, lastNeededFreeingWithViews,
      edgeFreeingWithViews, allBindingsWithViews, viewsOf, overwriteBlockWithViews, lastNeeded,
      lastTouchingIndex, lastTouchingIndex.go, endsOnEdge, insertFreed,
      instrWrites, instrTouches, givesBinding]
  · change freeingReg viewChainWitnessGraph { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = _
    unfold freeingReg
    dsimp only
    rw [erase_viewChain]
    have hln : lastNeededFreeingReg viewChainWitnessGraph
        { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = [⟨0, .after 0 2⟩] := by
      unfold lastNeededFreeingReg
      dsimp only
      rw [erase_viewChain]
      simp [allBindingsWithViews, viewsOf, lastNeeded, lastTouchingIndex, lastTouchingIndex.go,
        instrWrites, instrTouches, givesBinding, getRegBlock, listGetOpt, neededUntil,
        lastWriteBefore, lastWriteBeforeGo, neededUntilGo, usedUntil, usedUntilLoop,
        usedUntilStep, dropList, anyIn, natMem, regTouches, viewChainWitnessGraph]
    rw [hln]
    simp [untouchedWithViews, overwrittenReg, edgeFreeingWithViews,
      allBindingsWithViews, viewsOf, getRegBlock, getReachInto, listGetOpt, natAny, natMem,
      overwriteBlockReg, endsOnEdge, insertFreed, instrWrites, instrTouches, regTouches,
      viewChainWitnessGraph]

/-- 20. Without `viewSources`, a downstream read of `r1` stops tracking at instruction 1. -/
theorem non_view_reg_stops_chain_witness :
    let r := reachable (eraseRegs nonViewChainWitnessGraph)
    freeingReg nonViewChainWitnessGraph r [] 0 [] = [⟨0, .after 0 1⟩] := by
  dsimp only
  rw [erase_nonViewChain]
  have hr : reachable { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .other] }],
                        regions := #[none] } =
      { into := #[[0]], out := #[[]], rounds := 2 } := by
    simp [reachable, reachableLoop, reachablePass, readsAndWrites,
      insertSorted, unionSorted, diffSorted]
  rw [hr]
  unfold freeingReg
  dsimp only
  rw [erase_nonViewChain]
  have hln : lastNeededFreeingReg nonViewChainWitnessGraph
      { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = [⟨0, .after 0 1⟩] := by
    unfold lastNeededFreeingReg
    dsimp only
    rw [erase_nonViewChain]
    simp [allBindingsWithViews, viewsOf, lastNeeded, lastTouchingIndex, lastTouchingIndex.go,
      instrWrites, instrTouches, givesBinding, getRegBlock, listGetOpt, neededUntil,
      lastWriteBefore, lastWriteBeforeGo, neededUntilGo, usedUntil, usedUntilLoop,
      usedUntilStep, dropList, anyIn, natMem, regTouches, nonViewChainWitnessGraph]
  rw [hln]
  simp [untouchedWithViews, overwrittenReg, edgeFreeingWithViews,
    allBindingsWithViews, viewsOf, getRegBlock, getReachInto, listGetOpt, natAny, natMem,
    overwriteBlockReg, endsOnEdge, insertFreed, instrWrites, instrTouches, regTouches,
    nonViewChainWitnessGraph]

/-- 21. Register use delays overwrite release to `after 0 1` while staying strictly `< 2`. -/
theorem overwrite_reg_use_delays_but_precedes_store_witness :
    let r := reachable (eraseRegs overwriteRegWitnessGraph)
    freeingWithViews (eraseRegs overwriteRegWitnessGraph) r [] 0 [] =
      [⟨0, .after 0 0⟩, ⟨0, .after 0 3⟩] ∧
    freeingReg overwriteRegWitnessGraph r [] 0 [] =
      [⟨0, .after 0 1⟩, ⟨0, .after 0 3⟩] := by
  dsimp only
  rw [erase_overwriteReg]
  have hr : reachable { blocks := #[{ region := 0, succs := [], instrs := [.load 0, .other, .store 0, .load 0] }],
                        regions := #[none] } =
      { into := #[[0]], out := #[[]], rounds := 2 } := by
    simp [reachable, reachableLoop, reachablePass, readsAndWrites,
      insertSorted, unionSorted, diffSorted]
  rw [hr]
  constructor
  · simp [freeingWithViews, untouchedWithViews, overwrittenWithViews, lastNeededFreeingWithViews,
      edgeFreeingWithViews, allBindingsWithViews, viewsOf, overwriteBlockWithViews, lastNeeded,
      lastTouchingIndex, lastTouchingIndex.go, endsOnEdge, insertFreed,
      instrWrites, instrTouches, givesBinding]
    rfl
  · change freeingReg overwriteRegWitnessGraph { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = _
    unfold freeingReg
    dsimp only
    rw [erase_overwriteReg]
    have hov : overwrittenReg overwriteRegWitnessGraph
        { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = [⟨0, .after 0 1⟩] := by
      unfold overwrittenReg
      dsimp only
      rw [erase_overwriteReg]
      simp [allBindingsWithViews, viewsOf, getRegBlock, getReachInto, listGetOpt, natAny, natMem,
        overwriteBlockReg, instrWrites, instrTouches, regTouches, givesBinding, neededUntil,
        lastWriteBefore, lastWriteBeforeGo, neededUntilGo, usedUntil, usedUntilLoop, usedUntilStep,
        dropList, anyIn, overwriteRegWitnessGraph]
    have hln : lastNeededFreeingReg overwriteRegWitnessGraph
        { into := #[[0]], out := #[[]], rounds := 2 } [] 0 [] = [⟨0, .after 0 3⟩] := by
      unfold lastNeededFreeingReg
      dsimp only
      rw [erase_overwriteReg]
      simp [allBindingsWithViews, viewsOf, lastNeeded, lastTouchingIndex, lastTouchingIndex.go,
        instrWrites, instrTouches, givesBinding, getRegBlock, listGetOpt, neededUntil,
        lastWriteBefore, lastWriteBeforeGo, neededUntilGo, usedUntil, usedUntilLoop,
        dropList, regTouches, overwriteRegWitnessGraph]
    rw [hov, hln]
    simp [untouchedWithViews, edgeFreeingWithViews, allBindingsWithViews, viewsOf, endsOnEdge,
      insertFreed, instrTouches]
    rfl

end Formal.Proofs.FreeingReg
