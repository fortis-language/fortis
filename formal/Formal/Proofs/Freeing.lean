import Formal.Spec.Freeing

namespace Formal.Proofs.Freeing

open Formal.Graph Formal.Freeing

variable {g : Graph} {r : Reach} {b : BindingId} {givenPts : List (BlockId × Nat)}

private theorem givenLoad_givesBinding {blk idx : Nat}
    (h : isGivenLoad g givenPts blk idx b = true) : givesBinding g givenPts blk idx b = true := by
  simp only [isGivenLoad, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  simp only [givesBinding, h.1, h.2, Bool.and_true]

private theorem overwriteBlock_origin {blk start : Nat} {owned : Bool} {seen : Option Nat}
    {instrs : List SimpleInstr} {f : Freed}
    (hseen : ∀ last, seen = some last → last < start)
    (hf : f ∈ overwriteBlock g b givenPts blk start owned seen instrs) :
    ∃ last offset, f = ⟨b, .after blk last⟩ ∧ last < start + offset ∧
      (instrs.drop offset).head? = some (.store b) ∧ givesBinding g givenPts blk last b = false := by
  induction instrs generalizing start owned seen with
  | nil => simp [overwriteBlock] at hf
  | cons instr rest ih =>
    have step {nextOwned : Bool} {nextSeen : Option Nat}
        (hnext : ∀ last, nextSeen = some last → last < start + 1)
        (hmem : f ∈ overwriteBlock g b givenPts blk (start + 1) nextOwned nextSeen rest) :
        ∃ last offset, f = ⟨b, .after blk last⟩ ∧ last < start + offset ∧
          ((instr :: rest).drop offset).head? = some (.store b) ∧
          givesBinding g givenPts blk last b = false := by
      obtain ⟨last, offset, heq, hlt, hstore, hgiven⟩ := ih hnext hmem
      exact ⟨last, offset + 1, heq, by omega, hstore, hgiven⟩
    have current : ∀ last, some start = some last → last < start + 1 := by
      intro last h
      cases h
      exact Nat.lt_succ_self _
    by_cases hw : instrWrites instr b = true
    · have hstore : instr = .store b := by
        cases instr <;> simp_all [instrWrites]
      rw [overwriteBlock.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_left hw] at hf
      cases seen with
      | none => exact step current hf
      | some last =>
        by_cases hemit : (owned && !(givesBinding g givenPts blk last b)) = true
        · simp only [ite_eq_left hemit, List.mem_cons] at hf
          rcases hf with heq | htail
          · exact ⟨last, 0, heq, hseen last rfl, by simp [hstore], by simpa using
              (Bool.and_eq_true_iff.mp hemit).2⟩
          · exact step current htail
        · exact step current (by simpa only [ite_eq_right hemit] using hf)
    · rw [overwriteBlock.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_right hw] at hf
      by_cases ht : (owned && instrTouches instr b) = true
      · exact step current (by simpa only [ite_eq_left ht] using hf)
      · apply step (fun last h => Nat.lt_succ_of_lt (hseen last h))
        simpa only [ite_eq_right ht] using hf

private theorem overwritten_origin {f : Freed} (h : f ∈ overwritten g r b givenPts) :
    ∃ blk last atStore, f = ⟨b, .after blk last⟩ ∧ last < atStore ∧
      ((g.blocks.getD blk default).instrs.drop atStore).head? = some (.store b) ∧
      givesBinding g givenPts blk last b = false := by
  obtain ⟨blk, _, hblk⟩ := List.mem_flatMap.mp h
  obtain ⟨last, atStore, heq, hlt, hstore, hgiven⟩ :=
    overwriteBlock_origin (by simp) hblk
  exact ⟨blk, last, atStore, heq, by simpa using hlt, hstore, hgiven⟩

private theorem lastNeeded_origin {f : Freed} (h : f ∈ lastNeededFreeing g r b givenPts) :
    ∃ blk idx, f = ⟨b, .after blk idx⟩ ∧ (blk, idx) ∈ lastNeeded g r [b] ∧
      givesBinding g givenPts blk idx b = false := by
  obtain ⟨⟨blk, idx⟩, hlast, hf⟩ := List.mem_filterMap.mp h
  by_cases hgiven : givesBinding g givenPts blk idx b = true
  · simp [hgiven] at hf
  · have heq : f = ⟨b, .after blk idx⟩ := by
      simpa [hgiven, eq_comm] using hf
    exact ⟨blk, idx, heq, hlast, Bool.eq_false_iff.mpr hgiven⟩

private theorem edge_origin {f : Freed} (h : f ∈ edgeFreeing g r b givenPts) :
    ∃ fromBlk toBlk gone, f = ⟨b, .onEdge fromBlk toBlk⟩ ∧
      (toBlk, gone) ∈ endsOnEdge g r fromBlk ∧ b ∈ gone := by
  obtain ⟨fromBlk, _, hf⟩ := List.mem_flatMap.mp h
  dsimp only at hf
  split at hf
  · simp at hf
  · obtain ⟨⟨toBlk, gone⟩, hedge, hpoint⟩ := List.mem_filterMap.mp hf
    dsimp only at hpoint
    split at hpoint
    · rename_i hkeep
      exact ⟨fromBlk, toBlk, gone, (Option.some.inj hpoint).symm, hedge,
        List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hkeep).1⟩
    · contradiction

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

private theorem mem_freeing_touched {f : Freed} (ht : untouched g r b = false) :
    f ∈ freeing g r b givenPts ↔
      (f ∈ overwritten g r b givenPts ∨ f ∈ lastNeededFreeing g r b givenPts) ∨
        f ∈ edgeFreeing g r b givenPts := by
  simp only [freeing, ht, Bool.false_eq_true, ↓reduceIte, mem_sort, List.mem_append]

theorem freeing_untouched_only_entry (h : untouched g r b = true) :
    freeing g r b givenPts = [⟨b, .entry⟩] := by
  simp [freeing, h]

theorem freeing_entry_iff_untouched :
    ⟨b, .entry⟩ ∈ freeing g r b givenPts ↔ untouched g r b = true := by
  cases ht : untouched g r b with
  | true => simp [freeing_untouched_only_entry ht]
  | false =>
    rw [mem_freeing_touched ht]
    constructor
    · rintro ((hw | hl) | he)
      · obtain ⟨_, _, _, heq, _⟩ := overwritten_origin hw
        cases heq
      · obtain ⟨_, _, heq, _⟩ := lastNeeded_origin hl
        cases heq
      · obtain ⟨_, _, _, heq, _⟩ := edge_origin he
        cases heq
    · intro hfalse
      contradiction

theorem freeing_all_same_binding {f : Freed} (h : f ∈ freeing g r b givenPts) :
    f.binding = b := by
  cases ht : untouched g r b with
  | true =>
    rw [freeing_untouched_only_entry ht, List.mem_singleton] at h
    cases h
    rfl
  | false =>
    rcases (mem_freeing_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, rfl, _⟩ := overwritten_origin hw
      rfl
    · obtain ⟨_, _, rfl, _⟩ := lastNeeded_origin hl
      rfl
    · obtain ⟨_, _, _, rfl, _⟩ := edge_origin he
      rfl

private theorem freeing_edge_origin {fromBlk toBlk : BlockId}
    (h : ⟨b, .onEdge fromBlk toBlk⟩ ∈ freeing g r b givenPts) :
    ∃ gone, (toBlk, gone) ∈ endsOnEdge g r fromBlk ∧ b ∈ gone := by
  cases ht : untouched g r b with
  | true => simp [freeing_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeing_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, heq, _⟩ := overwritten_origin hw
      cases heq
    · obtain ⟨_, _, heq, _⟩ := lastNeeded_origin hl
      cases heq
    · obtain ⟨_, _, gone, heq, hedge, hgone⟩ := edge_origin he
      cases heq
      exact ⟨gone, hedge, hgone⟩

private theorem endsOnEdge_origin {fromBlk toBlk : BlockId} {gone : List BindingId}
    (h : (toBlk, gone) ∈ endsOnEdge g r fromBlk) :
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

theorem freeing_onEdge_dead_in_target {fromBlk toBlk : BlockId}
    (h : ⟨b, .onEdge fromBlk toBlk⟩ ∈ freeing g r b givenPts) :
    b ∈ r.out.getD fromBlk [] ∧ b ∉ r.into.getD toBlk [] := by
  obtain ⟨gone, hedge, hgone⟩ := freeing_edge_origin h
  rw [(endsOnEdge_origin hedge).2] at hgone
  simpa [diffSorted, List.mem_filter, List.contains_iff_mem] using hgone

theorem freeing_onEdge_succ_exists {fromBlk toBlk : BlockId}
    (h : ⟨b, .onEdge fromBlk toBlk⟩ ∈ freeing g r b givenPts) :
    toBlk ∈ (g.blocks.getD fromBlk default).succs := by
  obtain ⟨_, hedge, _⟩ := freeing_edge_origin h
  exact (endsOnEdge_origin hedge).1

theorem freeing_after_from_lastNeeded_not_live_out {blk idx : Nat}
    (h : ⟨b, .after blk idx⟩ ∈ freeing g r b givenPts)
    (hnot : ⟨b, .after blk idx⟩ ∉ overwritten g r b givenPts) :
    b ∉ r.out.getD blk [] := by
  cases ht : untouched g r b with
  | true => simp [freeing_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeing_touched ht).mp h with (hw | hl) | he
    · exact (hnot hw).elim
    · obtain ⟨_, _, heq, hlast, _⟩ := lastNeeded_origin hl
      cases heq
      obtain ⟨no, _, hp⟩ := List.mem_filterMap.mp hlast
      dsimp only at hp
      split at hp
      · contradiction
      · rename_i hout
        split at hp
        · contradiction
        · cases hh : lastTouchingIndex (g.blocks.getD no default).instrs [b] with
          | none => rw [hh] at hp; contradiction
          | some index =>
            simp only [hh, Option.map_some] at hp
            cases Option.some.inj hp
            simpa [List.contains_iff_mem] using hout
    · obtain ⟨_, _, _, heq, _⟩ := edge_origin he
      cases heq

theorem freeing_skips_given_lastNeeded {blk idx : Nat}
    (hgiven : (blk, idx) ∈ givenPts)
    (hload : ((g.blocks.getD blk default).instrs.drop idx).head? = some (.load b)) :
    ⟨b, .after blk idx⟩ ∉ lastNeededFreeing g r b givenPts := by
  intro h
  obtain ⟨_, _, heq, _, hnot⟩ := lastNeeded_origin h
  cases heq
  rw [givesBinding, hload] at hnot
  simp [hgiven] at hnot

theorem overwritten_precedes_store {blk idx : Nat}
    (h : ⟨b, .after blk idx⟩ ∈ overwritten g r b givenPts) :
    ∃ atStore, idx < atStore ∧
      ((g.blocks.getD blk default).instrs.drop atStore).head? = some (.store b) ∧
      isGivenLoad g givenPts blk idx b = false := by
  obtain ⟨_, _, atStore, heq, hlt, hstore, hnot⟩ := overwritten_origin h
  cases heq
  refine ⟨atStore, hlt, hstore, Bool.eq_false_iff.mpr ?_⟩
  intro hgiven
  rw [givenLoad_givesBinding hgiven] at hnot
  contradiction

theorem overwritten_not_given {blk idx : Nat}
    (hgiven : (blk, idx) ∈ givenPts)
    (hload : ((g.blocks.getD blk default).instrs.drop idx).head? = some (.load b)) :
    ⟨b, .after blk idx⟩ ∉ overwritten g r b givenPts := by
  intro h
  obtain ⟨_, _, _, hnot⟩ := overwritten_precedes_store h
  rw [isGivenLoad, hload] at hnot
  simp [hgiven] at hnot

private def givenReadGraph : Graph := ⟨#[⟨0, [], [.store 0, .load 0], []⟩], #[none]⟩

theorem freeing_given_read_not_freed_counterexample :
    freeing givenReadGraph (reachable givenReadGraph) 0 [(0, 1)] = [] ∧
    freeing givenReadGraph (reachable givenReadGraph) 0 [] = [⟨0, .after 0 1⟩] := by
  decide +kernel

private def overwriteGraph : Graph :=
  ⟨#[⟨0, [], [.store 0, .load 0, .store 0, .load 0], []⟩], #[none]⟩

theorem freeing_overwrite_witness :
    freeing overwriteGraph (reachable overwriteGraph) 0 [] = [⟨0, .after 0 1⟩, ⟨0, .after 0 3⟩] := by
  decide +kernel

private def loopGraph : Graph :=
  ⟨#[⟨0, [1], [.store 0], []⟩, ⟨0, [1, 2], [.load 0], []⟩, ⟨0, [], [], []⟩], #[none]⟩

theorem freeing_loop_edge_witness :
    freeing loopGraph (reachable loopGraph) 0 [] = [⟨0, .onEdge 1 2⟩] := by
  decide +kernel

end Formal.Proofs.Freeing
