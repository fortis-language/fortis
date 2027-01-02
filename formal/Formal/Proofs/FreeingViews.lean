import Formal.Spec.FreeingViews
import Formal.Proofs.Graph
import Formal.Proofs.Freeing

/-!
Proofs for freeing with views (`Formal.FreeingViews`).
All theorems have 0 `sorryAx`, 0 `native_decide`, and do not use `omega`.
(Some theorems inherit `Classical.choice` / `Quot.sound` via Lean 4 stdlib
`Array`/`List` lemmas, matching `Formal.Proofs.Freeing`.)
-/

namespace Formal.Proofs.FreeingViews

open Formal.Graph Formal.Freeing Formal.FreeingViews

/-! ## View-map membership helpers -/

theorem mem_viewsOf_iff (vm : ViewMap) (v owner : BindingId) :
    v ∈ viewsOf vm owner ↔ (v, owner) ∈ vm := by
  unfold viewsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v', o'⟩, hmem, heq⟩
    dsimp only at heq
    cases ho : (o' == owner) with
    | false =>
      rw [ho] at heq
      simp at heq
    | true =>
      rw [ho] at heq
      have hveq : v' = v := Option.some.inj heq
      have hoeq : o' = owner := beq_iff_eq.mp ho
      subst hveq
      subst hoeq
      exact hmem
  · intro hmem
    refine ⟨(v, owner), hmem, ?_⟩
    simp

theorem mem_ownersOf_iff (vm : ViewMap) (b o : BindingId) :
    o ∈ ownersOf vm b ↔ (b, o) ∈ vm := by
  unfold ownersOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v', o'⟩, hmem, heq⟩
    dsimp only at heq
    cases hv : (v' == b) with
    | false =>
      rw [hv] at heq
      simp at heq
    | true =>
      rw [hv] at heq
      have hoeq : o' = o := Option.some.inj heq
      have hveq : v' = b := beq_iff_eq.mp hv
      subst hveq
      subst hoeq
      exact hmem
  · intro hmem
    refine ⟨(b, o), hmem, ?_⟩
    simp

/-! ## Internal list / origin helpers -/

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

private theorem overwriteBlockWithViews_singleton (g : Graph) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) (blk : BlockId) (idx : Nat)
    (owned : Bool) (seen : Option Nat) (instrs : List SimpleInstr) :
    overwriteBlockWithViews g owner [owner] givenPts blk idx owned seen instrs =
      overwriteBlock g owner givenPts blk idx owned seen instrs := by
  induction instrs generalizing idx owned seen with
  | nil => rfl
  | cons instr rest ih =>
    simp only [overwriteBlockWithViews, overwriteBlock, List.any_cons, List.any_nil, Bool.or_false]
    split
    · rw [ih]
      cases seen <;> rfl
    · split
      · exact ih _ _ _
      · exact ih _ _ _

private theorem overwriteBlockWithViews_origin {g : Graph} {owner : BindingId}
    {allBindings : List BindingId} {givenPts : List (BlockId × Nat)}
    {blk start : Nat} {owned : Bool} {seen : Option Nat}
    {instrs : List SimpleInstr} {f : Freed}
    (hseen : ∀ last, seen = some last → last < start)
    (hf : f ∈ overwriteBlockWithViews g owner allBindings givenPts blk start owned seen instrs) :
    ∃ last offset, f = ⟨owner, .after blk last⟩ ∧ last < start + offset ∧
      (instrs.drop offset).head? = some (.store owner) ∧
      givesBinding g givenPts blk last owner = false := by
  induction instrs generalizing start owned seen with
  | nil => simp [overwriteBlockWithViews] at hf
  | cons instr rest ih =>
    have step {nextOwned : Bool} {nextSeen : Option Nat}
        (hnext : ∀ last, nextSeen = some last → last < start + 1)
        (hmem : f ∈ overwriteBlockWithViews g owner allBindings givenPts blk (start + 1)
          nextOwned nextSeen rest) :
        ∃ last offset, f = ⟨owner, .after blk last⟩ ∧ last < start + offset ∧
          ((instr :: rest).drop offset).head? = some (.store owner) ∧
          givesBinding g givenPts blk last owner = false := by
      obtain ⟨last, offset, heq, hlt, hstore, hgiven⟩ := ih hnext hmem
      refine ⟨last, offset + 1, heq, ?_, hstore, hgiven⟩
      rw [← Nat.add_assoc, Nat.add_right_comm start offset 1]
      exact hlt
    have current : ∀ last, some start = some last → last < start + 1 := by
      intro last h
      cases h
      exact Nat.lt_succ_self start
    by_cases hw : instrWrites instr owner = true
    · have hstore : instr = .store owner := by
        cases instr <;> simp_all [instrWrites]
      rw [overwriteBlockWithViews.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_left hw] at hf
      cases seen with
      | none => exact step current hf
      | some last =>
        by_cases hemit : (owned && !(givesBinding g givenPts blk last owner)) = true
        · simp only [ite_eq_left hemit, List.mem_cons] at hf
          rcases hf with heq | htail
          · exact ⟨last, 0, heq, hseen last rfl, by simp [hstore],
              by simpa using (Bool.and_eq_true_iff.mp hemit).2⟩
          · exact step current htail
        · exact step current (by simpa only [ite_eq_right hemit] using hf)
    · rw [overwriteBlockWithViews.eq_def] at hf
      dsimp only at hf
      rw [ite_eq_right hw] at hf
      by_cases ht : (owned && allBindings.any (instrTouches instr)) = true
      · exact step current (by simpa only [ite_eq_left ht] using hf)
      · apply step (fun last h => Nat.lt_succ_of_lt (hseen last h))
        simpa only [ite_eq_right ht] using hf

private theorem overwrittenWithViews_origin {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ overwrittenWithViews g r vm owner givenPts) :
    ∃ blk last atStore, f = ⟨owner, .after blk last⟩ ∧ last < atStore ∧
      ((g.blocks.getD blk default).instrs.drop atStore).head? = some (.store owner) ∧
      givesBinding g givenPts blk last owner = false := by
  obtain ⟨blk, _, hblk⟩ := List.mem_flatMap.mp h
  obtain ⟨last, atStore, heq, hlt, hstore, hgiven⟩ :=
    overwriteBlockWithViews_origin (by simp) hblk
  exact ⟨blk, last, atStore, heq, by simpa using hlt, hstore, hgiven⟩

private theorem lastNeededFreeingWithViews_origin {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ lastNeededFreeingWithViews g r vm owner givenPts) :
    ∃ blk idx, f = ⟨owner, .after blk idx⟩ ∧
      (blk, idx) ∈ lastNeeded g r (allBindingsWithViews vm owner) ∧
      givesBinding g givenPts blk idx owner = false := by
  obtain ⟨⟨blk, idx⟩, hlast, hf⟩ := List.mem_filterMap.mp h
  by_cases hgiven : givesBinding g givenPts blk idx owner = true
  · simp [hgiven] at hf
  · have heq : f = ⟨owner, .after blk idx⟩ := by
      simpa [hgiven, eq_comm] using hf
    exact ⟨blk, idx, heq, hlast, Bool.eq_false_iff.mpr hgiven⟩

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

private theorem mem_freeingWithViews_touched {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (ht : untouchedWithViews g r vm owner = false) :
    f ∈ freeingWithViews g r vm owner givenPts ↔
      (f ∈ overwrittenWithViews g r vm owner givenPts ∨
       f ∈ lastNeededFreeingWithViews g r vm owner givenPts) ∨
      f ∈ edgeFreeingWithViews g r vm owner givenPts := by
  simp only [freeingWithViews, ht, Bool.false_eq_true, ↓reduceIte, mem_sort, List.mem_append]

/-! ## Core theorems -/

/-- 1. With an empty view map, `freeingWithViews` agrees identically with `Formal.Freeing.freeing`. -/
theorem empty_views_eq_plain (g : Graph) (r : Reach) (owner : BindingId)
    (givenPts : List (BlockId × Nat)) :
    freeingWithViews g r [] owner givenPts = freeing g r owner givenPts := by
  have hall : allBindingsWithViews [] owner = [owner] := rfl
  have hunt : untouchedWithViews g r [] owner = untouched g r owner := by
    simp [untouchedWithViews, untouched, hall]
  have hov : overwrittenWithViews g r [] owner givenPts = overwritten g r owner givenPts := by
    unfold overwrittenWithViews overwritten
    simp only [hall, List.any_cons, List.any_nil, Bool.or_false]
    congr 1
    funext blk
    exact overwriteBlockWithViews_singleton g owner givenPts blk 0
      ((r.into.getD blk []).contains owner) none (g.blocks.getD blk default).instrs
  have hln : lastNeededFreeingWithViews g r [] owner givenPts =
      lastNeededFreeing g r owner givenPts := by
    simp [lastNeededFreeingWithViews, lastNeededFreeing, hall]
  have hed : edgeFreeingWithViews g r [] owner givenPts = edgeFreeing g r owner givenPts := by
    simp [edgeFreeingWithViews, edgeFreeing, hall]
  simp only [freeingWithViews, freeing, hunt, hov, hln, hed]

/-- 2. A block that needs `owner` itself needs `owner` under any view map. -/
theorem neededWithViews_of_self (r : Reach) (g : Graph) (vm : ViewMap)
    (blk : BlockId) (owner : BindingId)
    (h : blockNeeds r g blk owner = true) :
    neededWithViews r g vm blk owner = true := by
  simp only [neededWithViews, allBindingsWithViews, List.any_cons, h, Bool.true_or]

/-- 3. A block that needs any view `v` of `owner` also needs `owner`. -/
theorem neededWithViews_of_view (r : Reach) (g : Graph) (vm : ViewMap)
    (blk : BlockId) (v owner : BindingId)
    (hv : v ∈ viewsOf vm owner)
    (h : blockNeeds r g blk v = true) :
    neededWithViews r g vm blk owner = true := by
  simp only [neededWithViews, allBindingsWithViews, List.any_cons]
  have htail : (viewsOf vm owner).any (fun b => blockNeeds r g blk b) = true :=
    List.any_eq_true.mpr ⟨v, hv, h⟩
  simp [htail]

/-- 4. When `owner` and all its views are untouched, freeing happens only at function entry. -/
theorem freeingWithViews_untouched_only_entry {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)}
    (h : untouchedWithViews g r vm owner = true) :
    freeingWithViews g r vm owner givenPts = [⟨owner, .entry⟩] := by
  simp [freeingWithViews, h]

/-- 5. Entry freeing occurs if and only if neither `owner` nor any view is touched. -/
theorem freeingWithViews_entry_iff_untouched {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} :
    ⟨owner, .entry⟩ ∈ freeingWithViews g r vm owner givenPts ↔
      untouchedWithViews g r vm owner = true := by
  cases ht : untouchedWithViews g r vm owner with
  | true => simp [freeingWithViews_untouched_only_entry ht]
  | false =>
    rw [mem_freeingWithViews_touched ht]
    constructor
    · rintro ((hw | hl) | he)
      · obtain ⟨_, _, _, heq, _⟩ := overwrittenWithViews_origin hw
        cases heq
      · obtain ⟨_, _, heq, _⟩ := lastNeededFreeingWithViews_origin hl
        cases heq
      · obtain ⟨_, _, _, heq, _⟩ := edgeFreeingWithViews_origin he
        cases heq
    · intro hfalse
      contradiction

/-- 6. Every emitted release targets `owner` itself, never a view binding. -/
theorem freeingWithViews_all_same_binding {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {f : Freed}
    (h : f ∈ freeingWithViews g r vm owner givenPts) :
    f.binding = owner := by
  cases ht : untouchedWithViews g r vm owner with
  | true =>
    rw [freeingWithViews_untouched_only_entry ht, List.mem_singleton] at h
    cases h
    rfl
  | false =>
    rcases (mem_freeingWithViews_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, rfl, _⟩ := overwrittenWithViews_origin hw
      rfl
    · obtain ⟨_, _, rfl, _⟩ := lastNeededFreeingWithViews_origin hl
      rfl
    · obtain ⟨_, _, _, rfl, _⟩ := edgeFreeingWithViews_origin he
      rfl

/-- 7. A block-end release from `lastNeeded` (excluding overwrite releases, while
    edge releases are proved separately by `freeingWithViews_onEdge_dead_owner_and_views`)
    never fires while `owner` or any of its views is still live-out at `blk`. -/
theorem freeingWithViews_never_while_view_live {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {blk idx : Nat}
    (h : ⟨owner, .after blk idx⟩ ∈ freeingWithViews g r vm owner givenPts)
    (hnot : ⟨owner, .after blk idx⟩ ∉ overwrittenWithViews g r vm owner givenPts) :
    ∀ b ∈ allBindingsWithViews vm owner, b ∉ r.out.getD blk [] := by
  cases ht : untouchedWithViews g r vm owner with
  | true => simp [freeingWithViews_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingWithViews_touched ht).mp h with (hw | hl) | he
    · exact (hnot hw).elim
    · obtain ⟨_, _, heq, hlast, _⟩ := lastNeededFreeingWithViews_origin hl
      cases heq
      obtain ⟨no, _, hp⟩ := List.mem_filterMap.mp hlast
      dsimp only at hp
      split at hp
      · contradiction
      · rename_i hout
        split at hp
        · contradiction
        · cases hh : lastTouchingIndex (g.blocks.getD no default).instrs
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

/-- 8. An edge release fires only when some binding in `owner ∪ viewsOf vm owner`
    is live-out at `fromBlk` and neither `owner` nor any view is live-in at `toBlk`. -/
theorem freeingWithViews_onEdge_dead_owner_and_views {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {fromBlk toBlk : BlockId}
    (h : ⟨owner, .onEdge fromBlk toBlk⟩ ∈ freeingWithViews g r vm owner givenPts) :
    (∃ b ∈ allBindingsWithViews vm owner, b ∈ r.out.getD fromBlk []) ∧
    (∀ b ∈ allBindingsWithViews vm owner, b ∉ r.into.getD toBlk []) := by
  cases ht : untouchedWithViews g r vm owner with
  | true => simp [freeingWithViews_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingWithViews_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, heq, _⟩ := overwrittenWithViews_origin hw
      cases heq
    · obtain ⟨_, _, heq, _⟩ := lastNeededFreeingWithViews_origin hl
      cases heq
    · obtain ⟨_, _, gone, heq, hedge, ⟨b, hb, hgone⟩, hdead⟩ := edgeFreeingWithViews_origin he
      cases heq
      rw [(endsOnEdge_origin hedge).2] at hgone
      have hliveOut : b ∈ r.out.getD fromBlk [] :=
        (List.mem_filter.mp hgone).1
      exact ⟨⟨b, hb, hliveOut⟩, hdead⟩

/-- 9. Every edge release corresponds to an actual CFG successor edge. -/
theorem freeingWithViews_onEdge_succ_exists {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {fromBlk toBlk : BlockId}
    (h : ⟨owner, .onEdge fromBlk toBlk⟩ ∈ freeingWithViews g r vm owner givenPts) :
    toBlk ∈ (g.blocks.getD fromBlk default).succs := by
  cases ht : untouchedWithViews g r vm owner with
  | true => simp [freeingWithViews_untouched_only_entry ht] at h
  | false =>
    rcases (mem_freeingWithViews_touched ht).mp h with (hw | hl) | he
    · obtain ⟨_, _, _, heq, _⟩ := overwrittenWithViews_origin hw
      cases heq
    · obtain ⟨_, _, heq, _⟩ := lastNeededFreeingWithViews_origin hl
      cases heq
    · obtain ⟨_, _, _, heq, hedge, _⟩ := edgeFreeingWithViews_origin he
      cases heq
      exact (endsOnEdge_origin hedge).1

/-- 10. Monotonicity in views: enlarging `viewsOf vm owner` only increases blocks where
    `owner` is needed and preserves touchedness (so `untouchedWithViews` is antitone). -/
theorem freeingWithViews_monotone_views (r : Reach) (g : Graph) (vm1 vm2 : ViewMap)
    (blk : BlockId) (owner : BindingId)
    (hsub : ∀ v ∈ viewsOf vm1 owner, v ∈ viewsOf vm2 owner) :
    (neededWithViews r g vm1 blk owner = true → neededWithViews r g vm2 blk owner = true) ∧
    (untouchedWithViews g r vm2 owner = true → untouchedWithViews g r vm1 owner = true) := by
  constructor
  · intro hneed
    simp only [neededWithViews, allBindingsWithViews, List.any_cons] at hneed ⊢
    cases ho : blockNeeds r g blk owner with
    | true => simp
    | false =>
      rw [ho, Bool.false_or] at hneed
      rw [Bool.false_or]
      obtain ⟨v, hv, hvb⟩ := List.any_eq_true.mp hneed
      exact List.any_eq_true.mpr ⟨v, hsub v hv, hvb⟩
  · intro hunt2
    simp only [untouchedWithViews, Array.all_eq_true', List.all_eq_true] at hunt2 ⊢
    intro b hb instr hi
    have h2 := hunt2 b hb instr hi
    have hfalse2 : (allBindingsWithViews vm2 owner).any (instrTouches instr) = false := by
      simpa using h2
    have hfalse1 : (allBindingsWithViews vm1 owner).any (instrTouches instr) = false := by
      cases h1 : (allBindingsWithViews vm1 owner).any (instrTouches instr) with
      | false => rfl
      | true =>
        obtain ⟨x, hx, hxt⟩ := List.any_eq_true.mp h1
        have hx2 : x ∈ allBindingsWithViews vm2 owner := by
          simp only [allBindingsWithViews, List.mem_cons] at hx ⊢
          cases hx with
          | inl hEq => exact Or.inl hEq
          | inr hv => exact Or.inr (hsub x hv)
        have htrue2 : (allBindingsWithViews vm2 owner).any (instrTouches instr) = true :=
          List.any_eq_true.mpr ⟨x, hx2, hxt⟩
        rw [htrue2] at hfalse2
        cases hfalse2
    simp [hfalse1]

/-- 11. An overwrite release precedes a subsequent store to `owner` itself and is not given. -/
theorem freeingWithViews_overwritten_precedes_store {g : Graph} {r : Reach} {vm : ViewMap}
    {owner : BindingId} {givenPts : List (BlockId × Nat)} {blk idx : Nat}
    (h : ⟨owner, .after blk idx⟩ ∈ overwrittenWithViews g r vm owner givenPts) :
    ∃ atStore, idx < atStore ∧
      ((g.blocks.getD blk default).instrs.drop atStore).head? = some (.store owner) ∧
      givesBinding g givenPts blk idx owner = false := by
  obtain ⟨_, _, atStore, heq, hlt, hstore, hgiven⟩ := overwrittenWithViews_origin h
  cases heq
  exact ⟨atStore, hlt, hstore, hgiven⟩

/-- 12. Concrete witness demonstrating that a view delays freeing of its owner:
    - Block 0 creates owner `0` and view `1` (recording `(1, 0)`), then flows to block 1.
    - Block 1 reads only view `1`.
    Without views, `0` is freed immediately after block 0 instruction 0 (before view `1` is read).
    With `vm = [(1, 0)]`, `0` stays alive across block 0 and is freed only after block 1 instruction 0. -/
private def viewDelayGraph : Graph :=
  ⟨#[⟨0, [1], [.store 0, .store 1], []⟩, ⟨0, [], [.load 1], []⟩], #[none]⟩

theorem view_delays_owner_freeing_witness :
    freeing viewDelayGraph (reachable viewDelayGraph) 0 [] = [⟨0, .after 0 0⟩] ∧
    freeingWithViews viewDelayGraph (reachable viewDelayGraph) [(1, 0)] 0 [] =
      [⟨0, .after 1 0⟩] ∧
    neededWithViews (reachable viewDelayGraph) viewDelayGraph [(1, 0)] 1 0 = true ∧
    neededWithViews (reachable viewDelayGraph) viewDelayGraph [] 1 0 = false := by
  decide +kernel

/-! ## Transitive view closure (`freeing.rs:103`) -/

private theorem mem_insertBinding {xs : List BindingId} {b x : BindingId} :
    x ∈ insertBinding xs b ↔ x = b ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertBinding]
  | cons hd tl ih =>
    unfold insertBinding
    split
    · rename_i heq
      subst heq
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)),
             fun h => h.elim Or.inl id⟩
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
               (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
             fun h => h.elim (fun h1 => Or.inr (Or.inl h1))
               (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩

private theorem viewsClosureStep_extensive (vm : ViewMap) (acc : List BindingId)
    {x : BindingId} (hx : x ∈ acc) : x ∈ viewsClosureStep vm acc := by
  unfold viewsClosureStep
  induction vm generalizing acc with
  | nil => exact hx
  | cons pair rest ih =>
    rcases pair with ⟨v, src⟩
    simp only [List.foldl_cons]
    split
    · exact ih (insertBinding acc v) (mem_insertBinding.mpr (Or.inr hx))
    · exact ih acc hx

private theorem viewsClosureFuel_extensive (vm : ViewMap) (fuel : Nat) (acc : List BindingId)
    {x : BindingId} (hx : x ∈ acc) : x ∈ viewsClosureFuel vm fuel acc := by
  induction fuel generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold viewsClosureFuel
    dsimp only
    split
    · exact hx
    · exact ih (viewsClosureStep vm acc) (viewsClosureStep_extensive vm acc hx)

theorem viewsClosure_contains_owner (vm : ViewMap) (owner : BindingId) :
    owner ∈ viewsClosure vm owner :=
  viewsClosureFuel_extensive vm vm.length [owner] (List.mem_cons_self ..)

theorem viewClosed_protects_transitive_view {vm : ViewMap} (hclosed : ViewClosed vm)
    {r : Reach} {g : Graph} {blk : BlockId} {owner v1 v2 : BindingId}
    (h1 : (v1, owner) ∈ vm) (h2 : (v2, v1) ∈ vm)
    (hlive : blockNeeds r g blk v2 = true) :
    neededWithViews r g vm blk owner = true :=
  neededWithViews_of_view r g vm blk v2 owner
    ((mem_viewsOf_iff vm v2 owner).mpr (hclosed v1 v2 owner h2 h1)) hlive

theorem viewsClosure_two_hop_witness :
    let rawVm : ViewMap := [(2, 1), (1, 0)]
    viewsClosure rawVm 0 = [0, 1, 2] ∧
    (2 ∈ viewsClosure rawVm 0) := by
  decide

end Formal.Proofs.FreeingViews
