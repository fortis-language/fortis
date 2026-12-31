import Formal.Spec.FreeingViews
import Formal.Spec.WriteProof
import Formal.Spec.Layout
import Formal.Spec.LayoutRec
import Formal.Proofs.WriteProof
import Formal.Proofs.Layout
import Formal.Proofs.LayoutRec

/-!
Meta-properties across `FreeingViews`, `WriteProof`, and `LayoutRec`:
1. Completeness, monotonicity, and fixpoint closure of `FreeingViews.viewsClosure`.
2. Call-graph-wide monotonicity, extensiveness, length preservation, and fixpoint
   properties of `WriteProof.propagateStep` / `propagateFuel`, plus antitonicity of
   `pureAllows`.
3. Algebraic properties of recursive layout `LayoutRec.measureFields`,
   `measureTy`, and `recordOffsets`.

Constructive proofs only: 0 `sorry`, 0 `native_decide`, 0 `unsafe`/`partial`/`extern`,
no `omega`, and 0 `Classical.choice` (only `[propext, Quot.sound]`).
-/

namespace Formal.Proofs.MetaProperties

open Formal.FreeingViews Formal.WriteProof Formal.Layout Formal.LayoutRec

/-! ## Section 1: Transitive closure of views (`FreeingViews.viewsClosure`) -/

private theorem mem_insertBinding {xs : List Formal.Graph.BindingId}
    {b x : Formal.Graph.BindingId} :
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

private theorem nat_beq_true_iff (a b : Nat) : (a == b) = true ↔ a = b := by
  show Nat.beq a b = true ↔ a = b
  rw [Nat.beq_eq]

private theorem nat_list_contains_iff_mem (xs : List Nat) (n : Nat) :
    xs.contains n = true ↔ n ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons h t ih =>
    have hstep : (h :: t).contains n = match n == h with | true => true | false => t.contains n :=
      rfl
    rw [hstep]
    cases heq : (n == h) with
    | true =>
      have hnh : n = h := (nat_beq_true_iff n h).mp heq
      rw [hnh]
      exact ⟨fun _ => List.mem_cons_self .., fun _ => rfl⟩
    | false =>
      have hne : n ≠ h := by
        intro hEq
        have ht : (n == h) = true := (nat_beq_true_iff n h).mpr hEq
        rw [ht] at heq
        cases heq
      constructor
      · intro hmem
        exact List.mem_cons_of_mem h (ih.mp hmem)
      · intro hor
        cases hor with
        | head => exact (hne rfl).elim
        | tail _ ht => exact ih.mpr ht

private def viewEdgeStep (cur : List Formal.Graph.BindingId)
    (pair : Formal.Graph.BindingId × Formal.Graph.BindingId) :
    List Formal.Graph.BindingId :=
  if cur.contains pair.2 then insertBinding cur pair.1 else cur

private theorem viewsClosureStep_eq_foldl (vm : ViewMap)
    (acc : List Formal.Graph.BindingId) :
    viewsClosureStep vm acc = vm.foldl viewEdgeStep acc := rfl

private theorem foldl_viewEdgeStep_extensive (edges : ViewMap)
    (cur : List Formal.Graph.BindingId) {x : Formal.Graph.BindingId}
    (hx : x ∈ cur) :
    x ∈ edges.foldl viewEdgeStep cur := by
  induction edges generalizing cur with
  | nil => exact hx
  | cons pair rest ih =>
    simp only [List.foldl_cons, viewEdgeStep]
    split
    · exact ih (insertBinding cur pair.1) (mem_insertBinding.mpr (Or.inr hx))
    · exact ih cur hx

private theorem foldl_viewEdgeStep_contains (edges : ViewMap)
    (cur : List Formal.Graph.BindingId) {v src : Formal.Graph.BindingId}
    (hsrc : src ∈ cur) (hmem : (v, src) ∈ edges) :
    v ∈ edges.foldl viewEdgeStep cur := by
  induction edges generalizing cur with
  | nil => cases hmem
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    cases hmem with
    | head =>
      have hcont : cur.contains src = true :=
        (nat_list_contains_iff_mem cur src).mpr hsrc
      have hstep : viewEdgeStep cur (v, src) = insertBinding cur v := by
        unfold viewEdgeStep
        rw [hcont]
        rfl
      rw [hstep]
      exact foldl_viewEdgeStep_extensive rest (insertBinding cur v)
        (mem_insertBinding.mpr (Or.inl rfl))
    | tail _ hrest =>
      apply ih (viewEdgeStep cur pair) _ hrest
      unfold viewEdgeStep
      split
      · exact mem_insertBinding.mpr (Or.inr hsrc)
      · exact hsrc

private theorem foldl_viewEdgeStep_mem_subset (edges : ViewMap)
    (cur1 cur2 : List Formal.Graph.BindingId)
    (hsub : ∀ x ∈ cur1, x ∈ cur2)
    {y : Formal.Graph.BindingId}
    (hy : y ∈ edges.foldl viewEdgeStep cur1) :
    y ∈ edges.foldl viewEdgeStep cur2 := by
  induction edges generalizing cur1 cur2 with
  | nil => exact hsub y hy
  | cons pair rest ih =>
    simp only [List.foldl_cons] at hy ⊢
    apply ih (viewEdgeStep cur1 pair) (viewEdgeStep cur2 pair) _ hy
    intro x hx
    unfold viewEdgeStep at hx ⊢
    cases h1 : cur1.contains pair.2 with
    | false =>
      rw [h1] at hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      split
      · exact mem_insertBinding.mpr (Or.inr (hsub x hx))
      · exact hsub x hx
    | true =>
      rw [h1] at hx
      simp only [↓reduceIte] at hx
      have hsrc1 : pair.2 ∈ cur1 := (nat_list_contains_iff_mem cur1 pair.2).mp h1
      have hsrc2 : pair.2 ∈ cur2 := hsub pair.2 hsrc1
      have h2 : cur2.contains pair.2 = true := (nat_list_contains_iff_mem cur2 pair.2).mpr hsrc2
      rw [h2]
      simp only [↓reduceIte]
      rcases mem_insertBinding.mp hx with heq | hx1
      · exact mem_insertBinding.mpr (Or.inl heq)
      · exact mem_insertBinding.mpr (Or.inr (hsub x hx1))

private theorem viewsClosureStep_extensive (vm : ViewMap)
    (acc : List Formal.Graph.BindingId) {x : Formal.Graph.BindingId}
    (hx : x ∈ acc) :
    x ∈ viewsClosureStep vm acc := by
  rw [viewsClosureStep_eq_foldl]
  exact foldl_viewEdgeStep_extensive vm acc hx

private theorem viewsClosureFuel_extensive (vm : ViewMap) (fuel : Nat)
    (acc : List Formal.Graph.BindingId) {x : Formal.Graph.BindingId}
    (hx : x ∈ acc) :
    x ∈ viewsClosureFuel vm fuel acc := by
  induction fuel generalizing acc with
  | zero => exact hx
  | succ k ih =>
    unfold viewsClosureFuel
    dsimp only
    split
    · exact hx
    · exact ih (viewsClosureStep vm acc) (viewsClosureStep_extensive vm acc hx)

/-- 1. Closing an empty view map yields only the owner itself. -/
theorem viewsClosure_empty (owner : Formal.Graph.BindingId) :
    viewsClosure [] owner = [owner] := rfl

/-- 2. One closure step discovers every direct view of any binding already in `acc`. -/
theorem viewsClosureStep_contains_direct (vm : ViewMap)
    (acc : List Formal.Graph.BindingId) (v src : Formal.Graph.BindingId)
    (hsrc : src ∈ acc) (hmem : (v, src) ∈ vm) :
    v ∈ viewsClosureStep vm acc := by
  rw [viewsClosureStep_eq_foldl]
  exact foldl_viewEdgeStep_contains vm acc hsrc hmem

/-- 3. `viewsClosure` contains every direct view of `owner`. -/
theorem viewsClosure_contains_direct (vm : ViewMap)
    (owner v : Formal.Graph.BindingId) (hmem : (v, owner) ∈ vm) :
    v ∈ viewsClosure vm owner := by
  have hv1 : v ∈ viewsClosureStep vm [owner] :=
    viewsClosureStep_contains_direct vm [owner] v owner (List.mem_cons_self ..) hmem
  cases hlen : vm.length with
  | zero =>
    have hnil : vm = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    cases hmem
  | succ k =>
    unfold viewsClosure
    rw [hlen]
    unfold viewsClosureFuel
    dsimp only
    split
    · rename_i heq
      rw [heq] at hv1
      exact hv1
    · exact viewsClosureFuel_extensive vm k (viewsClosureStep vm [owner]) hv1

/-- 4. Any fixpoint of `viewsClosureStep` is closed under one-hop view edges. -/
theorem viewsClosure_step_closed_of_fixpoint (vm : ViewMap)
    (acc : List Formal.Graph.BindingId)
    (hfix : viewsClosureStep vm acc = acc)
    (v src : Formal.Graph.BindingId)
    (hmem : (v, src) ∈ vm) (hsrc : src ∈ acc) :
    v ∈ acc := by
  have hv : v ∈ viewsClosureStep vm acc :=
    viewsClosureStep_contains_direct vm acc v src hsrc hmem
  rw [hfix] at hv
  exact hv

/-- 5. `viewsClosure` contains every two-hop transitive view of `owner`.
    (Holds unconditionally: the single-edge case forces `v2 = v1 = owner`.) -/
theorem viewsClosure_contains_two_hop (vm : ViewMap)
    (owner v1 v2 : Formal.Graph.BindingId)
    (h1 : (v1, owner) ∈ vm) (h2 : (v2, v1) ∈ vm) :
    v2 ∈ viewsClosure vm owner := by
  cases vm with
  | nil => cases h1
  | cons p rest =>
    cases rest with
    | nil =>
      have hp1 : (v1, owner) = p := List.mem_singleton.mp h1
      have hp2 : (v2, v1) = p := List.mem_singleton.mp h2
      have hpair : (v2, v1) = (v1, owner) := hp2.trans hp1.symm
      have hv21 : v2 = v1 := congrArg Prod.fst hpair
      have hv1o : v1 = owner := congrArg Prod.snd hpair
      rw [hv21, hv1o]
      exact viewsClosureFuel_extensive [p] [p].length [owner] (List.mem_cons_self ..)
    | cons q rest2 =>
      let vm' : ViewMap := p :: q :: rest2
      have hv1_s1 : v1 ∈ viewsClosureStep vm' [owner] :=
        viewsClosureStep_contains_direct vm' [owner] v1 owner (List.mem_cons_self ..) h1
      unfold viewsClosure
      change v2 ∈ viewsClosureFuel vm' (rest2.length + 2) [owner]
      unfold viewsClosureFuel
      dsimp only
      split
      · rename_i hs1eq
        rw [hs1eq] at hv1_s1
        have hv1o : v1 = owner := List.mem_singleton.mp hv1_s1
        have h2' : (v2, owner) ∈ vm' := by rw [← hv1o]; exact h2
        have hv2_s1 : v2 ∈ viewsClosureStep vm' [owner] :=
          viewsClosureStep_contains_direct vm' [owner] v2 owner (List.mem_cons_self ..) h2'
        rw [hs1eq] at hv2_s1
        exact hv2_s1
      · have hv2_s2 : v2 ∈ viewsClosureStep vm' (viewsClosureStep vm' [owner]) :=
          viewsClosureStep_contains_direct vm' (viewsClosureStep vm' [owner]) v2 v1 hv1_s1 h2
        unfold viewsClosureFuel
        dsimp only
        split
        · rename_i hs2eq
          rw [hs2eq] at hv2_s2
          exact hv2_s2
        · exact viewsClosureFuel_extensive vm' rest2.length
            (viewsClosureStep vm' (viewsClosureStep vm' [owner])) hv2_s2

/-- 6. Stability at a fixpoint: running `viewsClosureFuel` from an already closed
    set terminates immediately at that set. (General arbitrary-length path
    completeness is proved by `viewsClosureFuel_contains_pathN` and
    `viewsClosure_contains_path_le` below.) -/
theorem viewsClosureFuel_fixed (vm : ViewMap) (fuel : Nat)
    (acc : List Formal.Graph.BindingId)
    (hfix : viewsClosureStep vm acc = acc) :
    viewsClosureFuel vm fuel acc = acc := by
  cases fuel with
  | zero => rfl
  | succ k => simp [viewsClosureFuel, hfix]

/-- 7. One step of view closure is monotone with respect to set inclusion. -/
theorem viewsClosureStep_monotone_mem (vm : ViewMap)
    (acc1 acc2 : List Formal.Graph.BindingId)
    (hsub : ∀ x ∈ acc1, x ∈ acc2)
    {y : Formal.Graph.BindingId}
    (hy : y ∈ viewsClosureStep vm acc1) :
    y ∈ viewsClosureStep vm acc2 := by
  rw [viewsClosureStep_eq_foldl] at hy ⊢
  exact foldl_viewEdgeStep_mem_subset vm acc1 acc2 hsub hy

/-- Indexed transitive view path of length `n` in `vm`: `ViewPathN vm n src dst`
    holds when `dst` is reached from `src` by `n` edges `(next, cur) ∈ vm`. -/
inductive ViewPathN (vm : ViewMap) : Nat → Formal.Graph.BindingId → Formal.Graph.BindingId → Prop where
  | zero (x : Formal.Graph.BindingId) : ViewPathN vm 0 x x
  | succ {n : Nat} {a b c : Formal.Graph.BindingId}
      (hedge : (b, a) ∈ vm) (hrest : ViewPathN vm n b c) :
      ViewPathN vm (n + 1) a c

private theorem viewPathN_closed_mem (vm : ViewMap) (acc : List Formal.Graph.BindingId)
    (hfix : viewsClosureStep vm acc = acc)
    {n : Nat} {a c : Formal.Graph.BindingId}
    (ha : a ∈ acc) (hpath : ViewPathN vm n a c) : c ∈ acc := by
  induction hpath with
  | zero _ => exact ha
  | @succ _ a b _ hedge _ ih =>
    have hb : b ∈ acc := viewsClosure_step_closed_of_fixpoint vm acc hfix b a hedge ha
    exact ih hb

/-- 7a. Arbitrary-length path completeness for `viewsClosureFuel`: any node
    reachable from `acc` along a view chain of length `n ≤ fuel` is discovered. -/
theorem viewsClosureFuel_contains_pathN (vm : ViewMap)
    {n fuel : Nat} (hle : n ≤ fuel)
    (acc : List Formal.Graph.BindingId)
    {a c : Formal.Graph.BindingId}
    (ha : a ∈ acc) (hpath : ViewPathN vm n a c) :
    c ∈ viewsClosureFuel vm fuel acc := by
  induction hpath generalizing fuel acc with
  | zero x =>
    exact viewsClosureFuel_extensive vm fuel acc ha
  | @succ m a b c hedge hrest ih =>
    cases fuel with
    | zero => cases hle
    | succ k =>
      unfold viewsClosureFuel
      dsimp only
      split
      · rename_i hfix
        have hb : b ∈ acc := viewsClosure_step_closed_of_fixpoint vm acc hfix b a hedge ha
        exact viewPathN_closed_mem vm acc hfix hb hrest
      · have hb : b ∈ viewsClosureStep vm acc :=
          viewsClosureStep_contains_direct vm acc b a ha hedge
        exact ih (Nat.le_of_succ_le_succ hle) (viewsClosureStep vm acc) hb

/-- 7b. General path completeness for `viewsClosure`: every view reachable from
    `owner` via any path of length `n ≤ vm.length` (covering all simple paths in
    `vm`) is included in `viewsClosure vm owner`. -/
theorem viewsClosure_contains_path_le (vm : ViewMap) (owner v : Formal.Graph.BindingId)
    {n : Nat} (hle : n ≤ vm.length) (hpath : ViewPathN vm n owner v) :
    v ∈ viewsClosure vm owner :=
  viewsClosureFuel_contains_pathN vm hle [owner] (List.mem_cons_self ..) hpath

/-! ## Section 2: Call-graph monotonicity and fixpoint properties (`WriteProof`) -/

/-- Pointwise preorder on call-graph summary tables (reflexive and transitive up
    to list-membership equivalence on `writtenParams`). -/
def SummariesLe (a b : List WriteSummary) : Prop :=
  a.length = b.length ∧
  ∀ i : Nat, WriteSummary.le
    (listGetD a i WriteSummary.empty)
    (listGetD b i WriteSummary.empty)

/-- 8. `SummariesLe` is reflexive. -/
theorem summariesLe_refl (s : List WriteSummary) : SummariesLe s s :=
  ⟨rfl, fun _ => Formal.Proofs.WriteProof.summary_le_refl _⟩

/-- 9. `SummariesLe` is transitive. -/
theorem summariesLe_trans {a b c : List WriteSummary}
    (hab : SummariesLe a b) (hbc : SummariesLe b c) :
    SummariesLe a c :=
  ⟨hab.1.trans hbc.1,
   fun i => Formal.Proofs.WriteProof.summary_le_trans (hab.2 i) (hbc.2 i)⟩

/-- 10. `propagateStep` produces a table of length `min bodies.length summaries.length`. -/
theorem propagateStep_length (bodies : List FnBody) (summaries : List WriteSummary) :
    (propagateStep bodies summaries).length = min bodies.length summaries.length := by
  unfold propagateStep
  rw [List.length_map, List.length_zip]

private theorem listGetD_map_zip_extensive (allSum : List WriteSummary)
    (bodies : List FnBody) (summaries : List WriteSummary)
    (hlen : bodies.length = summaries.length) (i : Nat) :
    WriteSummary.le (listGetD summaries i WriteSummary.empty)
      (listGetD ((bodies.zip summaries).map (fun (b, cur) => propagateOne allSum cur b))
        i WriteSummary.empty) := by
  induction bodies generalizing summaries i with
  | nil =>
    cases summaries with
    | nil => exact Formal.Proofs.WriteProof.summary_le_refl _
    | cons _ _ => cases hlen
  | cons b bs ih =>
    cases summaries with
    | nil => cases hlen
    | cons s ss =>
      cases i with
      | zero =>
        exact Formal.Proofs.WriteProof.propagateOne_extensive allSum s b
      | succ k =>
        exact ih ss (Nat.succ.inj hlen) k

/-- 11. One call-graph propagation step never shrinks any function's summary. -/
theorem propagateStep_extensive (bodies : List FnBody) (summaries : List WriteSummary)
    (hlen : bodies.length = summaries.length) :
    SummariesLe summaries (propagateStep bodies summaries) := by
  refine ⟨?_, ?_⟩
  · rw [propagateStep_length, hlen, Nat.min_self]
  · intro i
    exact listGetD_map_zip_extensive summaries bodies summaries hlen i

/-- 12. `propagateFuel` preserves the summary table length whenever it matches `bodies`. -/
theorem propagateFuel_preserves_length (bodies : List FnBody) (fuel : Nat)
    (summaries : List WriteSummary)
    (hlen : bodies.length = summaries.length) :
    (propagateFuel bodies fuel summaries).length = summaries.length := by
  induction fuel generalizing summaries with
  | zero => rfl
  | succ k ih =>
    unfold propagateFuel
    dsimp only
    have hnext : (propagateStep bodies summaries).length = summaries.length := by
      rw [propagateStep_length, hlen, Nat.min_self]
    split
    · rfl
    · rw [ih (propagateStep bodies summaries) (hlen.trans hnext.symm)]
      exact hnext

/-- 13. Fuel-bounded call-graph propagation is extensive across every function. -/
theorem propagateFuel_extensive (bodies : List FnBody) (fuel : Nat)
    (summaries : List WriteSummary)
    (hlen : bodies.length = summaries.length) :
    SummariesLe summaries (propagateFuel bodies fuel summaries) := by
  induction fuel generalizing summaries with
  | zero => exact summariesLe_refl summaries
  | succ k ih =>
    unfold propagateFuel
    dsimp only
    have hnext : (propagateStep bodies summaries).length = summaries.length := by
      rw [propagateStep_length, hlen, Nat.min_self]
    split
    · exact summariesLe_refl summaries
    · exact summariesLe_trans
        (propagateStep_extensive bodies summaries hlen)
        (ih (propagateStep bodies summaries) (hlen.trans hnext.symm))

/-- 14. Running `propagateFuel` from a fixpoint leaves the summary table unchanged. -/
theorem propagateFuel_fixed (bodies : List FnBody) (fuel : Nat)
    (summaries : List WriteSummary)
    (hfix : propagateStep bodies summaries = summaries) :
    propagateFuel bodies fuel summaries = summaries := by
  cases fuel with
  | zero => rfl
  | succ k => simp [propagateFuel, hfix]

/-- 15. `pureAllows` is antitone: if a larger summary satisfies a `pure` contract,
    every smaller summary satisfies it too. -/
theorem pureAllows_antitone {a b : WriteSummary}
    (hle : WriteSummary.le a b)
    (hb : pureAllows b = true) :
    pureAllows a = true := by
  have ⟨hunk, hrecv, hparams⟩ :=
    (Formal.Proofs.WriteProof.pureAllows_iff b).mp hb
  refine (Formal.Proofs.WriteProof.pureAllows_iff a).mpr ⟨?_, ?_, ?_⟩
  · cases ha : a.unknownExternal with
    | false => rfl
    | true =>
      have ht := hle.2.2 ha
      rw [hunk] at ht
      cases ht
  · cases ha : a.writesReceiver with
    | false => rfl
    | true =>
      have ht := hle.2.1 ha
      rw [hrecv] at ht
      cases ht
  · cases ha : a.writtenParams with
    | nil => rfl
    | cons i is =>
      have hi : i ∈ a.writtenParams := by simp [ha]
      simpa [hparams] using hle.1 i hi

/-! ### Full monotonicity of `propagateStep` in the summary table -/

private theorem insertNat_mem_iff_local (xs : List Nat) (n x : Nat) :
    x ∈ insertNat xs n ↔ x = n ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons hd tl ih =>
    unfold insertNat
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

private theorem unionNat_mem_iff (a b : List Nat) (x : Nat) :
    x ∈ unionNat a b ↔ x ∈ a ∨ x ∈ b := by
  unfold unionNat
  induction b generalizing a with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, insertNat_mem_iff_local, List.mem_cons]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)
    · rintro (ha | (hxk | hks))
      · exact Or.inl (Or.inr ha)
      · exact Or.inl (Or.inl hxk)
      · exact Or.inr hks

private def recordOneOrigin (acc : WriteSummary) (o : Origin) : WriteSummary :=
  match o with
  | .owned _ => acc
  | .borrowedParam i => { acc with writtenParams := insertNat acc.writtenParams i }
  | .borrowedReceiver => { acc with writesReceiver := true }
  | .unknownExternal => { acc with unknownExternal := true }

private theorem recordWriteOrigins_spec (s : WriteSummary) (os : OriginSet) :
    (∀ i, i ∈ (recordWriteOrigins s os).writtenParams ↔
      i ∈ s.writtenParams ∨ Origin.borrowedParam i ∈ os) ∧
    ((recordWriteOrigins s os).writesReceiver = true ↔
      s.writesReceiver = true ∨ Origin.borrowedReceiver ∈ os) ∧
    ((recordWriteOrigins s os).unknownExternal = true ↔
      s.unknownExternal = true ∨ Origin.unknownExternal ∈ os) := by
  have hfold : ∀ (l : OriginSet) (acc : WriteSummary),
      (∀ i, i ∈ (l.foldl recordOneOrigin acc).writtenParams ↔
        i ∈ acc.writtenParams ∨ Origin.borrowedParam i ∈ l) ∧
      ((l.foldl recordOneOrigin acc).writesReceiver = true ↔
        acc.writesReceiver = true ∨ Origin.borrowedReceiver ∈ l) ∧
      ((l.foldl recordOneOrigin acc).unknownExternal = true ↔
        acc.unknownExternal = true ∨ Origin.unknownExternal ∈ l) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨fun _ => by simp, by simp, by simp⟩
    | cons o rest ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      have hrec := ih (recordOneOrigin acc o)
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hrec.1 i]
        cases o with
        | owned _ => simp [recordOneOrigin]
        | borrowedParam j =>
          simp only [recordOneOrigin, insertNat_mem_iff_local]
          constructor
          · rintro ((h1 | h2) | h3)
            · exact Or.inr (Or.inl (congrArg Origin.borrowedParam h1))
            · exact Or.inl h2
            · exact Or.inr (Or.inr h3)
          · rintro (h1 | (h2 | h3))
            · exact Or.inl (Or.inr h1)
            · exact Or.inl (Or.inl (Origin.borrowedParam.inj h2))
            · exact Or.inr h3
        | borrowedReceiver => simp [recordOneOrigin]
        | unknownExternal => simp [recordOneOrigin]
      · rw [hrec.2.1]
        cases o with
        | owned _ => simp [recordOneOrigin]
        | borrowedParam _ => simp [recordOneOrigin]
        | borrowedReceiver => simp [recordOneOrigin]
        | unknownExternal => simp [recordOneOrigin]
      · rw [hrec.2.2]
        cases o with
        | owned _ => simp [recordOneOrigin]
        | borrowedParam _ => simp [recordOneOrigin]
        | borrowedReceiver => simp [recordOneOrigin]
        | unknownExternal => simp [recordOneOrigin]
  exact hfold os s

private theorem recordWriteOrigins_monotone {s1 s2 : WriteSummary} (os : OriginSet)
    (hle : WriteSummary.le s1 s2) :
    WriteSummary.le (recordWriteOrigins s1 os) (recordWriteOrigins s2 os) := by
  have h1 := recordWriteOrigins_spec s1 os
  have h2 := recordWriteOrigins_spec s2 os
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (h2.1 i).mpr (((h1.1 i).mp hi).elim (fun hs => Or.inl (hle.1 i hs)) Or.inr)
  · intro hr
    exact h2.2.1.mpr ((h1.2.1.mp hr).elim (fun hs => Or.inl (hle.2.1 hs)) Or.inr)
  · intro hu
    exact h2.2.2.mpr ((h1.2.2.mp hu).elim (fun hs => Or.inl (hle.2.2 hs)) Or.inr)

private theorem foldl_record_spec (argOrigins : List OriginSet) (ps : List Nat)
    (acc : WriteSummary) :
    (∀ i, i ∈ (ps.foldl (fun s pIdx =>
        recordWriteOrigins s (listGetD argOrigins pIdx [])) acc).writtenParams ↔
      i ∈ acc.writtenParams ∨ ∃ p ∈ ps, Origin.borrowedParam i ∈ listGetD argOrigins p []) ∧
    ((ps.foldl (fun s pIdx =>
        recordWriteOrigins s (listGetD argOrigins pIdx [])) acc).writesReceiver = true ↔
      acc.writesReceiver = true ∨ ∃ p ∈ ps, Origin.borrowedReceiver ∈ listGetD argOrigins p []) ∧
    ((ps.foldl (fun s pIdx =>
        recordWriteOrigins s (listGetD argOrigins pIdx [])) acc).unknownExternal = true ↔
      acc.unknownExternal = true ∨ ∃ p ∈ ps, Origin.unknownExternal ∈ listGetD argOrigins p []) := by
  induction ps generalizing acc with
  | nil => exact ⟨fun _ => by simp, by simp, by simp⟩
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hrec := ih (recordWriteOrigins acc (listGetD argOrigins p []))
    have hstep := recordWriteOrigins_spec acc (listGetD argOrigins p [])
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hrec.1 i, hstep.1 i]
      constructor
      · rintro ((ha | hp) | ⟨q, hq, hiq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p, List.mem_cons_self .., hp⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hiq⟩
      · rintro (ha | ⟨q, hq, hiq⟩)
        · exact Or.inl (Or.inl ha)
        · cases hq with
          | head => exact Or.inl (Or.inr hiq)
          | tail _ hqt => exact Or.inr ⟨q, hqt, hiq⟩
    · rw [hrec.2.1, hstep.2.1]
      constructor
      · rintro ((ha | hp) | ⟨q, hq, hiq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p, List.mem_cons_self .., hp⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hiq⟩
      · rintro (ha | ⟨q, hq, hiq⟩)
        · exact Or.inl (Or.inl ha)
        · cases hq with
          | head => exact Or.inl (Or.inr hiq)
          | tail _ hqt => exact Or.inr ⟨q, hqt, hiq⟩
    · rw [hrec.2.2, hstep.2.2]
      constructor
      · rintro ((ha | hp) | ⟨q, hq, hiq⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨p, List.mem_cons_self .., hp⟩
        · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hiq⟩
      · rintro (ha | ⟨q, hq, hiq⟩)
        · exact Or.inl (Or.inl ha)
        · cases hq with
          | head => exact Or.inl (Or.inr hiq)
          | tail _ hqt => exact Or.inr ⟨q, hqt, hiq⟩

private theorem applyCall_monotone {sums1 sums2 : List WriteSummary}
    {acc1 acc2 : WriteSummary} (c : CallSite)
    (hsums : SummariesLe sums1 sums2)
    (hacc : WriteSummary.le acc1 acc2) :
    WriteSummary.le (applyCall sums1 acc1 c) (applyCall sums2 acc2 c) := by
  unfold applyCall
  cases hcal : c.callee with
  | none =>
    exact ⟨hacc.1, hacc.2.1, fun _ => rfl⟩
  | some cid =>
    dsimp only
    let cs1 := listGetD sums1 cid WriteSummary.empty
    let cs2 := listGetD sums2 cid WriteSummary.empty
    have hcs : WriteSummary.le cs1 cs2 := hsums.2 cid
    let a1 := cs1.writtenParams.foldl
      (fun s pIdx => recordWriteOrigins s (listGetD c.argOrigins pIdx [])) acc1
    let a2 := cs2.writtenParams.foldl
      (fun s pIdx => recordWriteOrigins s (listGetD c.argOrigins pIdx [])) acc2
    have ha : WriteSummary.le a1 a2 := by
      have hs1 := foldl_record_spec c.argOrigins cs1.writtenParams acc1
      have hs2 := foldl_record_spec c.argOrigins cs2.writtenParams acc2
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        exact (hs2.1 i).mpr (((hs1.1 i).mp hi).elim
          (fun h => Or.inl (hacc.1 i h))
          (fun ⟨p, hp, ho⟩ => Or.inr ⟨p, hcs.1 p hp, ho⟩))
      · intro hr
        exact hs2.2.1.mpr ((hs1.2.1.mp hr).elim
          (fun h => Or.inl (hacc.2.1 h))
          (fun ⟨p, hp, ho⟩ => Or.inr ⟨p, hcs.1 p hp, ho⟩))
      · intro hu
        exact hs2.2.2.mpr ((hs1.2.2.mp hu).elim
          (fun h => Or.inl (hacc.2.2 h))
          (fun ⟨p, hp, ho⟩ => Or.inr ⟨p, hcs.1 p hp, ho⟩))
    let b1 :=
      if cs1.writesReceiver then
        match c.recvOrigins with
        | some os => recordWriteOrigins a1 os
        | none => a1
      else a1
    let b2 :=
      if cs2.writesReceiver then
        match c.recvOrigins with
        | some os => recordWriteOrigins a2 os
        | none => a2
      else a2
    have hb : WriteSummary.le b1 b2 := by
      show WriteSummary.le
        (if cs1.writesReceiver then
          match c.recvOrigins with | some os => recordWriteOrigins a1 os | none => a1
         else a1)
        (if cs2.writesReceiver then
          match c.recvOrigins with | some os => recordWriteOrigins a2 os | none => a2
         else a2)
      cases hr1 : cs1.writesReceiver with
      | false =>
        cases hr2 : cs2.writesReceiver with
        | false => exact ha
        | true =>
          cases c.recvOrigins with
          | none => exact ha
          | some os =>
            have hspec := recordWriteOrigins_spec a2 os
            exact ⟨fun i hi => (hspec.1 i).mpr (Or.inl (ha.1 i hi)),
                   fun hr => hspec.2.1.mpr (Or.inl (ha.2.1 hr)),
                   fun hu => hspec.2.2.mpr (Or.inl (ha.2.2 hu))⟩
      | true =>
        have hr2 : cs2.writesReceiver = true := hcs.2.1 hr1
        rw [hr2]
        cases c.recvOrigins with
        | none => exact ha
        | some os => exact recordWriteOrigins_monotone os ha
    show WriteSummary.le
      (if cs1.unknownExternal then { b1 with unknownExternal := true } else b1)
      (if cs2.unknownExternal then { b2 with unknownExternal := true } else b2)
    cases hu1 : cs1.unknownExternal with
    | false =>
      cases hu2 : cs2.unknownExternal with
      | false => exact hb
      | true => exact ⟨hb.1, hb.2.1, fun _ => rfl⟩
    | true =>
      have hu2 : cs2.unknownExternal = true := hcs.2.2 hu1
      rw [hu2]
      exact ⟨hb.1, hb.2.1, fun _ => rfl⟩

private theorem join_monotone {a1 a2 b1 b2 : WriteSummary}
    (ha : WriteSummary.le a1 a2) (hb : WriteSummary.le b1 b2) :
    WriteSummary.le (WriteSummary.join a1 b1) (WriteSummary.join a2 b2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact (unionNat_mem_iff _ _ i).mpr (((unionNat_mem_iff _ _ i).mp hi).elim
      (fun h => Or.inl (ha.1 i h)) (fun h => Or.inr (hb.1 i h)))
  · intro hr
    simp only [WriteSummary.join, Bool.or_eq_true] at hr ⊢
    exact hr.elim (fun h => Or.inl (ha.2.1 h)) (fun h => Or.inr (hb.2.1 h))
  · intro hu
    simp only [WriteSummary.join, Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun h => Or.inl (ha.2.2 h)) (fun h => Or.inr (hb.2.2 h))

private theorem foldl_applyCall_monotone {sums1 sums2 : List WriteSummary}
    (hsums : SummariesLe sums1 sums2) (calls : List CallSite)
    {a1 a2 : WriteSummary} (ha : WriteSummary.le a1 a2) :
    WriteSummary.le (calls.foldl (applyCall sums1) a1)
      (calls.foldl (applyCall sums2) a2) := by
  induction calls generalizing a1 a2 with
  | nil => exact ha
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ih (applyCall_monotone c hsums ha)

private theorem propagateOne_monotone {sums1 sums2 : List WriteSummary}
    {cur1 cur2 : WriteSummary} (b : FnBody)
    (hsums : SummariesLe sums1 sums2)
    (hcur : WriteSummary.le cur1 cur2) :
    WriteSummary.le (propagateOne sums1 cur1 b) (propagateOne sums2 cur2 b) :=
  foldl_applyCall_monotone hsums b.calls
    (join_monotone hcur (Formal.Proofs.WriteProof.summary_le_refl b.direct))

private theorem listGetD_map_zip_monotone {all1 all2 : List WriteSummary}
    (halls : SummariesLe all1 all2)
    (bodies : List FnBody) (s1 s2 : List WriteSummary)
    (hs : SummariesLe s1 s2) (i : Nat) :
    WriteSummary.le
      (listGetD ((bodies.zip s1).map (fun (b, cur) => propagateOne all1 cur b))
        i WriteSummary.empty)
      (listGetD ((bodies.zip s2).map (fun (b, cur) => propagateOne all2 cur b))
        i WriteSummary.empty) := by
  induction bodies generalizing s1 s2 i with
  | nil => exact Formal.Proofs.WriteProof.summary_le_refl _
  | cons b bs ih =>
    cases s1 with
    | nil =>
      cases s2 with
      | nil => exact Formal.Proofs.WriteProof.summary_le_refl _
      | cons _ _ => cases hs.1
    | cons x xs =>
      cases s2 with
      | nil => cases hs.1
      | cons y ys =>
        cases i with
        | zero =>
          exact propagateOne_monotone b halls (hs.2 0)
        | succ k =>
          apply ih xs ys ⟨Nat.succ.inj hs.1, fun j => hs.2 (j + 1)⟩ k

/-- 16. `propagateStep` is monotone across the entire call-graph summary table. -/
theorem propagateStep_monotone (bodies : List FnBody)
    {s1 s2 : List WriteSummary} (hle : SummariesLe s1 s2) :
    SummariesLe (propagateStep bodies s1) (propagateStep bodies s2) := by
  refine ⟨?_, ?_⟩
  · rw [propagateStep_length, propagateStep_length, hle.1]
  · intro i
    exact listGetD_map_zip_monotone hle bodies s1 s2 hle i

/-! ## Section 3: Algebraic properties of recursive layout (`LayoutRec`) -/

private theorem size_add_ne_dynamic {a b : Size}
    (ha : a ≠ .dynamic) (hb : b ≠ .dynamic) :
    Size.add a b ≠ .dynamic := by
  cases a with
  | unknown => simp [Size.add]
  | dynamic => exact (ha rfl).elim
  | fixed x =>
    cases b with
    | unknown => simp [Size.add]
    | dynamic => exact (hb rfl).elim
    | fixed y =>
      simp only [Size.add]
      split <;> simp

private theorem size_max_ne_dynamic {a b : Size}
    (ha : a ≠ .dynamic) (hb : b ≠ .dynamic) :
    Size.max a b ≠ .dynamic := by
  cases a with
  | unknown => simp [Size.max]
  | dynamic => exact (ha rfl).elim
  | fixed x =>
    cases b with
    | unknown => simp [Size.max]
    | dynamic => exact (hb rfl).elim
    | fixed y => simp [Size.max]

private theorem foldl_size_max_ne_dynamic (xs : List Size) (acc : Size)
    (hacc : acc ≠ .dynamic) (hxs : ∀ x ∈ xs, x ≠ .dynamic) :
    xs.foldl (fun a p => Size.max a p) acc ≠ .dynamic := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (Size.max acc x)
      (size_max_ne_dynamic hacc (hxs x (List.mem_cons_self ..)))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

mutual
  private theorem measureTy_ne_dynamic_of_static :
      ∀ (t : TyDesc), t.isStatic = true → measureTy t ≠ .dynamic
    | .unit, _ => by simp [measureTy]
    | .bool, _ => by simp [measureTy]
    | .char, _ => by simp [measureTy]
    | .int 1, _ => by simp [measureTy]
    | .int 2, _ => by simp [measureTy]
    | .int 4, _ => by simp [measureTy]
    | .int 8, _ => by simp [measureTy]
    | .int 16, _ => by simp [measureTy]
    | .int 0, _ | .int 3, _ | .int 5, _ | .int 6, _ | .int 7, _
    | .int 9, _ | .int 10, _ | .int 11, _ | .int 12, _ | .int 13, _
    | .int 14, _ | .int 15, _ | .int (_ + 17), _ => by simp [measureTy]
    | .float 4, _ => by simp [measureTy]
    | .float 8, _ => by simp [measureTy]
    | .float 0, _ | .float 1, _ | .float 2, _ | .float 3, _
    | .float 5, _ | .float 6, _ | .float 7, _ | .float (_ + 9), _ => by simp [measureTy]
    | .decimal, _ => by simp [measureTy]
    | .handle, _ => by simp [measureTy]
    | .resource, _ => by simp [measureTy]
    | .cause, _ => by simp [measureTy]
    | .dynamic, h => by simp [TyDesc.isStatic] at h
    | .optional inner, h => by
      have hi := measureTy_ne_dynamic_of_static inner h
      simp only [measureTy]
      cases hm : measureTy inner with
      | unknown => simp [optionalSize, Size.add]
      | dynamic => exact (hi hm).elim
      | fixed n =>
        simp only [optionalSize]
        split <;> simp
    | .record fields, h => measureFields_ne_dynamic_of_static fields h
    | .enumTy variants, h => by
      simp only [measureTy, enumSize]
      apply size_add_ne_dynamic
      · exact foldl_size_max_ne_dynamic (measureVariants variants) (.fixed 0)
          (by simp) (measureVariants_ne_dynamic_of_static variants h)
      · simp
    | .unknown, _ => by simp [measureTy]

  private theorem measureFields_ne_dynamic_of_static :
      ∀ (fs : List TyDesc), fieldsAreStatic fs = true → measureFields fs ≠ .dynamic
    | [], _ => by simp [measureFields]
    | f :: rest, h => by
      simp only [fieldsAreStatic, Bool.and_eq_true] at h
      exact size_add_ne_dynamic
        (measureTy_ne_dynamic_of_static f h.1)
        (measureFields_ne_dynamic_of_static rest h.2)

  private theorem measureVariants_ne_dynamic_of_static :
      ∀ (vs : List (List TyDesc)), variantsAreStatic vs = true →
        ∀ (s : Size), s ∈ measureVariants vs → s ≠ .dynamic
    | [], _, _, h => by cases h
    | v :: rest, hv, s, h => by
      simp only [variantsAreStatic, Bool.and_eq_true] at hv
      simp only [measureVariants, List.mem_cons] at h
      cases h with
      | inl heq =>
        rw [heq]
        exact measureFields_ne_dynamic_of_static v hv.1
      | inr hrest =>
        exact measureVariants_ne_dynamic_of_static rest hv.2 s hrest
end

/-- `Size.add` is associative on non-dynamic sizes (`.fixed` and `.unknown`).
    Note: with `.dynamic` plus `u64` overflow, associativity fails because
    `(.fixed maxU64 + .fixed 1) + .dynamic = .unknown ≠ .dynamic`. -/
private theorem size_add_assoc_no_dynamic {a b c : Size}
    (ha : a ≠ .dynamic) (hb : b ≠ .dynamic) (hc : c ≠ .dynamic) :
    Size.add (Size.add a b) c = Size.add a (Size.add b c) := by
  cases a with
  | unknown => cases b <;> cases c <;> rfl
  | dynamic => exact (ha rfl).elim
  | fixed x =>
    cases b with
    | unknown => cases c <;> rfl
    | dynamic => exact (hb rfl).elim
    | fixed y =>
      cases c with
      | unknown =>
        simp only [Size.add]
        split <;> rfl
      | dynamic => exact (hc rfl).elim
      | fixed z =>
        simp only [Size.add]
        by_cases hxy : x + y ≤ maxU64
        · rw [ite_eq_left hxy]
          by_cases hyz : y + z ≤ maxU64
          · rw [ite_eq_left hyz]
            simp only [Nat.add_assoc]
          · rw [ite_eq_right hyz]
            have hnot : ¬ x + y + z ≤ maxU64 := by
              intro hle
              exact hyz (Nat.le_trans
                (by rw [Nat.add_assoc]; exact Nat.le_add_left (y + z) x) hle)
            simp only [ite_eq_right hnot]
        · rw [ite_eq_right hxy]
          by_cases hyz : y + z ≤ maxU64
          · rw [ite_eq_left hyz]
            have hnot : ¬ x + (y + z) ≤ maxU64 := by
              intro hle
              exact hxy (Nat.le_trans
                (by rw [← Nat.add_assoc]; exact Nat.le_add_right (x + y) z) hle)
            simp only [ite_eq_right hnot]
          · rw [ite_eq_right hyz]

/-- 17. `measureFields` always produces a valid (non-overflowing) size. -/
theorem measureFields_valid (fs : List TyDesc) : (measureFields fs).Valid := by
  cases fs with
  | nil => exact Nat.zero_le maxU64
  | cons f rest =>
    exact Formal.Proofs.Layout.size_add_valid (measureTy f) (measureFields rest)

/-- 18. Field measurement distributes over list concatenation via `Size.add`
    for static (non-dynamic) field lists. -/
theorem measureFields_append (xs ys : List TyDesc)
    (hxs : fieldsAreStatic xs = true) (hys : fieldsAreStatic ys = true) :
    measureFields (xs ++ ys) = Size.add (measureFields xs) (measureFields ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, measureFields]
    exact (Formal.Proofs.Layout.size_add_zero_left (measureFields ys)
      (measureFields_valid ys)).symm
  | cons x rest ih =>
    simp only [fieldsAreStatic, Bool.and_eq_true] at hxs
    simp only [List.cons_append, measureFields, ih hxs.2]
    exact (size_add_assoc_no_dynamic
      (measureTy_ne_dynamic_of_static x hxs.1)
      (measureFields_ne_dynamic_of_static rest hxs.2)
      (measureFields_ne_dynamic_of_static ys hys)).symm

/-- 19. A two-field record's size is the `Size.add` of its two field sizes. -/
theorem measureTy_record_pair (a b : TyDesc) :
    measureTy (.record [a, b]) = Size.add (measureTy a) (measureTy b) := by
  change Size.add (measureTy a) (Size.add (measureTy b) (.fixed 0)) =
    Size.add (measureTy a) (measureTy b)
  rw [Formal.Proofs.Layout.size_add_comm (measureTy b) (.fixed 0)]
  rw [Formal.Proofs.Layout.size_add_zero_left (measureTy b)
    (Formal.Proofs.LayoutRec.measureTy_valid b)]

/-- 20. A fixed-size non-empty field list is at least as large as its fixed-size head. -/
theorem measureFields_ge_head (f : TyDesc) (rest : List TyDesc) (n k : Nat)
    (h : measureFields (f :: rest) = .fixed n)
    (hf : measureTy f = .fixed k) :
    k ≤ n := by
  simp only [measureFields, hf] at h
  cases hrest : measureFields rest with
  | unknown =>
    rw [hrest] at h
    simp [Size.add] at h
  | dynamic =>
    rw [hrest] at h
    simp [Size.add] at h
  | fixed m =>
    rw [hrest] at h
    simp only [Size.add] at h
    split at h
    · have hsum : k + m = n := Size.fixed.inj h
      rw [← hsum]
      exact Nat.le_add_right k m
    · simp at h

private theorem sequenceOptions_fieldOffsetsFrom_prefix_fixed
    (start : Option Nat) (sizes : List Size) (os : List Nat)
    (h : sequenceOptions (fieldOffsetsFrom start sizes) = some os)
    (i : Nat) (hi : i + 1 < sizes.length) :
    ∃ n, listAt? sizes i = some (.fixed n) := by
  induction sizes generalizing start os i with
  | nil => simp at hi
  | cons s rest ih =>
    cases start with
    | none =>
      simp [fieldOffsetsFrom, sequenceOptions] at h
    | some base =>
      simp only [fieldOffsetsFrom, sequenceOptions] at h
      cases hrest : sequenceOptions (fieldOffsetsFrom (nextOffset base s) rest) with
      | none =>
        rw [hrest] at h
        simp at h
      | some ns =>
        cases i with
        | zero =>
          cases rest with
          | nil => simp at hi
          | cons s2 rest2 =>
            cases s with
            | fixed n => exact ⟨n, rfl⟩
            | dynamic =>
              simp [nextOffset, fieldOffsetsFrom, sequenceOptions] at hrest
            | unknown =>
              simp [nextOffset, fieldOffsetsFrom, sequenceOptions] at hrest
        | succ k =>
          have hk : k + 1 < rest.length := Nat.lt_of_succ_lt_succ hi
          exact ih (nextOffset base s) ns hrest k hk

/-- 21. Whenever `recordOffsets fs = some os`, every field strictly before the last
    has a known `.fixed` size. (The final field's offset depends only on preceding
    fields; see `recordOffsets_unknown_last_witness`.) -/
theorem recordOffsets_some_implies_prefix_known (fs : List TyDesc) (os : List Nat)
    (h : recordOffsets fs = some os) (i : Nat) (hi : i + 1 < fs.length) :
    ∃ n, listAt? (fs.map measureTy) i = some (.fixed n) := by
  unfold recordOffsets fieldOffsets at h
  have hi' : i + 1 < (fs.map measureTy).length := by
    rw [List.length_map]
    exact hi
  exact sequenceOptions_fieldOffsetsFrom_prefix_fixed (some 0) (fs.map measureTy) os h i hi'

private theorem sequenceOptions_fieldOffsetsFrom_unknown_not_last
    (start : Option Nat) (pre : List Size) (s g : Size) (post : List Size)
    (hunk : s = .unknown) :
    sequenceOptions (fieldOffsetsFrom start (pre ++ s :: g :: post)) = none := by
  induction pre generalizing start with
  | nil =>
    cases start with
    | none => simp [fieldOffsetsFrom, sequenceOptions]
    | some base =>
      simp [hunk, fieldOffsetsFrom, nextOffset, sequenceOptions]
  | cons p ps ih =>
    cases start with
    | none => simp [fieldOffsetsFrom, sequenceOptions]
    | some base =>
      simp only [List.cons_append, fieldOffsetsFrom, sequenceOptions]
      rw [ih (nextOffset base p)]

/-- 22. Any `.unknown`-sized field that is followed by at least one more field
    forces `recordOffsets` to return `none`. -/
theorem measureTy_unknown_not_last_yields_offsets_none
    (pre : List TyDesc) (f g : TyDesc) (post : List TyDesc)
    (hunk : measureTy f = .unknown) :
    recordOffsets (pre ++ f :: g :: post) = none := by
  unfold recordOffsets fieldOffsets
  simp only [List.map_append, List.map_cons]
  exact sequenceOptions_fieldOffsetsFrom_unknown_not_last (some 0)
    (pre.map measureTy) (measureTy f) (measureTy g) (post.map measureTy) hunk

/-- 23. Tightness witness for theorems 21–22: in `type_sizes.rs`, a field's offset
    depends only on the sum of preceding fields, so a trailing `.unknown` field still
    receives a concrete offset, whereas a non-trailing `.unknown` field yields `none`. -/
theorem recordOffsets_unknown_last_witness :
    recordOffsets [.unknown] = some [0] ∧
    recordOffsets [.bool, .unknown] = some [0, 1] ∧
    recordOffsets [.unknown, .bool] = none := by
  decide

end Formal.Proofs.MetaProperties
