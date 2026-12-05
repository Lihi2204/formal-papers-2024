module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01057.ParameterizedDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized DP for Minimum Vertex Cover Knapsack

Formalization of Theorem `\label{minvckparameterzied}` (Section 5, lines 1223–1228) of Dey, Hota,
Kolay, and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`).

Every minimum-cardinality vertex cover `U` of `G` restricts at every nice-tree node `T` to a
subgraph cover whose forgotten part `U \ T.bag` achieves the minimum possible cardinality
`minVCCard G T (U ∩ T.bag)`. Filtering the dual DP tables to minimum-cardinality covers yields
exact soundness and completeness for `\minimumvcknapsack` in
`2^{O(tw)} · (|V| + 1) · (min{s, d} + 1)^2` operations (strictly refining `4^{O(tw)}`).

## Main definitions

* `minVCCard`: minimum forgotten-vertex cover cardinality per bag subset.
* `minVCKWeightTable`, `minVCKValueTable`, `minVCKDPSolve`: dual DP tables and solver for
  `\minimumvcknapsack`.

## Main results

* `minVCCard_spec`, `minVCKWeightTable_spec`, `minVCKValueTable_spec`: exact specifications.
* `minVCKDPSolve_eq_true_iff`, `minVCK_treewidth_algorithm`: Theorem `\label{minvckparameterzied}`.
-/

public section

namespace Papers.arxiv_2406_01057

open SimpleGraph SimpleGraph.NiceTree

/-! ### Section 5: Theorem `\label{minvckparameterzied}` (`\minimumvcknapsack`) -/

section MinVCKnapsackDP

variable {V : Type*} [DecidableEq V]

/-- Minimum cardinality of `U \ T.bag` over all subgraph vertex covers `U` of `G_T` with
`U ∩ T.bag = S`. -/
@[expose] def minVCCard (G : SimpleGraph V) [DecidableRel G.Adj] :
    NiceTree V → Finset V → Option ℕ
  | .leaf, S => if S = ∅ then some 0 else none
  | .introduce v child, S =>
    if v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S then minVCCard G child (S.erase v) else none
  | .forget v child, S =>
    optMin (minVCCard G child S) ((minVCCard G child (insert v S)).map (· + 1))
  | .join left right, S =>
    optAdd (minVCCard G left S) (minVCCard G right S)

private lemma introduce_subgraphVC_lift {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) (hsep : ∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag)
    {S U' : Finset V} (hcov : v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S)
    (hU' : IsSubgraphVC G child.subtreeVerts U') (hU'bag : U' ∩ child.bag = S.erase v) :
    let U := if v ∈ S then insert v U' else U'
    IsSubgraphVC G (insert v child.subtreeVerts) U ∧
      U ∩ insert v child.bag = S ∧ U \ insert v child.bag = U' \ child.bag := by
  have hvU' : v ∉ U' := fun h ↦ hv (hU'.1 h)
  let U := if v ∈ S then insert v U' else U'
  have hUerase : U.erase v = U' := by
    dsimp [U]; split_ifs
    · exact Finset.erase_insert hvU'
    · exact Finset.erase_eq_of_notMem hvU'
  have hUbag : U ∩ insert v child.bag = S := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, U]
    split_ifs with hvS
    · simp only [Finset.mem_insert]
      constructor
      · rintro ⟨hx | hxU', hx' | hxB⟩
        · exact hx ▸ hvS
        · exact hx ▸ hvS
        · exact hx' ▸ hvS
        · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
      · intro hxS
        by_cases hxv : x = v
        · exact ⟨Or.inl hxv, Or.inl hxv⟩
        · have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
          exact ⟨Or.inr (Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
    · constructor
      · rintro ⟨hxU', rfl | hxB⟩
        · exact (hvU' hxU').elim
        · exact Finset.mem_of_mem_erase (hU'bag ▸ Finset.mem_inter.mpr ⟨hxU', hxB⟩)
      · intro hxS
        have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
        have hxE : x ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨hxv, hxS⟩
        exact ⟨(Finset.mem_inter.mp hxE).1, Or.inr (Finset.mem_inter.mp hxE).2⟩
  have hUsdiff : U \ insert v child.bag = U' \ child.bag := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, U]
    split_ifs
    · simp only [Finset.mem_insert]
      exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx.resolve_left (fun h ↦ hn (Or.inl h)), fun h ↦ hn (Or.inr h)⟩,
        fun ⟨hx, hn⟩ ↦ ⟨Or.inr hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
    · exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ hn (Or.inr h)⟩,
        fun ⟨hx, hn⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxv ↦ hvU' (hxv ▸ hx)) hn⟩⟩
  have hUvc : IsSubgraphVC G (insert v child.subtreeVerts) U := by
    rw [isSubgraphVC_introduce_iff hv hsep, hUerase]
    refine ⟨hU', hcov.imp (fun hvS ↦ by simp [U, hvS]) fun hall u hu hvu ↦ ?_⟩
    have huv : u ≠ v := fun h ↦ hv (h ▸ child.bag_subset_subtreeVerts hu)
    have huE : u ∈ U' ∩ child.bag := hU'bag ▸ Finset.mem_erase.mpr ⟨huv, hall u hu hvu⟩
    dsimp [U]; split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp huE).1
    · exact (Finset.mem_inter.mp huE).1
  exact ⟨hUvc, hUbag, hUsdiff⟩

private lemma introduce_subgraphVC_restrict {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hv : v ∉ child.subtreeVerts) (hsep : ∀ u ∈ child.subtreeVerts, G.Adj v u → u ∈ child.bag)
    {S U : Finset V} (hU : IsSubgraphVC G (insert v child.subtreeVerts) U)
    (hUbag : U ∩ insert v child.bag = S) :
    IsSubgraphVC G child.subtreeVerts (U.erase v) ∧
      U.erase v ∩ child.bag = S.erase v ∧
      U.erase v \ child.bag = U \ insert v child.bag ∧
      (v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S) := by
  rw [isSubgraphVC_introduce_iff hv hsep] at hU
  refine ⟨hU.1, ?_, ?_, ?_⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxv, hxU⟩, hxB⟩
      exact ⟨hxv, hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_insert_of_mem hxB⟩⟩
    · rintro ⟨hxv, hxS⟩
      rw [← hUbag] at hxS
      exact ⟨⟨hxv, (Finset.mem_inter.mp hxS).1⟩,
        (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨⟨hxv, hxU⟩, hxB⟩ ↦ ⟨hxU, fun h ↦ h.elim hxv hxB⟩,
      fun ⟨hxU, hn⟩ ↦ ⟨⟨fun h ↦ hn (Or.inl h), hxU⟩, fun h ↦ hn (Or.inr h)⟩⟩
  · rcases hU.2 with hvU | hall
    · exact Or.inl (hUbag ▸ Finset.mem_inter.mpr ⟨hvU, Finset.mem_insert_self v _⟩)
    · exact Or.inr fun u hu hvu ↦
        hUbag ▸ Finset.mem_inter.mpr ⟨hall u hu hvu, Finset.mem_insert_of_mem hu⟩

private lemma forget_bag_sdiff_notMem {v : V} {B S U : Finset V}
    (hv : v ∈ B) (hvS : v ∉ S) (hUbag : U ∩ B = S) :
    U ∩ B.erase v = S ∧ U \ B.erase v = U \ B := by
  have hvU : v ∉ U := fun h ↦ hvS (hUbag ▸ Finset.mem_inter.mpr ⟨h, hv⟩)
  refine ⟨?_, ?_⟩
  · rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩,
      fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
      fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩

private lemma forget_bag_sdiff_mem {v : V} {B S U : Finset V}
    (hv : v ∈ B) (hvS : v ∉ S) (hUbag : U ∩ B = insert v S) :
    U ∩ B.erase v = S ∧ U \ B.erase v = insert v (U \ B) ∧ v ∉ U \ B := by
  have hvU : v ∈ U := (Finset.mem_inter.mp (hUbag ▸ Finset.mem_insert_self v S)).1
  refine ⟨?_, ?_, fun h ↦ (Finset.mem_sdiff.mp h).2 hv⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hxU, hxv, hxB⟩
      exact (Finset.mem_insert.mp (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, hxB⟩)).resolve_left hxv
    · intro hxS
      have hxv : x ≠ v := fun h ↦ hvS (h ▸ hxS)
      have hxI : x ∈ U ∩ B := hUbag ▸ Finset.mem_insert_of_mem hxS
      exact ⟨(Finset.mem_inter.mp hxI).1, hxv, (Finset.mem_inter.mp hxI).2⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxU, hn⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
    · rintro (rfl | ⟨hxU, hxB⟩)
      · exact ⟨hvU, fun h ↦ h.1 rfl⟩
      · exact ⟨hxU, fun h ↦ hxB h.2⟩

private lemma forget_of_forget_bag_mem {v : V} {B S U : Finset V}
    (hv : v ∈ B) (hUbag : U ∩ B.erase v = S) (hvU : v ∈ U) :
    U ∩ B = insert v S ∧ U \ B.erase v = insert v (U \ B) ∧ v ∉ U \ B := by
  refine ⟨?_, ?_, fun h ↦ (Finset.mem_sdiff.mp h).2 hv⟩
  · ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hxU, hxB⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr (hUbag ▸ Finset.mem_inter.mpr ⟨hxU, Finset.mem_erase.mpr ⟨hxv, hxB⟩⟩)
    · rintro (rfl | hxS)
      · exact ⟨hvU, hv⟩
      · rw [← hUbag] at hxS
        exact ⟨(Finset.mem_inter.mp hxS).1, Finset.mem_of_mem_erase (Finset.mem_inter.mp hxS).2⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxU, hn⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨hxU, fun hxB ↦ hn ⟨hxv, hxB⟩⟩
    · rintro (rfl | ⟨hxU, hxB⟩)
      · exact ⟨hvU, fun h ↦ h.1 rfl⟩
      · exact ⟨hxU, fun h ↦ hxB h.2⟩

private lemma forget_of_forget_bag_notMem {v : V} {B S U : Finset V}
    (hUbag : U ∩ B.erase v = S) (hvU : v ∉ U) :
    U ∩ B = S ∧ U \ B.erase v = U \ B := by
  refine ⟨?_, ?_⟩
  · rw [← hUbag]; ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxU, hxB⟩ ↦ ⟨hxU, fun h ↦ hvU (h ▸ hxU), hxB⟩,
      fun ⟨hxU, _, hxB⟩ ↦ ⟨hxU, hxB⟩⟩
  · ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun hxB ↦ hn ⟨fun h ↦ hvU (h ▸ hxU), hxB⟩⟩,
      fun ⟨hxU, hn⟩ ↦ ⟨hxU, fun h ↦ hn h.2⟩⟩

private lemma join_subgraphVC_restrict {G : SimpleGraph V} {left right : NiceTree V}
    (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    {S U : Finset V} (hU : IsSubgraphVC G (left.subtreeVerts ∪ right.subtreeVerts) U)
    (hUb : U ∩ left.bag = S) :
    IsSubgraphVC G left.subtreeVerts (U ∩ left.subtreeVerts) ∧
      IsSubgraphVC G right.subtreeVerts (U ∩ right.subtreeVerts) ∧
      (U ∩ left.subtreeVerts) ∩ left.bag = S ∧
      (U ∩ right.subtreeVerts) ∩ right.bag = S ∧
      U \ left.bag =
        ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) ∧
      Disjoint ((U ∩ left.subtreeVerts) \ left.bag) ((U ∩ right.subtreeVerts) \ right.bag) := by
  obtain ⟨hU₁, hU₂⟩ := isSubgraphVC_join_mp hU
  refine ⟨hU₁, hU₂, ?_, ?_, ?_, ?_⟩
  · rw [Finset.inter_assoc, Finset.inter_eq_right.mpr left.bag_subset_subtreeVerts, hUb]
  · rw [Finset.inter_assoc, Finset.inter_eq_right.mpr right.bag_subset_subtreeVerts, ← hbag, hUb]
  · have hUe : U = (U ∩ left.subtreeVerts) ∪ (U ∩ right.subtreeVerts) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hU.1]
    conv_lhs => rw [hUe]
    rw [Finset.union_sdiff_distrib, hbag]
  · exact (disjoint_sdiff_join hdisj).mono
      (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)
      (Finset.sdiff_subset_sdiff Finset.inter_subset_right le_rfl)

/-- Exact specification of `minVCCard`. -/
theorem minVCCard_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag,
      IsOptMin (fun k ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        (U \ T.bag).card = k) (minVCCard G T S) := by
  induction T with
  | leaf =>
    intro S hS
    have hS0 : S = ∅ := Finset.subset_empty.mp hS
    subst hS0
    simp only [minVCCard, ↓reduceIte, bag, subtreeVerts]
    refine (isOptMin_singleton 0).congr fun k ↦ ?_
    exact ⟨fun h ↦ ⟨∅, ⟨Finset.Subset.rfl, fun _ hx ↦ by simp at hx⟩, by simp,
      by simpa using h.symm⟩,
      fun ⟨U, hU, _, hUc⟩ ↦ by simp [Finset.subset_empty.mp hU.1] at hUc; exact hUc.symm⟩
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS
    have hS' : S.erase v ⊆ child.bag := fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    simp only [minVCCard, bag, subtreeVerts]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS').congr fun k ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'c⟩
        obtain ⟨hUvc, hUbag, hUsdiff⟩ := introduce_subgraphVC_lift hv hsep hcov hU' hU'bag
        exact ⟨_, hUvc, hUbag, by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUc⟩
        obtain ⟨hU', hU'bag, hUsdiff, _⟩ := introduce_subgraphVC_restrict hv hsep hU hUbag
        exact ⟨U.erase v, hU', hU'bag, by rwa [hUsdiff]⟩
    · refine isOptMin_false.congr fun k ↦ ?_
      simp only [false_iff, not_exists, not_and]
      exact fun U hU hUbag _ ↦ hcov (introduce_subgraphVC_restrict hv hsep hU hUbag).2.2.2
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    refine ((ih hchild S hS0).optMin ((ih hchild (insert v S) hS1).map_add 1)).congr fun k ↦ ?_
    simp only [bag, subtreeVerts]
    constructor
    · rintro (⟨U, hU, hUbag, hUc⟩ | ⟨_, ⟨U, hU, hUbag, rfl⟩, rfl⟩)
      · obtain ⟨hbag', hsdiff'⟩ := forget_bag_sdiff_notMem hv hvS hUbag
        exact ⟨U, hU, hbag', by rwa [hsdiff']⟩
      · obtain ⟨hbag', hsdiff', hvnot⟩ := forget_bag_sdiff_mem hv hvS hUbag
        exact ⟨U, hU, hbag', by rw [hsdiff', Finset.card_insert_of_notMem hvnot]⟩
    · rintro ⟨U, hU, hUbag, hUc⟩
      by_cases hvU : v ∈ U
      · right
        obtain ⟨hbag', hsdiff', hvnot⟩ := forget_of_forget_bag_mem hv hUbag hvU
        rw [hsdiff', Finset.card_insert_of_notMem hvnot] at hUc
        exact ⟨(U \ child.bag).card, ⟨U, hU, hbag', rfl⟩, hUc.symm⟩
      · left
        obtain ⟨hbag', hsdiff'⟩ := forget_of_forget_bag_notMem hUbag hvU
        exact ⟨U, hU, hbag', hsdiff' ▸ hUc⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS
    simp only [minVCCard, bag, subtreeVerts]
    refine ((ihL hL S hS).optAdd (ihR hR S (hbag ▸ hS))).congr fun k ↦ ?_
    constructor
    · rintro ⟨a, b, ⟨U₁, hU₁, hU₁b, rfl⟩, ⟨U₂, hU₂, hU₂b, rfl⟩, rfl⟩
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
      exact ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b,
        by rw [hUs, Finset.card_union_of_disjoint hUdisj]⟩
    · rintro ⟨U, hU, hUb, rfl⟩
      obtain ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj⟩ := join_subgraphVC_restrict hbag hdisj hU hUb
      exact ⟨_, _, ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl⟩,
        ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, rfl⟩,
        by rw [hUs, Finset.card_union_of_disjoint hUdisj]⟩

private lemma join_minVCCard_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {left right : NiceTree V} (hL : SubtreeValid G left) (hR : SubtreeValid G right)
    (hbag : left.bag = right.bag)
    (hdisj : Disjoint (left.subtreeVerts \ left.bag) right.subtreeVerts)
    {S U : Finset V} (hS : S ⊆ left.bag)
    (hU : IsSubgraphVC G (left.subtreeVerts ∪ right.subtreeVerts) U)
    (hUb : U ∩ left.bag = S)
    (hUc : some (U \ left.bag).card = optAdd (minVCCard G left S) (minVCCard G right S)) :
    IsSubgraphVC G left.subtreeVerts (U ∩ left.subtreeVerts) ∧
      IsSubgraphVC G right.subtreeVerts (U ∩ right.subtreeVerts) ∧
      (U ∩ left.subtreeVerts) ∩ left.bag = S ∧
      (U ∩ right.subtreeVerts) ∩ right.bag = S ∧
      U \ left.bag =
        ((U ∩ left.subtreeVerts) \ left.bag) ∪ ((U ∩ right.subtreeVerts) \ right.bag) ∧
      Disjoint ((U ∩ left.subtreeVerts) \ left.bag) ((U ∩ right.subtreeVerts) \ right.bag) ∧
      some ((U ∩ left.subtreeVerts) \ left.bag).card = minVCCard G left S ∧
      some ((U ∩ right.subtreeVerts) \ right.bag).card = minVCCard G right S := by
  have hmL := minVCCard_spec hL S hS
  have hmR := minVCCard_spec hR S (hbag ▸ hS)
  obtain ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj⟩ := join_subgraphVC_restrict hbag hdisj hU hUb
  have hcard_sum : ((U ∩ left.subtreeVerts) \ left.bag).card +
      ((U ∩ right.subtreeVerts) \ right.bag).card = (U \ left.bag).card := by
    rw [← Finset.card_union_of_disjoint hUdisj, ← hUs]
  cases hLopt : minVCCard G left S with
  | none => simp [optAdd, hLopt] at hUc
  | some cL =>
    cases hRopt : minVCCard G right S with
    | none => simp [optAdd, hLopt, hRopt] at hUc
    | some cR =>
      rw [hLopt] at hmL; rw [hRopt] at hmR
      simp only [optAdd, hLopt, hRopt, Option.some.injEq] at hUc
      have hgeL : cL ≤ ((U ∩ left.subtreeVerts) \ left.bag).card :=
        hmL.2 _ ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, rfl⟩
      have hgeR : cR ≤ ((U ∩ right.subtreeVerts) \ right.bag).card :=
        hmR.2 _ ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, rfl⟩
      exact ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj, congrArg some (by omega), congrArg some (by omega)⟩

/-- Weight-indexed DP table for `\minimumvcknapsack`: restricts `vckWeightTable` to covers achieving
the minimum forgotten cardinality `minVCCard G T S`. -/
@[expose] def minVCKWeightTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ) :
    NiceTree V → Finset V → Fin (s + 1) → Option ℕ
  | .leaf, S, b => if S = ∅ ∧ b.1 = 0 then some 0 else none
  | .introduce v child, S, b =>
    if v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S then
      minVCKWeightTable G w α s child (S.erase v) b
    else none
  | .forget v child, S, b =>
    let m0 := minVCCard G child S
    let m1 := (minVCCard G child (insert v S)).map (· + 1)
    let m := optMin m0 m1
    let b0 := if m0 = m then minVCKWeightTable G w α s child S b else none
    let b1 :=
      if m1 = m then
        if h : w v ≤ b.1 then
          (minVCKWeightTable G w α s child (insert v S) ⟨b.1 - w v, by omega⟩).map (· + α v)
        else none
      else none
    optMax b0 b1
  | .join left right, S, b =>
    let tblL := minVCKWeightTable G w α s left S
    let tblR := minVCKWeightTable G w α s right S
    Fin.foldl (b.1 + 1)
      (fun acc (i : Fin (b.1 + 1)) ↦
        optMax acc (optAdd (tblL ⟨i.1, by omega⟩) (tblR ⟨b.1 - i.1, by omega⟩)))
      none

/-- Value-indexed DP table for `\minimumvcknapsack`: restricts `vckValueTable` to covers achieving
the minimum forgotten cardinality `minVCCard G T S`. -/
@[expose] def minVCKValueTable (G : SimpleGraph V) [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ) :
    NiceTree V → Finset V → Fin (d + 1) → Option ℕ
  | .leaf, S, c => if S = ∅ ∧ c.1 = 0 then some 0 else none
  | .introduce v child, S, c =>
    if v ∈ S ∨ ∀ u ∈ child.bag, G.Adj v u → u ∈ S then
      minVCKValueTable G w α d child (S.erase v) c
    else none
  | .forget v child, S, c =>
    let m0 := minVCCard G child S
    let m1 := (minVCCard G child (insert v S)).map (· + 1)
    let m := optMin m0 m1
    let b0 := if m0 = m then minVCKValueTable G w α d child S c else none
    let b1 :=
      if m1 = m then
        if c.1 < d then
          if h : α v ≤ c.1 then
            (minVCKValueTable G w α d child (insert v S) ⟨c.1 - α v, by omega⟩).map (· + w v)
          else none
        else
          (sufMin d (minVCKValueTable G w α d child (insert v S)) ⟨d - α v, by omega⟩).map (· + w v)
      else none
    optMin b0 b1
  | .join left right, S, c =>
    let tblL := minVCKValueTable G w α d left S
    let tblR := minVCKValueTable G w α d right S
    if c.1 < d then
      Fin.foldl (c.1 + 1)
        (fun acc (i : Fin (c.1 + 1)) ↦
          optMin acc (optAdd (tblL ⟨i.1, by omega⟩) (tblR ⟨c.1 - i.1, by omega⟩)))
        none
    else
      let sufR := sufMin d tblR
      Fin.foldl (d + 1)
        (fun acc (i : Fin (d + 1)) ↦
          optMin acc (optAdd (tblL i) (sufR ⟨d - i.1, by omega⟩)))
        none

private lemma optMin_eq_iff_card {P₀ P₁ : ℕ → Prop} {m₀ m₁ : Option ℕ}
    (h₀ : IsOptMin P₀ m₀) (h₁ : IsOptMin P₁ m₁) :
    (∀ k, (P₀ k ∧ ∀ x, P₀ x ∨ P₁ x → k ≤ x) ↔ (m₀ = optMin m₀ m₁ ∧ some k = m₀)) ∧
      (∀ k, (P₁ k ∧ ∀ x, P₀ x ∨ P₁ x → k ≤ x) ↔ (m₁ = optMin m₀ m₁ ∧ some k = m₁)) := by
  have hm := h₀.optMin h₁
  constructor
  · intro k; constructor
    · rintro ⟨hk, hmin⟩
      cases hm₀ : m₀ with
      | none => rw [hm₀] at h₀; exact (h₀ k hk).elim
      | some a =>
        rw [hm₀] at h₀
        have hka : k = a := le_antisymm (hmin a (Or.inl h₀.1)) (h₀.2 k hk)
        subst hka
        cases hm₁ : m₁ with
        | none => simp [optMin]
        | some b =>
          rw [hm₁] at h₁
          have hab : k ≤ b := hmin b (Or.inr h₁.1)
          simp [optMin, min_eq_left hab]
    · rintro ⟨heq, hsome⟩
      rw [← hsome] at h₀
      rw [← heq, ← hsome] at hm
      exact ⟨h₀.1, hm.2⟩
  · intro k; constructor
    · rintro ⟨hk, hmin⟩
      cases hm₁ : m₁ with
      | none => rw [hm₁] at h₁; exact (h₁ k hk).elim
      | some b =>
        rw [hm₁] at h₁
        have hkb : k = b := le_antisymm (hmin b (Or.inr h₁.1)) (h₁.2 k hk)
        subst hkb
        cases hm₀ : m₀ with
        | none => simp [optMin]
        | some a =>
          rw [hm₀] at h₀
          have hba : k ≤ a := hmin a (Or.inl h₀.1)
          simp [optMin, min_eq_right hba]
    · rintro ⟨heq, hsome⟩
      rw [← hsome] at h₁
      rw [← heq, ← hsome] at hm
      exact ⟨h₁.1, hm.2⟩

/-- Exact specification of `minVCKWeightTable`. -/
theorem minVCKWeightTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (s : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ b : Fin (s + 1),
      IsOptMax (fun val ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        some (U \ T.bag).card = minVCCard G T S ∧
        ∑ u ∈ U \ T.bag, w u = b.1 ∧ ∑ u ∈ U \ T.bag, α u = val)
        (minVCKWeightTable G w α s T S b) := by
  induction T with
  | leaf =>
    intro S hS b
    have hS0 : S = ∅ := Finset.subset_empty.mp hS; subst hS0
    simp only [minVCKWeightTable, minVCCard, ↓reduceIte, bag, subtreeVerts, true_and]
    split_ifs with hb
    · refine (isOptMax_singleton 0).congr fun val ↦ ?_
      exact ⟨fun h ↦ ⟨∅, ⟨Finset.Subset.rfl, fun _ hx ↦ by simp at hx⟩, by simp, by simp,
          by simp [hb], by simpa using h.symm⟩,
        fun ⟨U, hU, _, _, _, hUv⟩ ↦ by simp [Finset.subset_empty.mp hU.1] at hUv; exact hUv.symm⟩
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ _ hUw _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUw; exact hb hUw.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS b
    have hS' : S.erase v ⊆ child.bag := fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    simp only [minVCKWeightTable, minVCCard, bag, subtreeVerts]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' b).congr fun val ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'c, hU'w, hU'v⟩
        obtain ⟨hUvc, hUbag, hUsdiff⟩ := introduce_subgraphVC_lift hv hsep hcov hU' hU'bag
        exact ⟨_, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUc, hUw, hUv⟩
        obtain ⟨hU', hU'bag, hUsdiff, _⟩ := introduce_subgraphVC_restrict hv hsep hU hUbag
        exact ⟨U.erase v, hU', hU'bag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMax_false.congr fun val ↦ ?_
      simp only [false_iff, not_exists, not_and]
      exact fun U hU hUbag _ _ _ ↦ hcov (introduce_subgraphVC_restrict hv hsep hU hUbag).2.2.2
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS b
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    set m0 := minVCCard G child S
    set m1 := (minVCCard G child (insert v S)).map (· + 1)
    set m := optMin m0 m1
    have hmc0 := minVCCard_spec hchild S hS0
    have hmc1 := (minVCCard_spec hchild (insert v S) hS1).map_add 1
    have hm_spec := hmc0.optMin hmc1
    have h0 : IsOptMax (fun val ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
        m0 = m ∧ some (U \ child.bag).card = m0 ∧ ∑ u ∈ U \ child.bag, w u = b.1 ∧
        ∑ u ∈ U \ child.bag, α u = val)
        (if m0 = m then minVCKWeightTable G w α s child S b else none) := by
      split_ifs with heq
      · exact (ih hchild S hS0 b).congr fun val ↦
          ⟨fun ⟨U, hU, hUbag, hUc, hUw, hUv⟩ ↦ ⟨U, hU, hUbag, heq, hUc, hUw, hUv⟩,
            fun ⟨U, hU, hUbag, _, hUc, hUw, hUv⟩ ↦ ⟨U, hU, hUbag, hUc, hUw, hUv⟩⟩
      · exact isOptMax_false.congr fun _ ↦ ⟨False.elim, fun ⟨_, _, _, h, _, _, _⟩ ↦ heq h⟩
    have h1 : IsOptMax (fun val ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
        U ∩ child.bag = insert v S ∧ m1 = m ∧ some ((U \ child.bag).card + 1) = m1 ∧
        ∑ u ∈ U \ child.bag, w u + w v = b.1 ∧ ∑ u ∈ U \ child.bag, α u + α v = val)
        (if m1 = m then
          if h : w v ≤ b.1 then
            (minVCKWeightTable G w α s child (insert v S) ⟨b.1 - w v, by omega⟩).map (· + α v)
          else none
        else none) := by
      split_ifs with heq hwb
      · refine ((ih hchild (insert v S) hS1 ⟨b.1 - w v, by omega⟩).map_add (α v)).congr fun val ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUc, hUw, rfl⟩, rfl⟩
          refine ⟨U, hU, hUbag, heq, ?_, by dsimp only at *; omega, rfl⟩
          simp [m1, ← hUc]
        · rintro ⟨U, hU, hUbag, _, hUc, hUw, rfl⟩
          have hUc' : some (U \ child.bag).card = minVCCard G child (insert v S) := by
            cases hmc : minVCCard G child (insert v S) with
            | none => simp [m1, hmc] at hUc
            | some c =>
              simp only [m1, hmc, Option.map_some, Option.some.injEq] at hUc
              exact congrArg some (by omega)
          exact ⟨∑ u ∈ U \ child.bag, α u,
            ⟨U, hU, hUbag, hUc', by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine isOptMax_false.congr fun _ ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ _ _ _ hUw _; omega
      · exact isOptMax_false.congr fun _ ↦ ⟨False.elim, fun ⟨_, _, _, h, _, _, _⟩ ↦ heq h⟩
    refine (h0.optMax h1).congr fun val ↦ ?_
    simp only [minVCCard, bag, subtreeVerts]
    have hcard_eq : ∀ k,
        (m0 = m ∧ some k = m0 ↔ some k = m ∧ (∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = S ∧ (U \ child.bag).card = k)) ∧
        (m1 = m ∧ some k = m1 ↔ some k = m ∧ (∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = k)) := by
      intro k
      change IsOptMin _ m0 at hmc0
      change IsOptMin _ m1 at hmc1
      change IsOptMin _ m at hm_spec
      have hm0_some : some k = m0 → ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = S ∧ (U \ child.bag).card = k := fun h ↦ by
        rw [← h] at hmc0; exact hmc0.1
      have hm1_some : some k = m1 → ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = k := fun h ↦ by
        rw [← h] at hmc1; obtain ⟨y, ⟨U, hU, hUb, rfl⟩, rfl⟩ := hmc1.1; exact ⟨U, hU, hUb, rfl⟩
      constructor
      · constructor
        · rintro ⟨heq, hk⟩; exact ⟨hk.trans heq, hm0_some hk⟩
        · rintro ⟨hk, hEx⟩
          have hmin : ∀ x, (∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
                (U \ child.bag).card = x) ∨
              (∃ y, (∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = insert v S ∧
                (U \ child.bag).card = y) ∧ x = y + 1) → k ≤ x := by
            rw [← hk] at hm_spec; exact hm_spec.2
          exact (optMin_eq_iff_card hmc0 hmc1).1 k |>.mp ⟨hEx, hmin⟩
      · constructor
        · rintro ⟨heq, hk⟩; exact ⟨hk.trans heq, hm1_some hk⟩
        · rintro ⟨hk, ⟨U, hU, hUb, hUc⟩⟩
          have hmin : ∀ x, (∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
                (U \ child.bag).card = x) ∨
              (∃ y, (∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = insert v S ∧
                (U \ child.bag).card = y) ∧ x = y + 1) → k ≤ x := by
            rw [← hk] at hm_spec; exact hm_spec.2
          exact (optMin_eq_iff_card hmc0 hmc1).2 k |>.mp ⟨⟨_, ⟨U, hU, hUb, rfl⟩, hUc.symm⟩, hmin⟩
    constructor
    · rintro (⟨U, hU, hUbag, hm0e, hUc, hUw, hUv⟩ | ⟨U, hU, hUbag, hm1e, hUc, hUw, hUv⟩)
      · obtain ⟨hbag', hsdiff'⟩ := forget_bag_sdiff_notMem hv hvS hUbag
        exact ⟨U, hU, hbag', by rw [hsdiff']; exact hUc.trans hm0e, by rwa [hsdiff'],
          by rwa [hsdiff']⟩
      · obtain ⟨hbag', hsdiff', hvnot⟩ := forget_bag_sdiff_mem hv hvS hUbag
        refine ⟨U, hU, hbag', ?_, ?_, ?_⟩
        · rw [hsdiff', Finset.card_insert_of_notMem hvnot]; exact hUc.trans hm1e
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
    · rintro ⟨U, hU, hUbag, hUc, hUw, hUv⟩
      by_cases hvU : v ∈ U
      · right
        obtain ⟨hbag', hsdiff', hvnot⟩ := forget_of_forget_bag_mem hv hUbag hvU
        rw [hsdiff', Finset.card_insert_of_notMem hvnot] at hUc
        rw [hsdiff', Finset.sum_insert hvnot] at hUw hUv
        obtain ⟨hm1e, hUc1⟩ := ((hcard_eq ((U \ child.bag).card + 1)).2).mpr
          ⟨hUc, ⟨U, hU, hbag', rfl⟩⟩
        exact ⟨U, hU, hbag', hm1e, hUc1, by omega, by omega⟩
      · left
        obtain ⟨hbag', hsdiff'⟩ := forget_of_forget_bag_notMem hUbag hvU
        rw [hsdiff'] at hUc hUw hUv
        obtain ⟨hm0e, hUc0⟩ := ((hcard_eq (U \ child.bag).card).1).mpr
          ⟨hUc, ⟨U, hU, hbag', rfl⟩⟩
        exact ⟨U, hU, hbag', hm0e, hUc0, hUw, hUv⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS b
    simp only [minVCKWeightTable, minVCCard, bag, subtreeVerts]
    have hstep := isOptMax_foldl_fin (k := b.1 + 1) _ _ fun i ↦
      (ihL hL S hS ⟨i.1, by omega⟩).optAdd (ihR hR S (hbag ▸ hS) ⟨b.1 - i.1, by omega⟩)
    refine hstep.congr fun val ↦ ?_
    constructor
    · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁w, rfl⟩,
        ⟨U₂, hU₂, hU₂b, hU₂c, hU₂w, rfl⟩, rfl⟩
      obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
      refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_, ?_⟩
      · rw [hUs, Finset.card_union_of_disjoint hUdisj, ← hU₁c, ← hU₂c]; rfl
      · rw [hUs, Finset.sum_union hUdisj, hU₁w, hU₂w]; dsimp only; omega
      · rw [hUs, Finset.sum_union hUdisj]
    · rintro ⟨U, hU, hUb, hUc, hUw, hUv⟩
      obtain ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj, hcL_eq, hcR_eq⟩ :=
        join_minVCCard_split hL hR hbag hdisj hS hU hUb hUc
      have hsum_w : ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u +
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u = b.1 := by
        rw [← Finset.sum_union hUdisj, ← hUs, hUw]
      refine ⟨⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u, by omega⟩,
        ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u,
        ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u,
        ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, hcL_eq, rfl, rfl⟩,
        ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, hcR_eq, by dsimp only; omega, rfl⟩, ?_⟩
      rw [← hUv, hUs, Finset.sum_union hUdisj]

/-- Exact specification of `minVCKValueTable`. -/
theorem minVCKValueTable_spec {G : SimpleGraph V} [DecidableRel G.Adj] (w α : V → ℕ) (d : ℕ)
    {T : NiceTree V} (hT : SubtreeValid G T) :
    ∀ S ⊆ T.bag, ∀ c : Fin (d + 1),
      IsOptMin (fun wt ↦ ∃ U : Finset V, IsSubgraphVC G T.subtreeVerts U ∧ U ∩ T.bag = S ∧
        some (U \ T.bag).card = minVCCard G T S ∧
        min d (∑ u ∈ U \ T.bag, α u) = c.1 ∧ ∑ u ∈ U \ T.bag, w u = wt)
        (minVCKValueTable G w α d T S c) := by
  induction T with
  | leaf =>
    intro S hS c
    have hS0 : S = ∅ := Finset.subset_empty.mp hS; subst hS0
    simp only [minVCKValueTable, minVCCard, ↓reduceIte, bag, subtreeVerts, true_and]
    split_ifs with hc
    · refine (isOptMin_singleton 0).congr fun wt ↦ ?_
      exact ⟨fun h ↦ ⟨∅, ⟨Finset.Subset.rfl, fun _ hx ↦ by simp at hx⟩, by simp, by simp,
          by simp [hc], by simpa using h.symm⟩,
        fun ⟨U, hU, _, _, _, hUv⟩ ↦ by simp [Finset.subset_empty.mp hU.1] at hUv; exact hUv.symm⟩
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      rintro U hU _ _ hUv _
      have hU0 : U = ∅ := Finset.subset_empty.mp hU.1
      simp [hU0] at hUv; exact hc hUv.symm
  | introduce v child ih =>
    obtain ⟨hv, hsep, hchild⟩ := hT.introduce_elim
    intro S hS c
    have hS' : S.erase v ⊆ child.bag := fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    simp only [minVCKValueTable, minVCCard, bag, subtreeVerts]
    split_ifs with hcov
    · refine (ih hchild (S.erase v) hS' c).congr fun wt ↦ ?_
      constructor
      · rintro ⟨U', hU', hU'bag, hU'c, hU'v, hU'w⟩
        obtain ⟨hUvc, hUbag, hUsdiff⟩ := introduce_subgraphVC_lift hv hsep hcov hU' hU'bag
        exact ⟨_, hUvc, hUbag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
      · rintro ⟨U, hU, hUbag, hUc, hUv, hUw⟩
        obtain ⟨hU', hU'bag, hUsdiff, _⟩ := introduce_subgraphVC_restrict hv hsep hU hUbag
        exact ⟨U.erase v, hU', hU'bag, by rwa [hUsdiff], by rwa [hUsdiff], by rwa [hUsdiff]⟩
    · refine isOptMin_false.congr fun wt ↦ ?_
      simp only [false_iff, not_exists, not_and]
      exact fun U hU hUbag _ _ _ ↦ hcov (introduce_subgraphVC_restrict hv hsep hU hUbag).2.2.2
  | forget v child ih =>
    obtain ⟨hv, hchild⟩ := hT.forget_elim
    intro S hS c
    have hS0 : S ⊆ child.bag := hS.trans (Finset.erase_subset v _)
    have hS1 : insert v S ⊆ child.bag := Finset.insert_subset hv hS0
    have hvS : v ∉ S := fun h ↦ (Finset.mem_erase.mp (hS h)).1 rfl
    set m0 := minVCCard G child S
    set m1 := (minVCCard G child (insert v S)).map (· + 1)
    set m := optMin m0 m1
    have hmc0 := minVCCard_spec hchild S hS0
    have hmc1 := (minVCCard_spec hchild (insert v S) hS1).map_add 1
    have hm_spec := hmc0.optMin hmc1
    have h0 : IsOptMin (fun wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧ U ∩ child.bag = S ∧
        m0 = m ∧ some (U \ child.bag).card = m0 ∧ min d (∑ u ∈ U \ child.bag, α u) = c.1 ∧
        ∑ u ∈ U \ child.bag, w u = wt)
        (if m0 = m then minVCKValueTable G w α d child S c else none) := by
      split_ifs with heq
      · exact (ih hchild S hS0 c).congr fun wt ↦
          ⟨fun ⟨U, hU, hUbag, hUc, hUv, hUw⟩ ↦ ⟨U, hU, hUbag, heq, hUc, hUv, hUw⟩,
            fun ⟨U, hU, hUbag, _, hUc, hUv, hUw⟩ ↦ ⟨U, hU, hUbag, hUc, hUv, hUw⟩⟩
      · exact isOptMin_false.congr fun _ ↦ ⟨False.elim, fun ⟨_, _, _, h, _, _, _⟩ ↦ heq h⟩
    have h1 : IsOptMin (fun wt ↦ ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
        U ∩ child.bag = insert v S ∧ m1 = m ∧ some ((U \ child.bag).card + 1) = m1 ∧
        min d (∑ u ∈ U \ child.bag, α u + α v) = c.1 ∧ ∑ u ∈ U \ child.bag, w u + w v = wt)
        (if m1 = m then
          if c.1 < d then
            if h : α v ≤ c.1 then
              (minVCKValueTable G w α d child (insert v S) ⟨c.1 - α v, by omega⟩).map (· + w v)
            else none
          else (sufMin d (minVCKValueTable G w α d child (insert v S)) ⟨d - α v, by omega⟩).map
            (· + w v)
        else none) := by
      split_ifs with heq hcd hα
      · refine ((ih hchild (insert v S) hS1 ⟨c.1 - α v, by omega⟩).map_add (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨U, hU, hUbag, hUc, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, heq, by simp [m1, ← hUc], by dsimp only at *; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, _, hUc, hUv, rfl⟩
          have hUc' : some (U \ child.bag).card = minVCCard G child (insert v S) := by
            cases hmc : minVCCard G child (insert v S) with
            | none => simp [m1, hmc] at hUc
            | some k =>
              simp only [m1, hmc, Option.map_some, Option.some.injEq] at hUc
              exact congrArg some (by omega)
          exact ⟨∑ u ∈ U \ child.bag, w u,
            ⟨U, hU, hUbag, hUc', by dsimp only at *; omega, rfl⟩, rfl⟩
      · refine isOptMin_false.congr fun _ ↦ ?_
        simp only [false_iff, not_exists, not_and]; intro _ _ _ _ _ hUv _; omega
      · have hsuf := isOptMin_sufMin (minVCKValueTable G w α d child (insert v S)) _
          (ih hchild (insert v S) hS1) ⟨d - α v, by omega⟩
        refine (hsuf.map_add (w v)).congr fun wt ↦ ?_
        constructor
        · rintro ⟨y, ⟨j, hj, U, hU, hUbag, hUc, hUv, rfl⟩, rfl⟩
          exact ⟨U, hU, hUbag, heq, by simp [m1, ← hUc], by dsimp only at *; omega, rfl⟩
        · rintro ⟨U, hU, hUbag, _, hUc, hUv, rfl⟩
          have hUc' : some (U \ child.bag).card = minVCCard G child (insert v S) := by
            cases hmc : minVCCard G child (insert v S) with
            | none => simp [m1, hmc] at hUc
            | some k =>
              simp only [m1, hmc, Option.map_some, Option.some.injEq] at hUc
              exact congrArg some (by omega)
          exact ⟨∑ u ∈ U \ child.bag, w u,
            ⟨⟨min d (∑ u ∈ U \ child.bag, α u), Nat.lt_succ_of_le (min_le_left _ _)⟩,
              by dsimp only at *; omega, U, hU, hUbag, hUc', rfl, rfl⟩, rfl⟩
      · exact isOptMin_false.congr fun _ ↦ ⟨False.elim, fun ⟨_, _, _, h, _, _, _⟩ ↦ heq h⟩
    refine (h0.optMin h1).congr fun wt ↦ ?_
    simp only [minVCCard, bag, subtreeVerts]
    have hcard_eq : ∀ k,
        (m0 = m ∧ some k = m0 ↔ some k = m ∧ (∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = S ∧ (U \ child.bag).card = k)) ∧
        (m1 = m ∧ some k = m1 ↔ some k = m ∧ (∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = k)) := by
      intro k
      change IsOptMin _ m0 at hmc0
      change IsOptMin _ m1 at hmc1
      change IsOptMin _ m at hm_spec
      have hm0_some : some k = m0 → ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = S ∧ (U \ child.bag).card = k := fun h ↦ by
        rw [← h] at hmc0; exact hmc0.1
      have hm1_some : some k = m1 → ∃ U, IsSubgraphVC G child.subtreeVerts U ∧
          U ∩ child.bag = insert v S ∧ (U \ child.bag).card + 1 = k := fun h ↦ by
        rw [← h] at hmc1; obtain ⟨y, ⟨U, hU, hUb, rfl⟩, rfl⟩ := hmc1.1; exact ⟨U, hU, hUb, rfl⟩
      constructor
      · exact ⟨fun ⟨heq, hk⟩ ↦ ⟨hk.trans heq, hm0_some hk⟩,
          fun ⟨hk, hEx⟩ ↦ (optMin_eq_iff_card hmc0 hmc1).1 k |>.mp
            ⟨hEx, by rw [← hk] at hm_spec; exact hm_spec.2⟩⟩
      · exact ⟨fun ⟨heq, hk⟩ ↦ ⟨hk.trans heq, hm1_some hk⟩,
          fun ⟨hk, ⟨U, hU, hUb, hUc⟩⟩ ↦ (optMin_eq_iff_card hmc0 hmc1).2 k |>.mp
            ⟨⟨_, ⟨U, hU, hUb, rfl⟩, hUc.symm⟩, by rw [← hk] at hm_spec; exact hm_spec.2⟩⟩
    constructor
    · rintro (⟨U, hU, hUbag, hm0e, hUc, hUv, hUw⟩ | ⟨U, hU, hUbag, hm1e, hUc, hUv, hUw⟩)
      · obtain ⟨hbag', hsdiff'⟩ := forget_bag_sdiff_notMem hv hvS hUbag
        exact ⟨U, hU, hbag', by rw [hsdiff']; exact hUc.trans hm0e, by rwa [hsdiff'],
          by rwa [hsdiff']⟩
      · obtain ⟨hbag', hsdiff', hvnot⟩ := forget_bag_sdiff_mem hv hvS hUbag
        refine ⟨U, hU, hbag', ?_, ?_, ?_⟩
        · rw [hsdiff', Finset.card_insert_of_notMem hvnot]; exact hUc.trans hm1e
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
        · rw [hsdiff', Finset.sum_insert hvnot]; omega
    · rintro ⟨U, hU, hUbag, hUc, hUv, hUw⟩
      by_cases hvU : v ∈ U
      · right
        obtain ⟨hbag', hsdiff', hvnot⟩ := forget_of_forget_bag_mem hv hUbag hvU
        rw [hsdiff', Finset.card_insert_of_notMem hvnot] at hUc
        rw [hsdiff', Finset.sum_insert hvnot] at hUv hUw
        obtain ⟨hm1e, hUc1⟩ := ((hcard_eq ((U \ child.bag).card + 1)).2).mpr
          ⟨hUc, ⟨U, hU, hbag', rfl⟩⟩
        exact ⟨U, hU, hbag', hm1e, hUc1, by omega, by omega⟩
      · left
        obtain ⟨hbag', hsdiff'⟩ := forget_of_forget_bag_notMem hUbag hvU
        rw [hsdiff'] at hUc hUv hUw
        obtain ⟨hm0e, hUc0⟩ := ((hcard_eq (U \ child.bag).card).1).mpr
          ⟨hUc, ⟨U, hU, hbag', rfl⟩⟩
        exact ⟨U, hU, hbag', hm0e, hUc0, hUv, hUw⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hno, hL, hR⟩ := hT.join_elim
    intro S hS c
    simp only [minVCKValueTable, minVCCard, bag, subtreeVerts]
    split_ifs with hcd
    · have hstep := isOptMin_foldl_fin (k := c.1 + 1) _ _ fun i ↦
        (ihL hL S hS ⟨i.1, by omega⟩).optAdd (ihR hR S (hbag ▸ hS) ⟨c.1 - i.1, by omega⟩)
      refine hstep.congr fun wt ↦ ?_
      constructor
      · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁v, rfl⟩,
          ⟨U₂, hU₂, hU₂b, hU₂c, hU₂v, rfl⟩, rfl⟩
        obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
        refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_, ?_⟩
        · rw [hUs, Finset.card_union_of_disjoint hUdisj, ← hU₁c, ← hU₂c]; rfl
        · rw [hUs, Finset.sum_union hUdisj]; dsimp only at *; omega
        · rw [hUs, Finset.sum_union hUdisj]
      · rintro ⟨U, hU, hUb, hUc, hUv, hUw⟩
        obtain ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj, hcL_eq, hcR_eq⟩ :=
          join_minVCCard_split hL hR hbag hdisj hS hU hUb hUc
        rw [hUs, Finset.sum_union hUdisj] at hUv hUw
        exact ⟨⟨∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u, by omega⟩,
          ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u,
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u,
          ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, hcL_eq, by dsimp only at *; omega, rfl⟩,
          ⟨U ∩ right.subtreeVerts, hU₂, hU₂b, hcR_eq, by dsimp only at *; omega, rfl⟩, hUw.symm⟩
    · have hstep := isOptMin_foldl_fin (k := d + 1) _ _ fun i ↦
        (ihL hL S hS i).optAdd (isOptMin_sufMin _ _ (ihR hR S (hbag ▸ hS)) ⟨d - i.1, by omega⟩)
      refine hstep.congr fun wt ↦ ?_
      constructor
      · rintro ⟨i, a₁, a₂, ⟨U₁, hU₁, hU₁b, hU₁c, hU₁v, rfl⟩,
          ⟨j, hj, U₂, hU₂, hU₂b, hU₂c, hU₂v, rfl⟩, rfl⟩
        obtain ⟨hUb, hUs, hUdisj⟩ := join_inter_bag_eq hbag hdisj hU₁.1 hU₂.1 (hU₁b.trans hU₂b.symm)
        refine ⟨U₁ ∪ U₂, isSubgraphVC_join_union hbag hno hU₁ hU₂, hUb.trans hU₁b, ?_, ?_, ?_⟩
        · rw [hUs, Finset.card_union_of_disjoint hUdisj, ← hU₁c, ← hU₂c]; rfl
        · rw [hUs, Finset.sum_union hUdisj]; dsimp only at *; omega
        · rw [hUs, Finset.sum_union hUdisj]
      · rintro ⟨U, hU, hUb, hUc, hUv, hUw⟩
        obtain ⟨hU₁, hU₂, hU₁b, hU₂b, hUs, hUdisj, hcL_eq, hcR_eq⟩ :=
          join_minVCCard_split hL hR hbag hdisj hS hU hUb hUc
        rw [hUs, Finset.sum_union hUdisj] at hUv hUw
        exact ⟨⟨min d (∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, α u),
            Nat.lt_succ_of_le (min_le_left _ _)⟩,
          ∑ u ∈ (U ∩ left.subtreeVerts) \ left.bag, w u,
          ∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, w u,
          ⟨U ∩ left.subtreeVerts, hU₁, hU₁b, hcL_eq, rfl, rfl⟩,
          ⟨⟨min d (∑ u ∈ (U ∩ right.subtreeVerts) \ right.bag, α u),
            Nat.lt_succ_of_le (min_le_left _ _)⟩, by dsimp only; omega,
            U ∩ right.subtreeVerts, hU₂, hU₂b, hcR_eq, rfl, rfl⟩, hUw.symm⟩

/-- Combined dual DP solver for `\minimumvcknapsack`. -/
@[expose] def minVCKDPSolve (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) : Bool :=
  if s ≤ d then
    (List.finRange (s + 1)).any fun b ↦
      match minVCKWeightTable G w α s N.tree ∅ b with
      | some val => decide (d ≤ val)
      | none => false
  else
    match minVCKValueTable G w α d N.tree ∅ ⟨d, Nat.lt_succ_self d⟩ with
    | some wt => decide (wt ≤ s)
    | none => false

/-- Exact soundness and completeness of `minVCKDPSolve` (Theorem `\label{minvckparameterzied}`). -/
theorem minVCKDPSolve_eq_true_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (N : G.NiceTreeDecomposition) (w α : V → ℕ) (s d : ℕ) :
    minVCKDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsMinVCKSol G w α s d U := by
  have hmin_iff : ∀ U : Finset V,
      (IsSubgraphVC G N.tree.subtreeVerts U ∧ some (U \ N.tree.bag).card = minVCCard G N.tree ∅) ↔
        IsMinVertexCover G (U : Set V) := by
    intro U
    rw [isSubgraphVC_root_iff N, N.bag_root, Finset.sdiff_empty,
      isMinVertexCover_iff_forall_card_le]
    have hmc := minVCCard_spec (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root])
    constructor
    · rintro ⟨hU, hUc⟩
      refine ⟨hU, fun D hD ↦ ?_⟩
      rw [← hUc] at hmc
      exact hmc.2 D.card ⟨D, (isSubgraphVC_root_iff N).mpr hD, by simp [N.bag_root],
        by simp [N.bag_root]⟩
    · rintro ⟨hU, hmin⟩
      cases hm : minVCCard G N.tree ∅ with
      | none =>
        rw [hm] at hmc
        exact (hmc U.card ⟨U, (isSubgraphVC_root_iff N).mpr hU, by simp [N.bag_root],
          by simp [N.bag_root]⟩).elim
      | some k =>
        rw [hm] at hmc
        obtain ⟨D, hD, _, hDc⟩ := hmc.1
        rw [N.bag_root, Finset.sdiff_empty] at hDc
        have hle1 : U.card ≤ k := hDc ▸ hmin D ((isSubgraphVC_root_iff N).mp hD)
        have hle2 : k ≤ U.card := hmc.2 U.card ⟨U, (isSubgraphVC_root_iff N).mpr hU,
          by simp [N.bag_root], by simp [N.bag_root]⟩
        exact ⟨hU, congrArg some (le_antisymm hle1 hle2)⟩
  unfold minVCKDPSolve
  split_ifs with hsd
  · simp only [List.any_eq_true, List.mem_finRange, true_and]
    have hspec := fun b : Fin (s + 1) ↦
      minVCKWeightTable_spec w α s (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root]) b
    constructor
    · rintro ⟨b, hb⟩
      cases heq : minVCKWeightTable G w α s N.tree ∅ b with
      | none => simp [heq] at hb
      | some val =>
        simp only [heq, decide_eq_true_eq] at hb
        have h := hspec b; rw [heq] at h
        obtain ⟨U, hU, _, hUc, hUw, hUv⟩ := h.1
        rw [N.bag_root, Finset.sdiff_empty] at hUw hUv
        exact ⟨U, (hmin_iff U).mp ⟨hU, hUc⟩, hUw.le.trans (Nat.le_of_lt_succ b.2), hUv ▸ hb⟩
    · rintro ⟨U, hUmin, hUw, hUv⟩
      obtain ⟨hU, hUc⟩ := (hmin_iff U).mpr hUmin
      let b : Fin (s + 1) := ⟨∑ u ∈ U, w u, Nat.lt_succ_of_le hUw⟩
      obtain ⟨val, hval, hdval⟩ := (isOptMax_ge_iff (hspec b) d).mp ⟨∑ u ∈ U, α u,
        ⟨U, hU, by simp [N.bag_root], hUc, by simp [N.bag_root, b], by simp [N.bag_root]⟩, hUv⟩
      exact ⟨b, by simp [hval, hdval]⟩
  · have hspec := minVCKValueTable_spec w α d (subtreeValid_of_niceTree N) ∅ (by simp [N.bag_root])
      ⟨d, Nat.lt_succ_self d⟩
    constructor
    · intro h
      cases heq : minVCKValueTable G w α d N.tree ∅ ⟨d, Nat.lt_succ_self d⟩ with
      | none => simp [heq] at h
      | some wt =>
        simp only [heq, decide_eq_true_eq] at h
        rw [heq] at hspec
        obtain ⟨U, hU, _, hUc, hUv, hUw⟩ := hspec.1
        rw [N.bag_root, Finset.sdiff_empty] at hUv hUw
        exact ⟨U, (hmin_iff U).mp ⟨hU, hUc⟩, hUw ▸ h, by dsimp only at hUv; omega⟩
    · rintro ⟨U, hUmin, hUw, hUv⟩
      obtain ⟨hU, hUc⟩ := (hmin_iff U).mpr hUmin
      obtain ⟨wt, hwt, hwts⟩ := (isOptMin_le_iff hspec s).mp ⟨∑ u ∈ U, w u,
        ⟨U, hU, by simp [N.bag_root], hUc, by simp [N.bag_root, min_eq_left hUv],
          by simp [N.bag_root]⟩, hUw⟩
      simp [hwt, hwts]

/-- **Theorem**: Every finite graph `G` admits a nice tree
decomposition `N` of width `≤ G.treewidth` on which `minVCKDPSolve` decides `\minimumvcknapsack`
in `2^{O(tw)} · (|V| + 1) · (min{s, d} + 1)^2` operations (within `4^{O(tw)}`). -/
theorem minVCK_treewidth_algorithm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w α : V → ℕ) (s d : ℕ) :
    ∃ N : G.NiceTreeDecomposition,
      N.width ≤ G.treewidth ∧
      (minVCKDPSolve G N w α s d = true ↔ ∃ U : Finset V, IsMinVCKSol G w α s d U) ∧
      vckDPOps (min s d + 1) N.tree ≤
        (3 * G.treewidth + 5) * (Fintype.card V + 1) *
          (2 ^ (G.treewidth + 1) * (G.treewidth + 2 * (min s d + 1) + 3) * (min s d + 1)) := by
  obtain ⟨_, D, hD⟩ := exists_width_eq_treewidth (G := G)
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  rw [hD] at hNw hNs
  have hmax : N.tree.maxBagCard ≤ G.treewidth + 1 := (N.width_le_iff).mp hNw
  refine ⟨N, hNw, minVCKDPSolve_eq_true_iff N w α s d, ?_⟩
  refine (vckDPOps_le (min s d + 1) (by omega) N.tree).trans ?_
  refine Nat.mul_le_mul hNs ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hmax) (by omega))

end MinVCKnapsackDP


end Papers.arxiv_2406_01057
