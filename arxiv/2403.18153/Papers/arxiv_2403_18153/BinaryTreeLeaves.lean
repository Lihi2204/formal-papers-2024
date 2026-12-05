/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2403_18153.ZeroHyperbolicFixedPoints

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Binary Tree Leaves Spaces and Fixed Points of $\pi_{1,2}$ and $\pi_{2,2}$

Characterizes the fixed points of the stationary distribution mappings $\pi_{1,2}$ and $\pi_{2,2}$
on weighted tree and binary tree leaves (BTL) spaces with distinct pairwise distances, proved
purely under standard Lean axioms, together with explicit $3$-leaf and $7$-leaf witnesses:

1. Equivalence between full topological support `Measure.support μ = Set.univ` and pointwise
   positive singleton mass on finite $T_1$ spaces (`measure_support_eq_univ_iff_singleton_pos`),
   yielding both singleton-mass (`btl_no_fullSupport_invariant`) and topological-support
   (`btl_no_fullSupport_invariant_support`) non-existence of full-support fixed points.
2. Complete classification of $\pi_{1,2}$- and $\pi_{2,2}$-invariant probability measures on
   weighted tree leaf spaces (`weightedTree_leaves_invariant_implies_omnipresent`,
   `btl_invariant_implies_omnipresent`, `btl_nearestStationary_one_two_eq_iff_omnipresent`,
   `btl_nearestStationary_two_two_eq_iff_omnipresent`, `btl_invariant_iff_omnipresent`) as
   precisely the omnipresent distributions.
3. Explicit $4$-vertex ($3$-leaf) star binary tree witness (`exampleBTLTree`) with pairwise leaf
   distances $3, 4, 5$, and explicit $12$-vertex ($7$-leaf, $5$-branchpoint) binary tree witness
   (`sevenLeafBTLTree`) with dyadic edge weights and distinct pairwise leaf distances.

## Main declarations

* `Papers.arxiv_2403_18153.measure_support_eq_univ_iff_singleton_pos`,
  `Papers.arxiv_2403_18153.btl_no_fullSupport_invariant`,
  `Papers.arxiv_2403_18153.btl_no_fullSupport_invariant_support`.
* `Papers.arxiv_2403_18153.weightedTree_leaves_invariant_implies_omnipresent`,
  `Papers.arxiv_2403_18153.btl_invariant_implies_omnipresent`,
  `Papers.arxiv_2403_18153.btl_nearestStationary_one_two_eq_iff_omnipresent`,
  `Papers.arxiv_2403_18153.btl_nearestStationary_two_two_eq_iff_omnipresent`,
  `Papers.arxiv_2403_18153.btl_invariant_iff_omnipresent`.
* `Papers.arxiv_2403_18153.exampleBTLTree`, `exampleBTLTree_isBinaryTree`,
  `exampleBTLTree_card_leaves`, `exampleBTLTree_hasDistinctPairwiseDist`,
  `exampleBTLTree_invariant_implies_omnipresent`, `exampleBTLTree_invariant_iff_omnipresent`.
* `Papers.arxiv_2403_18153.sevenLeafBTLTree`, `sevenLeafBTLTree_isBinaryTree`,
  `sevenLeafBTLTree_card_leaves`, `sevenLeafBTLTree_hasDistinctPairwiseDist`,
  `sevenLeafBTLTree_invariant_iff_omnipresent`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 1 and Section 6
  (`\label{sec:tree}`, Figure `\ref{Fig:BTL}`, eq. `\label{distinct}`, Theorem `\ref{Conj}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Finset SimpleGraph

section BTLTheorem

/-- On a finite $T_1$ topological space, a measure has full topological support if and only if
every singleton has strictly positive measure. -/
theorem measure_support_eq_univ_iff_singleton_pos {S : Type*} [TopologicalSpace S] [T1Space S]
    [Finite S] [MeasurableSpace S] (μ : Measure S) :
    Measure.support μ = Set.univ ↔ ∀ s : S, 0 < μ {s} := by
  rw [Measure.support_eq_forall_isOpen, Set.eq_univ_iff_forall]
  refine ⟨fun h s ↦ h s {s} (Set.mem_singleton s) ?_, fun h s u hsu _ ↦
    (h s).trans_le (measure_mono (Set.singleton_subset_iff.mpr hsu))⟩
  rw [← isClosed_compl_iff]
  exact (Set.toFinite ({s} : Set S)ᶜ).isClosed

/-- On a weighted tree (in particular, BTL) leaves space with at least `3` leaves and distinct
pairwise distances, there is no full-support fixed point of $\pi_{1,2}$ or $\pi_{2,2}$. -/
theorem btl_no_fullSupport_invariant {V : Type*} [Fintype V] (T : WeightedTree V)
    (hcard : 3 ≤ Fintype.card T.Leaves)
    (hdist : HasDistinctPairwiseDist T.Leaves) (θ : ProbabilityMeasure T.Leaves)
    (hsupp : ∀ s : T.Leaves, 0 < (θ : Measure T.Leaves) {s})
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) : False :=
  no_fullSupport_invariant_of_isGromovHyperbolic_zero hcard T.isGromovHyperbolicWith_zero
    hdist θ hsupp hinv

/-- Topological-support formulation: on a weighted tree (in particular, BTL) leaves space with at
least `3` leaves and distinct pairwise distances, no probability measure with
`Measure.support = Set.univ` is fixed by $\pi_{1,2}$ or $\pi_{2,2}$. -/
theorem btl_no_fullSupport_invariant_support {V : Type*} [Fintype V] (T : WeightedTree V)
    (hcard : 3 ≤ Fintype.card T.Leaves)
    (hdist : HasDistinctPairwiseDist T.Leaves) (θ : ProbabilityMeasure T.Leaves)
    (hsupp : Measure.support (θ : Measure T.Leaves) = Set.univ)
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) : False :=
  btl_no_fullSupport_invariant T hcard hdist θ
    ((measure_support_eq_univ_iff_singleton_pos (θ : Measure T.Leaves)).mp hsupp) hinv

/-- Every $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability distribution on the leaves of any
weighted tree with distinct pairwise distances is omnipresent. -/
theorem weightedTree_leaves_invariant_implies_omnipresent {V : Type*} [Fintype V]
    (T : WeightedTree V) (hdist : HasDistinctPairwiseDist T.Leaves)
    (θ : ProbabilityMeasure T.Leaves)
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) :
    IsOmnipresent θ :=
  omnipresent_of_invariant_isGromovHyperbolic_zero T.isGromovHyperbolicWith_zero hdist θ hinv

/-- Every $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability distribution on a weighted tree
leaves space with distinct pairwise distances is omnipresent. -/
theorem btl_invariant_implies_omnipresent {V : Type*} [Fintype V] (T : WeightedTree V)
    (hdist : HasDistinctPairwiseDist T.Leaves) (θ : ProbabilityMeasure T.Leaves)
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) :
    IsOmnipresent θ :=
  weightedTree_leaves_invariant_implies_omnipresent T hdist θ hinv

/-- On a weighted tree leaves space with distinct pairwise distances, the fixed points of
$\pi_{1,2}$ are precisely the omnipresent probability distributions. -/
theorem btl_nearestStationary_one_two_eq_iff_omnipresent {V : Type*} [Fintype V]
    (T : WeightedTree V) (hdist : HasDistinctPairwiseDist T.Leaves)
    (θ : ProbabilityMeasure T.Leaves) :
    nearestStationary θ 1 2 = θ ↔ IsOmnipresent θ :=
  ⟨fun h ↦ btl_invariant_implies_omnipresent T hdist θ (Or.inl h),
    fun h ↦ h.nearestStationary_eq 1 2⟩

/-- On a weighted tree leaves space with distinct pairwise distances, the fixed points of
$\pi_{2,2}$ are precisely the omnipresent probability distributions. -/
theorem btl_nearestStationary_two_two_eq_iff_omnipresent {V : Type*} [Fintype V]
    (T : WeightedTree V) (hdist : HasDistinctPairwiseDist T.Leaves)
    (θ : ProbabilityMeasure T.Leaves) :
    nearestStationary θ 2 2 = θ ↔ IsOmnipresent θ :=
  ⟨fun h ↦ btl_invariant_implies_omnipresent T hdist θ (Or.inr h),
    fun h ↦ h.nearestStationary_eq 2 2⟩

/-- Complete fixed-point characterization on weighted tree leaves spaces with distinct pairwise
distances: for both $\pi_{1,2}$ and $\pi_{2,2}$, invariance holds if and only if the distribution
is omnipresent. -/
theorem btl_invariant_iff_omnipresent {V : Type*} [Fintype V] (T : WeightedTree V)
    (hdist : HasDistinctPairwiseDist T.Leaves) (θ : ProbabilityMeasure T.Leaves) :
    (nearestStationary θ 1 2 = θ ↔ IsOmnipresent θ) ∧
      (nearestStationary θ 2 2 = θ ↔ IsOmnipresent θ) :=
  ⟨btl_nearestStationary_one_two_eq_iff_omnipresent T hdist θ,
    btl_nearestStationary_two_two_eq_iff_omnipresent T hdist θ⟩

end BTLTheorem

section StarThreeLeafWitness

/-- Explicit `4`-vertex star weighted tree with center `0`, leaves `1, 2, 3`, and edge weights
`1, 2, 3`. -/
def exampleBTLTree : WeightedTree (Fin 4) where
  graph := SimpleGraph.starGraph (0 : Fin 4)
  isTree := SimpleGraph.isTree_starGraph (0 : Fin 4)
  weight a b := (a.val + b.val : ℝ)
  isPosEdgeWeight := by
    refine (SimpleGraph.isPosEdgeWeight_iff _ _).mpr ⟨fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · rcases SimpleGraph.starGraph_adj.mp hab with ⟨hne, rfl | rfl⟩
      · simpa using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne.symm)) :
          (0 : ℝ) < b.val)
      · simpa using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)) :
          (0 : ℝ) < a.val)
    · ring

private lemma exampleBTLTree_vertexDegree_zero : exampleBTLTree.vertexDegree 0 = 3 := by
  rw [WeightedTree.vertexDegree_def]
  change ((SimpleGraph.starGraph (0 : Fin 4)).neighborSet 0).ncard = 3
  rw [SimpleGraph.ncard_neighborSet]
  exact @SimpleGraph.degree_starGraph_center (Fin 4) _ _ 0

private lemma exampleBTLTree_vertexDegree_one_iff (v : Fin 4) :
    exampleBTLTree.vertexDegree v = 1 ↔ v ≠ 0 := by
  let _ : DecidableRel exampleBTLTree.graph.Adj :=
    inferInstanceAs (DecidableRel (SimpleGraph.starGraph (0 : Fin 4)).Adj)
  refine ⟨fun hdeg hv0 ↦ ?_, fun hv ↦ ?_⟩
  · subst hv0; have h3 := exampleBTLTree_vertexDegree_zero; omega
  · rw [exampleBTLTree.vertexDegree_eq_degree v, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨0, SimpleGraph.starGraph_center_adj' hv.symm, fun w hw ↦ ?_⟩
    exact (SimpleGraph.starGraph_adj.mp
      (hw : (SimpleGraph.starGraph 0).Adj v w)).2.resolve_left hv

/-- `exampleBTLTree` is a binary tree (`0` has degree `3` and `1, 2, 3` have degree `1`). -/
theorem exampleBTLTree_isBinaryTree : exampleBTLTree.IsBinaryTree :=
  WeightedTree.isBinaryTree_iff.mpr fun v ↦ by
    by_cases hv : v = 0
    · right; subst hv; exact exampleBTLTree_vertexDegree_zero
    · left; exact (exampleBTLTree_vertexDegree_one_iff v).mpr hv

/-- `exampleBTLTree` has `3` leaves (`1, 2, 3`). -/
theorem exampleBTLTree_card_leaves : Fintype.card exampleBTLTree.Leaves = 3 :=
  (Fintype.card_congr
    (⟨fun x ↦ ⟨x.val, (exampleBTLTree_vertexDegree_one_iff x.val).mp x.isLeaf⟩,
      fun x ↦ ⟨x.1, (exampleBTLTree_vertexDegree_one_iff x.1).mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : exampleBTLTree.Leaves ≃ {v : Fin 4 // v ≠ 0})).trans
    (show Fintype.card {v : Fin 4 // v ≠ 0} = 3 by decide)

private lemma exampleBTLTree_dist_eq_of_ne {u v : exampleBTLTree.Leaves} (huv : u ≠ v) :
    dist u v = (u.val.val + v.val.val : ℝ) := by
  have hu0 : u.val ≠ 0 := (exampleBTLTree_vertexDegree_one_iff u.val).mp u.isLeaf
  have hv0 : v.val ≠ 0 := (exampleBTLTree_vertexDegree_one_iff v.val).mp v.isLeaf
  let p : exampleBTLTree.graph.Walk u.val v.val :=
    Walk.cons (SimpleGraph.starGraph_center_adj' hu0.symm)
      (Walk.cons (SimpleGraph.starGraph_center_adj hv0.symm) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]; change ([u.val, 0, v.val] : List (Fin 4)).Nodup
    simp [hu0, hv0.symm, show u.val ≠ v.val from fun h ↦ huv (WeightedTree.Leaves.ext h)]
  rw [WeightedTree.leaves_dist_eq,
    exampleBTLTree.isTree.weightedDist_eq_uniquePath_weight
      (fun _ _ h ↦ exampleBTLTree.isPosEdgeWeight.nonneg h),
    ← exampleBTLTree.isTree.uniquePath_eq_of_isPath hp]
  simp [p, exampleBTLTree, SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil]

/-- The leaf space `exampleBTLTree.Leaves` has distinct pairwise distances (`3, 4, 5`). -/
theorem exampleBTLTree_hasDistinctPairwiseDist :
    HasDistinctPairwiseDist exampleBTLTree.Leaves := by
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne hdist
  rw [exampleBTLTree_dist_eq_of_ne hab, exampleBTLTree_dist_eq_of_ne hcd] at hdist
  have ha0 := Fin.val_ne_of_ne ((exampleBTLTree_vertexDegree_one_iff a.val).mp a.isLeaf)
  have hb0 := Fin.val_ne_of_ne ((exampleBTLTree_vertexDegree_one_iff b.val).mp b.isLeaf)
  have hc0 := Fin.val_ne_of_ne ((exampleBTLTree_vertexDegree_one_iff c.val).mp c.isLeaf)
  have hd0 := Fin.val_ne_of_ne ((exampleBTLTree_vertexDegree_one_iff d.val).mp d.isLeaf)
  have hab_val := Fin.val_ne_of_ne (fun h ↦ hab (WeightedTree.Leaves.ext h))
  have hcd_val := Fin.val_ne_of_ne (fun h ↦ hcd (WeightedTree.Leaves.ext h))
  have hsum : a.val.val + b.val.val = c.val.val + d.val.val := by exact_mod_cast hdist
  have := a.val.isLt; have := b.val.isLt; have := c.val.isLt; have := d.val.isLt
  have hor : (a.val.val = c.val.val ∧ b.val.val = d.val.val) ∨
      (a.val.val = d.val.val ∧ b.val.val = c.val.val) := by omega
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (Or.inl ⟨WeightedTree.Leaves.ext (Fin.ext h1), WeightedTree.Leaves.ext (Fin.ext h2)⟩)
  · exact hne (Or.inr ⟨WeightedTree.Leaves.ext (Fin.ext h1), WeightedTree.Leaves.ext (Fin.ext h2)⟩)

/-- Every $\pi_{1,2}$- or $\pi_{2,2}$-invariant probability measure on `exampleBTLTree.Leaves` is
omnipresent. -/
theorem exampleBTLTree_invariant_implies_omnipresent
    (θ : ProbabilityMeasure exampleBTLTree.Leaves)
    (hinv : nearestStationary θ 1 2 = θ ∨ nearestStationary θ 2 2 = θ) : IsOmnipresent θ :=
  btl_invariant_implies_omnipresent exampleBTLTree exampleBTLTree_hasDistinctPairwiseDist θ hinv

/-- On `exampleBTLTree.Leaves`, a probability distribution is fixed by $\pi_{1,2}$ (respectively
$\pi_{2,2}$) if and only if it is omnipresent. -/
theorem exampleBTLTree_invariant_iff_omnipresent (θ : ProbabilityMeasure exampleBTLTree.Leaves) :
    (nearestStationary θ 1 2 = θ ↔ IsOmnipresent θ) ∧
      (nearestStationary θ 2 2 = θ ↔ IsOmnipresent θ) :=
  btl_invariant_iff_omnipresent exampleBTLTree exampleBTLTree_hasDistinctPairwiseDist θ

end StarThreeLeafWitness

section SevenLeafWitness

/-- Parent map for the `12`-vertex (`5` branchpoints `0..4`, `7` leaves `5..11`) binary tree with
edges `(0,1), (0,2), (0,3), (3,4), (1,5), (1,6), (2,7), (2,8), (3,9), (4,10), (4,11)`. -/
private def sevenLeafParent : Fin 12 → Fin 12 := ![0, 0, 0, 0, 3, 1, 1, 2, 2, 3, 4, 4]

private lemma sevenLeafParent_lt : ∀ v : Fin 12, v ≠ 0 → (sevenLeafParent v).val < v.val := by
  decide

private def sevenLeafGraph : SimpleGraph (Fin 12) where
  Adj u v := (u ≠ 0 ∧ sevenLeafParent u = v) ∨ (v ≠ 0 ∧ sevenLeafParent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v hv ↦ by
    rcases hv with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
      exact Nat.ne_of_lt (sevenLeafParent_lt v hne) (congrArg Fin.val heq)⟩

private local instance instDecidableRelSevenLeafGraphAdj : DecidableRel sevenLeafGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u ≠ 0 ∧ sevenLeafParent u = v) ∨
    (v ≠ 0 ∧ sevenLeafParent v = u)))

private lemma sevenLeafGraph_degree :
    ∀ v : Fin 12, sevenLeafGraph.degree v = if v.val < 5 then 3 else 1 := by decide

private lemma sevenLeafGraph_reachable_zero : ∀ v : Fin 12, sevenLeafGraph.Reachable 0 v := by
  intro v; induction h : v.val using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = 0
    · subst hv; exact Reachable.refl 0
    · exact (ih (sevenLeafParent v).val (h ▸ sevenLeafParent_lt v hv) (sevenLeafParent v)
        rfl).trans (Adj.reachable (Or.inr ⟨hv, rfl⟩))

private lemma sevenLeafGraph_isTree : sevenLeafGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ (sevenLeafGraph_reachable_zero u).symm.trans
    (sevenLeafGraph_reachable_zero v)⟩, ?_⟩
  have hsum : ∑ v : Fin 12, sevenLeafGraph.degree v = 22 := by
    simp_rw [sevenLeafGraph_degree]; decide
  have hhand := sevenLeafGraph.sum_degrees_eq_twice_card_edges
  have hcard : Nat.card sevenLeafGraph.edgeSet = #sevenLeafGraph.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
  have hV : Nat.card (Fin 12) = 12 := Nat.card_fin 12
  omega

private def edgeBitIdx : Sym2 (Fin 12) → ℕ :=
  Sym2.lift ⟨fun u v : Fin 12 ↦ max u.val v.val, fun u v ↦ Nat.max_comm u.val v.val⟩

private def edgeBitWeight (u v : Fin 12) : ℝ :=
  ((2 ^ max u.val v.val : ℕ) : ℝ)

/-- Explicit `12`-vertex weighted binary tree with `5` internal degree-`3` branchpoints `0..4`,
`7` degree-`1` leaves `5..11`, and dyadic edge weights `2 ^ max(u, v)`. -/
def sevenLeafBTLTree : WeightedTree (Fin 12) where
  graph := sevenLeafGraph
  isTree := sevenLeafGraph_isTree
  weight := edgeBitWeight
  isPosEdgeWeight := (SimpleGraph.isPosEdgeWeight_iff _ _).mpr
    ⟨fun _ _ _ ↦ by dsimp [edgeBitWeight]; positivity,
     fun _ _ ↦ by dsimp [edgeBitWeight]; rw [Nat.max_comm]⟩

private lemma sevenLeafBTLTree_vertexDegree (v : Fin 12) :
    sevenLeafBTLTree.vertexDegree v = if v.val < 5 then 3 else 1 := by
  let _ : DecidableRel sevenLeafBTLTree.graph.Adj := instDecidableRelSevenLeafGraphAdj
  exact (sevenLeafBTLTree.vertexDegree_eq_degree v).trans (sevenLeafGraph_degree v)

/-- `sevenLeafBTLTree` is a binary tree: vertices `0..4` have degree `3` and vertices `5..11` have
degree `1`. -/
theorem sevenLeafBTLTree_isBinaryTree : sevenLeafBTLTree.IsBinaryTree :=
  WeightedTree.isBinaryTree_iff.mpr fun v ↦ by
    rw [sevenLeafBTLTree_vertexDegree v]; by_cases hv : v.val < 5 <;> simp [hv]

/-- `sevenLeafBTLTree` has `7` leaves (`5, 6, 7, 8, 9, 10, 11`). -/
theorem sevenLeafBTLTree_card_leaves : Fintype.card sevenLeafBTLTree.Leaves = 7 := by
  have hiff : ∀ v : Fin 12, sevenLeafBTLTree.vertexDegree v = 1 ↔ 5 ≤ v.val := fun v ↦ by
    rw [sevenLeafBTLTree_vertexDegree v]; by_cases hv : v.val < 5 <;> simp [hv]; omega
  exact (Fintype.card_congr
    (⟨fun x ↦ ⟨x.val, (hiff x.val).mp x.isLeaf⟩,
      fun x ↦ ⟨x.1, (hiff x.1).mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : sevenLeafBTLTree.Leaves ≃ {v : Fin 12 // 5 ≤ v.val})).trans
    (show Fintype.card {v : Fin 12 // 5 ≤ v.val} = 7 by decide)

private lemma edgeBitIdx_injOn_edgeSet : Set.InjOn edgeBitIdx sevenLeafBTLTree.graph.edgeSet := by
  have hcanon : ∀ e ∈ sevenLeafGraph.edgeSet,
      ∃ w : Fin 12, edgeBitIdx e = w.val ∧ e = s(w, sevenLeafParent w) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      change sevenLeafGraph.Adj u v at he; rcases he with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · subst hp; exact ⟨u, Nat.max_eq_left (sevenLeafParent_lt u hu).le, rfl⟩
      · subst hp; exact ⟨v, Nat.max_eq_right (sevenLeafParent_lt v hv).le, Sym2.eq_swap⟩
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨w₁, hw₁, rfl⟩ := hcanon e₁ he₁; obtain ⟨w₂, hw₂, rfl⟩ := hcanon e₂ he₂
  rw [show w₁ = w₂ from Fin.ext (hw₁.symm.trans (heq.trans hw₂))]

private lemma sum_two_pow_lt :
    ∀ (m : ℕ) (A : Finset ℕ), (∀ k ∈ A, k < m) → ∑ k ∈ A, 2 ^ k < 2 ^ m
  | 0, A, hA => by
    rw [Finset.eq_empty_of_forall_notMem fun k hk ↦ Nat.not_lt_zero k (hA k hk)]; decide
  | m + 1, A, hA => by
    have herase := sum_two_pow_lt m (A.erase m) fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk; have := hA k hk'.2; omega
    by_cases hm : m ∈ A
    · have hsum := Finset.add_sum_erase A (fun k ↦ 2 ^ k) hm; rw [pow_succ]; omega
    · rw [← Finset.erase_eq_of_notMem hm, pow_succ]; omega

private lemma sdiff_nonempty_lt_sum_two_pow {X Y : Finset ℕ} {m : ℕ} (hmX : m ∈ X) (hmY : m ∉ Y)
    (hmax : ∀ k ∈ Y, k ≤ m) : ∑ k ∈ Y, 2 ^ k < ∑ k ∈ X, 2 ^ k :=
  (sum_two_pow_lt m Y fun k hk ↦ lt_of_le_of_ne (hmax k hk) fun hkm ↦ hmY (hkm ▸ hk)).trans_le
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmX)

private lemma eq_of_sum_two_pow_eq {A B : Finset ℕ}
    (hsum : ∑ k ∈ A, 2 ^ k = ∑ k ∈ B, 2 ^ k) : A = B := by
  by_contra hne
  let A' : Finset ℕ := A \ B; let B' : Finset ℕ := B \ A
  have huA : (A ∩ B) ∪ A' = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, A']; tauto
  have huB : (A ∩ B) ∪ B' = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, B']; tauto
  have hdisjB : Disjoint (A ∩ B) B' :=
    Finset.inter_comm A B ▸ (disjoint_inf_sdiff : Disjoint (B ∩ A) B')
  have hsum' : ∑ k ∈ A', 2 ^ k = ∑ k ∈ B', 2 ^ k := by
    have h1 : ∑ k ∈ A ∩ B, 2 ^ k + ∑ k ∈ A', 2 ^ k = ∑ k ∈ A, 2 ^ k := by
      rw [← Finset.sum_union disjoint_inf_sdiff, huA]
    have h2 : ∑ k ∈ A ∩ B, 2 ^ k + ∑ k ∈ B', 2 ^ k = ∑ k ∈ B, 2 ^ k := by
      rw [← Finset.sum_union hdisjB, huB]
    omega
  have hne_union : (A' ∪ B').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [Finset.union_eq_empty, sdiff_eq_empty_iff_subset, sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  rcases Finset.mem_union.mp (Finset.max'_mem _ hne_union) with hmA | hmB
  · exact (sdiff_nonempty_lt_sum_two_pow hmA (Finset.disjoint_left.mp disjoint_sdiff_sdiff hmA)
      fun k hk ↦ Finset.le_max' _ k (Finset.mem_union_right A' hk)).ne hsum'.symm
  · exact (sdiff_nonempty_lt_sum_two_pow hmB (Finset.disjoint_right.mp disjoint_sdiff_sdiff hmB)
      fun k hk ↦ Finset.le_max' _ k (Finset.mem_union_left B' hk)).ne hsum'

private lemma leaf_mem_support_eq_endpoints {V : Type*} [Fintype V] (T : WeightedTree V)
    {w : V} (hw_deg : T.vertexDegree w = 1) {c d : V} {q : T.graph.Walk c d} (hq : q.IsPath)
    (hw : w ∈ q.support) : w = c ∨ w = d := by
  induction q with
  | nil => exact Or.inl (by simpa using hw)
  | @cons c x d hadj₁ q' ih =>
    rw [Walk.cons_isPath_iff] at hq; rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Or.inl rfl
    · rcases ih hq.1 hw' with rfl | rfl
      · cases q' with
        | nil => exact Or.inr rfl
        | @cons _ y _ hadj₂ q'' =>
          rw [WeightedTree.vertexDegree_def] at hw_deg
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hw_deg
          have hc : c = z := Set.mem_singleton_iff.mp (hz ▸ show c ∈ T.graph.neighborSet w from
            hadj₁.symm)
          have hy : y = z := Set.mem_singleton_iff.mp (hz ▸ show y ∈ T.graph.neighborSet w from
            hadj₂)
          exact False.elim (hq.2 (by
            rw [Walk.support_cons, hc.trans hy.symm]
            exact List.mem_cons_of_mem w q''.start_mem_support))
      · exact Or.inr rfl

private lemma start_mem_edges_exists {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    ∀ p : G.Walk a b, ∃ x : V, s(a, x) ∈ p.edges
  | .nil => (hab rfl).elim
  | .cons _ _ => ⟨_, List.mem_cons_self⟩

private lemma sevenLeafBTLTree_walkWeight_eq_edges {u v : Fin 12}
    (p : sevenLeafBTLTree.graph.Walk u v) :
    p.weight edgeBitWeight = (p.edges.map fun e ↦ ((2 ^ edgeBitIdx e : ℕ) : ℝ)).sum := by
  induction p with
  | nil => simp [SimpleGraph.Walk.weight_nil]
  | cons _ q ih => simp [SimpleGraph.Walk.weight_cons, ih, edgeBitIdx, edgeBitWeight]

private lemma sevenLeafBTLTree_walkWeight_isPath {u v : Fin 12}
    {p : sevenLeafBTLTree.graph.Walk u v} (hp : p.IsPath) :
    p.weight edgeBitWeight =
      ((∑ k ∈ (p.edges.map edgeBitIdx).toFinset, 2 ^ k : ℕ) : ℝ) := by
  have hnodup_idx : (p.edges.map edgeBitIdx).Nodup :=
    (List.nodup_map_iff_inj_on (Walk.edges_nodup_of_support_nodup hp.support_nodup)).mpr
      fun _ he₁ _ he₂ heq ↦
        edgeBitIdx_injOn_edgeSet (p.edges_subset_edgeSet he₁) (p.edges_subset_edgeSet he₂) heq
  rw [List.sum_toFinset (fun k ↦ 2 ^ k) hnodup_idx, sevenLeafBTLTree_walkWeight_eq_edges]
  rw [Nat.cast_list_sum, List.map_map, List.map_map]; rfl

/-- All `21` unordered pairs of distinct leaves in `sevenLeafBTLTree.Leaves` have distinct
tree distances. -/
theorem sevenLeafBTLTree_hasDistinctPairwiseDist :
    HasDistinctPairwiseDist sevenLeafBTLTree.Leaves := by
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne hdist
  let p : sevenLeafBTLTree.graph.Walk a.val b.val :=
    sevenLeafBTLTree.isTree.uniquePath a.val b.val
  let q : sevenLeafBTLTree.graph.Walk c.val d.val :=
    sevenLeafBTLTree.isTree.uniquePath c.val d.val
  have hp : p.IsPath := sevenLeafBTLTree.isTree.uniquePath_isPath a.val b.val
  have hq : q.IsPath := sevenLeafBTLTree.isTree.uniquePath_isPath c.val d.val
  rw [WeightedTree.leaves_dist_eq, WeightedTree.leaves_dist_eq,
    sevenLeafBTLTree.isTree.weightedDist_eq_uniquePath_weight
      (fun _ _ h ↦ sevenLeafBTLTree.isPosEdgeWeight.nonneg h),
    sevenLeafBTLTree.isTree.weightedDist_eq_uniquePath_weight
      (fun _ _ h ↦ sevenLeafBTLTree.isPosEdgeWeight.nonneg h)] at hdist
  change p.weight edgeBitWeight = q.weight edgeBitWeight at hdist
  rw [sevenLeafBTLTree_walkWeight_isPath hp, sevenLeafBTLTree_walkWeight_isPath hq] at hdist
  have hfin_eq := eq_of_sum_two_pow_eq (Nat.cast_inj.mp hdist)
  have hedges_sub : ∀ e ∈ p.edges, e ∈ q.edges := fun e hep ↦ by
    have hmem : edgeBitIdx e ∈ (q.edges.map edgeBitIdx).toFinset := by
      rw [← hfin_eq, List.mem_toFinset]; exact List.mem_map_of_mem hep
    obtain ⟨e', he'q, hidx⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    exact edgeBitIdx_injOn_edgeSet (q.edges_subset_edgeSet he'q) (p.edges_subset_edgeSet hep)
      hidx ▸ he'q
  have hab' : a.val ≠ b.val := fun h ↦ hab (WeightedTree.Leaves.ext h)
  obtain ⟨xa, hxa⟩ := start_mem_edges_exists hab' p
  obtain ⟨xb, hxb⟩ := start_mem_edges_exists hab'.symm p.reverse
  rw [Walk.edges_reverse, List.mem_reverse] at hxb
  have ha_supp : a.val ∈ q.support := q.fst_mem_support_of_mem_edges (hedges_sub s(a.val, xa) hxa)
  have hb_supp : b.val ∈ q.support := q.fst_mem_support_of_mem_edges (hedges_sub s(b.val, xb) hxb)
  have ha_end : a = c ∨ a = d :=
    (leaf_mem_support_eq_endpoints sevenLeafBTLTree a.isLeaf hq ha_supp).imp
      (fun h ↦ WeightedTree.Leaves.ext h) (fun h ↦ WeightedTree.Leaves.ext h)
  have hb_end : b = c ∨ b = d :=
    (leaf_mem_support_eq_endpoints sevenLeafBTLTree b.isLeaf hq hb_supp).imp
      (fun h ↦ WeightedTree.Leaves.ext h) (fun h ↦ WeightedTree.Leaves.ext h)
  rcases ha_end with rfl | rfl <;> rcases hb_end with rfl | rfl
  · exact hab rfl
  · exact hne (Or.inl ⟨rfl, rfl⟩)
  · exact hne (Or.inr ⟨rfl, rfl⟩)
  · exact hab rfl

/-- On `sevenLeafBTLTree.Leaves`, a probability distribution is fixed by $\pi_{1,2}$ (respectively
$\pi_{2,2}$) if and only if it is omnipresent. -/
theorem sevenLeafBTLTree_invariant_iff_omnipresent
    (θ : ProbabilityMeasure sevenLeafBTLTree.Leaves) :
    (nearestStationary θ 1 2 = θ ↔ IsOmnipresent θ) ∧
      (nearestStationary θ 2 2 = θ ↔ IsOmnipresent θ) :=
  btl_invariant_iff_omnipresent sevenLeafBTLTree sevenLeafBTLTree_hasDistinctPairwiseDist θ

end SevenLeafWitness

end Papers.arxiv_2403_18153
