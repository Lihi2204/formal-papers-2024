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

public import PaperLib.Geometry.Metric.TreeMetric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Weighted Trees, Gromov $0$-Hyperbolicity, and Distinct Pairwise Distances

Rebases finite weighted trees `WeightedTree V` onto the canonical weighted-graph and tree-metric
carriers `SimpleGraph.IsPosEdgeWeight`, `SimpleGraph.weightedDist`, `SimpleGraph.WeightedMetric`,
and `SimpleGraph.IsTree.isGromovHyperbolicWith_zero_weightedMetric`, defines the leaf space
`WeightedTree.Leaves`, binary trees `WeightedTree.IsBinaryTree`, the branchpoint/leaf counting
identity `WeightedTree.card_internal_add_two_eq_card_leaves`, Gromov $0$-hyperbolicity of
weighted tree leaf spaces, and distinctness of pairwise distances `HasDistinctPairwiseDist`.

## Main declarations

* `Papers.arxiv_2403_18153.WeightedTree`,
  `Papers.arxiv_2403_18153.WeightedTree.WeightedVertices`: finite trees with positive symmetric
  edge weights and canonical `SimpleGraph.WeightedMetric` vertex space.
* `Papers.arxiv_2403_18153.WeightedTree.vertexDegree`,
  `Papers.arxiv_2403_18153.WeightedTree.vertexDegree_eq_degree`,
  `Papers.arxiv_2403_18153.WeightedTree.Leaves`,
  `Papers.arxiv_2403_18153.WeightedTree.IsBinaryTree`,
  `Papers.arxiv_2403_18153.WeightedTree.card_internal_add_two_eq_card_leaves`: classical vertex
  degrees, leaf spaces with induced weighted metric and Borel structure, binary trees, and the
  leaf vs. internal branchpoint identity.
* `Papers.arxiv_2403_18153.WeightedTree.isGromovHyperbolicWith_zero_vertex`,
  `Papers.arxiv_2403_18153.WeightedTree.isGromovHyperbolicWith_zero`: Gromov $0$-hyperbolicity
  of `WeightedTree` vertex metrics and leaf spaces.
* `Papers.arxiv_2403_18153.HasDistinctPairwiseDist`,
  `Papers.arxiv_2403_18153.hasDistinctPairwiseDist_def`,
  `Papers.arxiv_2403_18153.hasDistinctPairwiseDist_iff`,
  `Papers.arxiv_2403_18153.HasDistinctPairwiseDist.subtype`: distinctness of pairwise distances
  on unordered pairs and stability under subspaces.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 6
  (`\label{sec:tree}`, lines 810–870, eq. `\label{distinct}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset SimpleGraph

namespace Papers.arxiv_2403_18153

section WeightedTrees

/-- A finite simple tree equipped with strictly positive symmetric real edge weights. -/
structure WeightedTree (V : Type*) [Fintype V] where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Tree property (connected and acyclic). -/
  isTree : graph.IsTree
  /-- Symmetric real edge weight function on ordered vertex pairs. -/
  weight : V → V → ℝ
  /-- Every edge of `graph` has strictly positive symmetric weight. -/
  isPosEdgeWeight : graph.IsPosEdgeWeight weight

variable {V : Type*} [Fintype V]

/-- Canonical weighted metric space on the vertices of `T`. -/
abbrev WeightedTree.WeightedVertices (T : WeightedTree V) : Type _ :=
  T.graph.WeightedMetric T.weight T.isTree.connected T.isPosEdgeWeight

/-- Classical vertex degree in `T.graph`, defined without requiring decidable adjacency. -/
def WeightedTree.vertexDegree (T : WeightedTree V) (v : V) : ℕ :=
  Set.ncard (T.graph.neighborSet v)

/-- Definitional unfolding of `WeightedTree.vertexDegree`. -/
theorem WeightedTree.vertexDegree_def (T : WeightedTree V) (v : V) :
    T.vertexDegree v = Set.ncard (T.graph.neighborSet v) := by rfl

/-- When adjacency in `T.graph` is decidable, `T.vertexDegree v` equals `T.graph.degree v`. -/
theorem WeightedTree.vertexDegree_eq_degree (T : WeightedTree V) [DecidableRel T.graph.Adj]
    (v : V) : T.vertexDegree v = T.graph.degree v := by
  rw [vertexDegree_def, SimpleGraph.ncard_neighborSet]

/-- A leaf (degree-`1` vertex) of `T`, wrapped as a dedicated carrier backed by
`SimpleGraph.WeightedMetric` so it carries a single canonical measurable structure. -/
@[ext]
structure WeightedTree.Leaves (T : WeightedTree V) where
  /-- Underlying vertex in `T.graph`. -/
  val : V
  /-- Degree-`1` condition characterizing a leaf. -/
  isLeaf : T.vertexDegree val = 1

/-- Finite type instance on `T.Leaves`. -/
instance WeightedTree.instFintypeLeaves (T : WeightedTree V) : Fintype T.Leaves :=
  let _ := Classical.decPred (fun v : V ↦ T.vertexDegree v = 1)
  Fintype.ofEquiv {v : V // T.vertexDegree v = 1}
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.isLeaf⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Induced weighted-tree metric space instance on `T.Leaves` backed by
`SimpleGraph.WeightedMetric`. -/
instance WeightedTree.instMetricSpaceLeaves (T : WeightedTree V) : MetricSpace T.Leaves :=
  MetricSpace.induced
    (fun x : T.Leaves ↦
      T.graph.toWeightedMetric T.weight T.isTree.connected T.isPosEdgeWeight x.val)
    (fun _ _ h ↦ WeightedTree.Leaves.ext (congrArg SimpleGraph.WeightedMetric.val h))
    (@SimpleGraph.instMetricSpaceWeightedMetric _ T.graph (fun _ ↦ Fintype.ofFinite _)
      T.weight T.isTree.connected T.isPosEdgeWeight)

/-- Borel measurable space instance on `T.Leaves`. -/
instance WeightedTree.instMeasurableSpaceLeaves (T : WeightedTree V) :
    MeasurableSpace T.Leaves := borel T.Leaves

/-- Borel space instance on `T.Leaves`. -/
instance WeightedTree.instBorelSpaceLeaves (T : WeightedTree V) : BorelSpace T.Leaves := ⟨rfl⟩

@[simp]
theorem WeightedTree.leaves_dist_eq (T : WeightedTree V) (u v : T.Leaves) :
    Dist.dist u v = T.graph.weightedDist T.weight u.val v.val := by rfl

@[simp]
theorem WeightedTree.leaves_val_degree (T : WeightedTree V) (u : T.Leaves) :
    T.vertexDegree u.val = 1 := u.isLeaf

/-- A weighted tree is a binary tree if every vertex has degree `1` (leaf) or `3` (branchpoint).
-/
def WeightedTree.IsBinaryTree (T : WeightedTree V) : Prop :=
  ∀ v : V, T.vertexDegree v = 1 ∨ T.vertexDegree v = 3

/-- Definitional unfolding of `WeightedTree.IsBinaryTree`. -/
theorem WeightedTree.isBinaryTree_def (T : WeightedTree V) :
    T.IsBinaryTree = (∀ v : V, T.vertexDegree v = 1 ∨ T.vertexDegree v = 3) := by rfl

/-- Characterization of `WeightedTree.IsBinaryTree`. -/
@[simp, grind =]
theorem WeightedTree.isBinaryTree_iff {T : WeightedTree V} :
    T.IsBinaryTree ↔ ∀ v : V, T.vertexDegree v = 1 ∨ T.vertexDegree v = 3 := by rfl

/-- In a binary tree, the number of degree-`3` internal branchpoints plus `2` equals the number of
leaves. -/
theorem WeightedTree.card_internal_add_two_eq_card_leaves (T : WeightedTree V)
    (hbin : T.IsBinaryTree) :
    #{v : V | T.vertexDegree v = 3} + 2 = Fintype.card T.Leaves := by
  classical
  let _ : DecidableRel T.graph.Adj := Classical.decRel _
  let L : Finset V := Finset.univ.filter fun v ↦ T.vertexDegree v = 1
  let I : Finset V := Finset.univ.filter fun v ↦ T.vertexDegree v = 3
  have hdisj : Disjoint L I := by rw [Finset.disjoint_filter]; intro v _ h1 h3; omega
  have hunion : L ∪ I = Finset.univ := by
    ext v; simp only [L, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hbin v⟩
  have hcardV : L.card + I.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdeg_sum : ∑ v : V, T.graph.degree v = L.card + 3 * I.card := by
    have hsplit : ∑ v : V, T.graph.degree v =
        ∑ v ∈ L, T.graph.degree v + ∑ v ∈ I, T.graph.degree v := by
      rw [← Finset.sum_union hdisj, hunion]
    have hL : ∑ v ∈ L, T.graph.degree v = L.card := by
      have hcongr : ∑ v ∈ L, T.graph.degree v = ∑ _v ∈ L, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [← T.vertexDegree_eq_degree v]
          exact (Finset.mem_filter.mp hv).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
    have hI : ∑ v ∈ I, T.graph.degree v = 3 * I.card := by
      have hcongr : ∑ v ∈ I, T.graph.degree v = ∑ _v ∈ I, 3 :=
        Finset.sum_congr rfl fun v hv ↦ by
          rw [← T.vertexDegree_eq_degree v]
          exact (Finset.mem_filter.mp hv).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsplit, hL, hI]
  have hhand : ∑ v : V, T.graph.degree v = 2 * #T.graph.edgeFinset := by
    convert T.graph.sum_degrees_eq_twice_card_edges
  have htree : #T.graph.edgeFinset + 1 = Fintype.card V := T.isTree.card_edgeFinset
  have hleaves : Fintype.card T.Leaves = L.card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun x ↦ ⟨x.val, x.isLeaf⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  change I.card + 2 = Fintype.card T.Leaves
  omega

/-- Every locally finite weighted tree vertex space `T.WeightedVertices` is Gromov `0`-hyperbolic.
-/
theorem WeightedTree.isGromovHyperbolicWith_zero_vertex (T : WeightedTree V)
    [T.graph.LocallyFinite] :
    Metric.IsGromovHyperbolicWith 0 T.WeightedVertices :=
  T.isTree.isGromovHyperbolicWith_zero_weightedMetric T.isPosEdgeWeight

/-- Every leaf space `T.Leaves` of a weighted tree is Gromov `0`-hyperbolic. -/
theorem WeightedTree.isGromovHyperbolicWith_zero (T : WeightedTree V) :
    Metric.IsGromovHyperbolicWith 0 T.Leaves := by
  have _ : T.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let f : T.Leaves → T.WeightedVertices :=
    fun x ↦ T.graph.toWeightedMetric T.weight T.isTree.connected T.isPosEdgeWeight x.val
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ ↦ by
    rw [SimpleGraph.dist_toWeightedMetric, WeightedTree.leaves_dist_eq]
  exact hf.isGromovHyperbolicWith
    (T.isTree.isGromovHyperbolicWith_zero_weightedMetric T.isPosEdgeWeight)

end WeightedTrees

section DistinctPairwiseDist

/-- Distinct unordered pairs of distinct points have distinct distances. -/
def HasDistinctPairwiseDist (S : Type*) [PseudoMetricSpace S] : Prop :=
  let _ := Classical.decEq S
  ∀ a b c d : S, a ≠ b → c ≠ d → ({a, b} : Finset S) ≠ {c, d} → dist a b ≠ dist c d

/-- Definitional unfolding of `HasDistinctPairwiseDist`. -/
theorem hasDistinctPairwiseDist_def (S : Type*) [PseudoMetricSpace S] :
    HasDistinctPairwiseDist S =
      (let _ := Classical.decEq S
      ∀ a b c d : S, a ≠ b → c ≠ d → ({a, b} : Finset S) ≠ {c, d} → dist a b ≠ dist c d) := by
  rfl

/-- Logical characterization of `HasDistinctPairwiseDist`. -/
@[simp, grind =]
theorem hasDistinctPairwiseDist_iff {S : Type*} [PseudoMetricSpace S] :
    HasDistinctPairwiseDist S ↔
      ∀ a b c d : S, a ≠ b → c ≠ d → ¬(a = c ∧ b = d ∨ a = d ∧ b = c) →
        dist a b ≠ dist c d := by
  classical
  refine ⟨fun h a b c d hab hcd hne ↦ h a b c d hab hcd fun heq ↦ hne ?_,
    fun h a b c d hab hcd hne ↦ h a b c d hab hcd fun heq ↦ hne ?_⟩
  · have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Finset S) := by rw [← heq]; simp
      simpa using this
    have hb : b = c ∨ b = d := by
      have : b ∈ ({c, d} : Finset S) := by rw [← heq]; simp
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hab rfl).elim
  · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm _ _

/-- Any subspace of a pseudometric space with distinct pairwise distances also has distinct
pairwise distances. -/
theorem HasDistinctPairwiseDist.subtype {S : Type*} [PseudoMetricSpace S]
    (h : HasDistinctPairwiseDist S) (p : S → Prop) :
    HasDistinctPairwiseDist (Subtype p) := by
  rw [hasDistinctPairwiseDist_iff]
  intro a b c d hab hcd hne heq
  apply (hasDistinctPairwiseDist_iff.mp h) a.1 b.1 c.1 d.1
    (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hcd)
    (fun hpair ↦ hne (by
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
  exact heq

end DistinctPairwiseDist

end Papers.arxiv_2403_18153
