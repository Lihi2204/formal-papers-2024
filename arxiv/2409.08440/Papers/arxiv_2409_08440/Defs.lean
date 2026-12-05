module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.TernaryTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Maximum Agreement Forests on Unrooted Binary Trees

This module defines the mathematical objects of Dempsey, van Iersel, Jones, and Zeh
(`arXiv:2409.08440`, Sections 2–5) on canonical `Mathlib` and `PaperLib` carriers:

* Unrooted binary phylogenetic trees `BinaryPhyloTree X` on a taxon set `X`, built directly on
  `SimpleGraph.IsTernaryTree` (from `TernaryTree`).
* Leaf-preserving isomorphism `BinaryPhyloTree.IsIso`, minimal subtrees `BinaryPhyloTree.subtree`
  (via `SimpleGraph.subtreeHull`), degree-2-suppressed restrictions `BinaryPhyloTree.restrict`
  (via `suppressDegTwo`), and restricted isomorphism `BinaryPhyloTree.RestrictIso`.
* Quartet trees and splits `BinaryPhyloTree.HasQuartetSplit` (via `SimpleGraph.quartetTree`),
  incompatible quartets `incompatibleQuartets`, and leaf-pair path edge sets `quartetEdges`
  (`ℒ(Q)`).
* Agreement forests `IsAgreementForest`, maximum agreement forests `IsMaxAgreementForest`, and
  edge-cut partitions `partitionOfEdges` (`ℱ_E`) on `Finpartition (Set.univ : Set X)`.
* The Van Wersch et al. ILP formulation (`IsILPFeasible`, `IsILPOptimal`), its LP relaxation
  (`IsLPFeasible`, `IsLPOptimal`, `lpObj`), optimal values (`ilpOptVal`, `lpOptVal`), and
  integrality gap (`integralityGap`).
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

/-! ### 0. Degree-2 Vertex Suppression -/

/-- Suppress all degree-`2` vertices of a simple graph `G`: two remaining vertices `a, b`
(each having neighbor-set cardinality `≠ 2`) are adjacent iff `a ≠ b` and there exists a path
between `a` and `b` in `G` whose strictly internal vertices all have degree `2`. -/
def suppressDegTwo {V : Type*} (G : SimpleGraph V) :
    SimpleGraph {v : V | (G.neighborSet v).ncard ≠ 2} where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk a.1 b.1, p.IsPath ∧
    ∀ w ∈ p.support, w ≠ a.1 → w ≠ b.1 → (G.neighborSet w).ncard = 2
  symm := ⟨by
    rintro a b ⟨hne, p, hp, hw⟩
    refine ⟨hne.symm, p.reverse, hp.reverse, fun w hmem hwb hwa ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hmem
    exact hw w hmem hwa hwb⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `suppressDegTwo`. -/
theorem suppressDegTwo_adj {V : Type*} {G : SimpleGraph V}
    {a b : {v : V | (G.neighborSet v).ncard ≠ 2}} :
    (suppressDegTwo G).Adj a b ↔
      a ≠ b ∧ ∃ p : G.Walk a.1 b.1, p.IsPath ∧
        ∀ w ∈ p.support, w ≠ a.1 → w ≠ b.1 → (G.neighborSet w).ncard = 2 :=
  Iff.rfl

/-! ### 1. Binary Phylogenetic Trees -/

/-- An unrooted binary phylogenetic tree on taxon set `X`: a finite ternary tree (connected acyclic
simple graph in which every vertex has degree `1` or `3`) whose leaves (degree-`1` vertices) are
bijectively labelled by `X`. -/
structure BinaryPhyloTree (X : Type u) where
  /-- The underlying vertex type of the tree. -/
  V : Type u
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The graph is a finite ternary tree (all vertex degrees are `1` or `3`). -/
  isTernary : graph.IsTernaryTree
  /-- Injection sending each taxon to its corresponding leaf vertex. -/
  leaf : X ↪ V
  /-- The image of `leaf` is precisely the set of leaves (degree-`1` vertices) of `graph`. -/
  range_leaf : Set.range leaf = {v : V | (graph.neighborSet v).ncard = 1}

namespace BinaryPhyloTree

variable {X : Type u}

/-- The underlying graph of a binary phylogenetic tree is a tree. -/
theorem isTree (T : BinaryPhyloTree X) : T.graph.IsTree :=
  T.isTernary.isTree

/-- The vertex set of a binary phylogenetic tree is finite. -/
theorem finite_V (T : BinaryPhyloTree X) : Finite T.V :=
  T.isTernary.finite

/-- The taxon set `X` of a binary phylogenetic tree is finite. -/
theorem finite_X (T : BinaryPhyloTree X) : Finite X := by
  have := T.finite_V
  exact Finite.of_injective T.leaf T.leaf.injective

/-- Every leaf vertex `T.leaf x` has neighbor-set cardinality `1`. -/
theorem ncard_neighborSet_leaf (T : BinaryPhyloTree X) (x : X) :
    (T.graph.neighborSet (T.leaf x)).ncard = 1 := by
  have hx : T.leaf x ∈ Set.range T.leaf := ⟨x, rfl⟩
  rw [T.range_leaf] at hx
  exact hx

/-- A vertex `v` is in the range of `T.leaf` iff its neighbor set has cardinality `1`. -/
theorem mem_range_leaf_iff (T : BinaryPhyloTree X) {v : T.V} :
    v ∈ Set.range T.leaf ↔ (T.graph.neighborSet v).ncard = 1 := by
  rw [T.range_leaf, Set.mem_ofPred_eq]

/-- A vertex `v` is internal (`v ∉ Set.range T.leaf`) iff its neighbor set has cardinality `3`. -/
theorem notMem_range_leaf_iff (T : BinaryPhyloTree X) {v : T.V} :
    v ∉ Set.range T.leaf ↔ (T.graph.neighborSet v).ncard = 3 := by
  rw [T.mem_range_leaf_iff]
  rcases T.isTernary.ncard_neighborSet v with h1 | h3
  · simp [h1]
  · simp [h3]

/-- Every binary phylogenetic tree has at least two taxa. -/
theorem two_le_ncard_univ (T : BinaryPhyloTree X) : 2 ≤ (Set.univ : Set X).ncard := by
  classical
  have := T.finite_V
  let _ : Fintype T.V := Fintype.ofFinite T.V
  have h2 : 2 ≤ T.graph.leaves.card := T.isTernary.two_le_card_leaves
  have himg : T.leaf '' (Set.univ : Set X) = (T.graph.leaves : Set T.V) := by
    ext v
    simp only [Set.image_univ, T.mem_range_leaf_iff, Finset.mem_coe, mem_leaves_iff_ncard_eq_one]
  rw [← Set.ncard_image_of_injective (Set.univ : Set X) T.leaf.injective, himg,
    Set.ncard_coe_finset]
  exact h2

/-- The taxon set of any binary phylogenetic tree is nonempty. -/
theorem nonempty_X (T : BinaryPhyloTree X) : Nonempty X := by
  have h2 := T.two_le_ncard_univ
  have hne : (Set.univ : Set X).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  exact ⟨hne.some⟩

/-- The edge set of `T.graph` is finite. -/
theorem finite_edgeSet (T : BinaryPhyloTree X) : T.graph.edgeSet.Finite := by
  have := T.finite_V
  exact Set.toFinite _

/-- The finite set of edges `E(T)` of a binary phylogenetic tree `T`. -/
noncomputable def edges (T : BinaryPhyloTree X) : Finset (Sym2 T.V) :=
  T.finite_edgeSet.toFinset

/-- Membership in `T.edges` is membership in `T.graph.edgeSet`. -/
@[simp]
theorem mem_edges_iff (T : BinaryPhyloTree X) {e : Sym2 T.V} :
    e ∈ T.edges ↔ e ∈ T.graph.edgeSet :=
  Set.Finite.mem_toFinset T.finite_edgeSet

/-- The coercion of `T.edges` to a set is `T.graph.edgeSet`. -/
@[simp]
theorem coe_edges (T : BinaryPhyloTree X) : (T.edges : Set (Sym2 T.V)) = T.graph.edgeSet := by
  ext e
  simp

/-! ### 2. Isomorphism, Minimal Subtrees, and Restrictions -/

/-- Two binary phylogenetic trees `T₁` and `T₂` over the same taxon set `X` are *isomorphic*
(`T₁ ≅ T₂`) if there exists a graph isomorphism preserving every leaf label. -/
def IsIso (T₁ T₂ : BinaryPhyloTree X) : Prop :=
  ∃ φ : T₁.graph ≃g T₂.graph, ∀ x : X, φ (T₁.leaf x) = T₂.leaf x

/-- Characterization of leaf-preserving isomorphism `T₁.IsIso T₂`. -/
theorem isIso_iff {T₁ T₂ : BinaryPhyloTree X} :
    T₁.IsIso T₂ ↔ ∃ φ : T₁.graph ≃g T₂.graph, ∀ x : X, φ (T₁.leaf x) = T₂.leaf x :=
  Iff.rfl

/-- `IsIso` is reflexive. -/
theorem IsIso.refl (T : BinaryPhyloTree X) : T.IsIso T :=
  ⟨Iso.refl, fun _ ↦ rfl⟩

/-- `IsIso` is symmetric. -/
theorem IsIso.symm {T₁ T₂ : BinaryPhyloTree X} (h : T₁.IsIso T₂) : T₂.IsIso T₁ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x ↦ ?_⟩
  rw [← hφ x, φ.symm_apply_apply]

/-- `IsIso` is transitive. -/
theorem IsIso.trans {T₁ T₂ T₃ : BinaryPhyloTree X} (h₁₂ : T₁.IsIso T₂) (h₂₃ : T₂.IsIso T₃) :
    T₁.IsIso T₃ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁₂
  obtain ⟨φ₂, hφ₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, fun x ↦ ?_⟩
  simp [hφ₁ x, hφ₂ x]

/-- For `Y ⊆ X`, `T.subtree Y` is the minimal subtree `T[Y]` of `T` connecting all leaves in `Y`. -/
noncomputable def subtree (T : BinaryPhyloTree X) (Y : Set X) : T.graph.Subgraph :=
  T.graph.subtreeHull (T.leaf '' Y)

/-- `T.subtree Y` equals the subtree hull of `T.leaf '' Y`. -/
theorem subtree_eq_subtreeHull (T : BinaryPhyloTree X) (Y : Set X) :
    T.subtree Y = T.graph.subtreeHull (T.leaf '' Y) := by
  rfl

/-- Every leaf of `Y` lies in the vertex set of `T.subtree Y`. -/
theorem leaf_mem_subtree_verts (T : BinaryPhyloTree X) {Y : Set X} {x : X} (hx : x ∈ Y) :
    T.leaf x ∈ (T.subtree Y).verts :=
  subset_verts_subtreeHull T.graph (T.leaf '' Y) ⟨x, hx, rfl⟩

/-- For nonempty `Y ⊆ X`, `T.subtree Y` is a subtree of `T.graph`. -/
theorem isSubtree_subtree (T : BinaryPhyloTree X) {Y : Set X} (hY : Y.Nonempty) :
    (T.subtree Y).IsSubtree :=
  T.isTree.isSubtree_subtreeHull (hY.image T.leaf)

/-- Monotonicity of `T.subtree` in the leaf subset `Y`. -/
theorem subtree_mono (T : BinaryPhyloTree X) {Y₁ Y₂ : Set X} (h : Y₁ ⊆ Y₂) :
    T.subtree Y₁ ≤ T.subtree Y₂ :=
  subtreeHull_mono (Set.image_mono h)

/-- For any `x ∈ Y`, the neighbor set of `T.leaf x` inside `(T.subtree Y).coe` has cardinality
at most `1` (hence never `2`). -/
theorem ncard_neighborSet_leaf_subtree_ne_two (T : BinaryPhyloTree X) {Y : Set X} {x : X}
    (hx : x ∈ Y) :
    ((T.subtree Y).coe.neighborSet ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩).ncard ≠ 2 := by
  have := T.finite_V
  have hsub : Subtype.val '' (T.subtree Y).coe.neighborSet
      ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩ ⊆ T.graph.neighborSet (T.leaf x) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (T.subtree Y).adj_sub hw
  have hle : ((T.subtree Y).coe.neighborSet ⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩).ncard ≤
      (T.graph.neighborSet (T.leaf x)).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [T.ncard_neighborSet_leaf x] at hle
  omega

/-- The degree-`2`-suppressed restriction `T|_Y` of `T` to a leaf subset `Y ⊆ X`. -/
noncomputable def restrict (T : BinaryPhyloTree X) (Y : Set X) :
    SimpleGraph {v : (T.subtree Y).verts | ((T.subtree Y).coe.neighborSet v).ncard ≠ 2} :=
  suppressDegTwo (T.subtree Y).coe

/-- `T.restrict Y` is `suppressDegTwo (T.subtree Y).coe`. -/
theorem restrict_eq_suppressDegTwo (T : BinaryPhyloTree X) (Y : Set X) :
    T.restrict Y = suppressDegTwo (T.subtree Y).coe := by
  rfl

/-- The vertex corresponding to a taxon `x ∈ Y` inside the restricted tree `T.restrict Y`. -/
def restrictLeaf (T : BinaryPhyloTree X) (Y : Set X) (x : X) (hx : x ∈ Y) :
    {v : (T.subtree Y).verts | ((T.subtree Y).coe.neighborSet v).ncard ≠ 2} :=
  ⟨⟨T.leaf x, T.leaf_mem_subtree_verts hx⟩, T.ncard_neighborSet_leaf_subtree_ne_two hx⟩

/-- The underlying vertex in `(T.subtree Y).verts` of `T.restrictLeaf Y x hx` is `T.leaf x`. -/
@[simp]
theorem restrictLeaf_val (T : BinaryPhyloTree X) (Y : Set X) (x : X) (hx : x ∈ Y) :
    (T.restrictLeaf Y x hx).1.1 = T.leaf x := by
  rfl

/-- Two binary phylogenetic trees `T₁, T₂` have isomorphic restrictions on `Y ⊆ X` (`T₁|_Y ≅ T₂|_Y`)
if there is a graph isomorphism `T₁.restrict Y ≃g T₂.restrict Y` preserving every taxon `x ∈ Y`. -/
def RestrictIso (T₁ T₂ : BinaryPhyloTree X) (Y : Set X) : Prop :=
  ∃ φ : T₁.restrict Y ≃g T₂.restrict Y,
    ∀ (x : X) (hx : x ∈ Y), φ (T₁.restrictLeaf Y x hx) = T₂.restrictLeaf Y x hx

/-- Characterization of restricted isomorphism `T₁.RestrictIso T₂ Y`. -/
theorem restrictIso_iff {T₁ T₂ : BinaryPhyloTree X} {Y : Set X} :
    T₁.RestrictIso T₂ Y ↔
      ∃ φ : T₁.restrict Y ≃g T₂.restrict Y,
        ∀ (x : X) (hx : x ∈ Y), φ (T₁.restrictLeaf Y x hx) = T₂.restrictLeaf Y x hx :=
  Iff.rfl

/-- `RestrictIso` is reflexive. -/
theorem RestrictIso.refl (T : BinaryPhyloTree X) (Y : Set X) : T.RestrictIso T Y :=
  ⟨Iso.refl, fun _ _ ↦ rfl⟩

/-- `RestrictIso` is symmetric. -/
theorem RestrictIso.symm {T₁ T₂ : BinaryPhyloTree X} {Y : Set X} (h : T₁.RestrictIso T₂ Y) :
    T₂.RestrictIso T₁ Y := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x hx ↦ ?_⟩
  rw [← hφ x hx, φ.symm_apply_apply]

/-- `RestrictIso` is transitive. -/
theorem RestrictIso.trans {T₁ T₂ T₃ : BinaryPhyloTree X} {Y : Set X}
    (h₁₂ : T₁.RestrictIso T₂ Y) (h₂₃ : T₂.RestrictIso T₃ Y) : T₁.RestrictIso T₃ Y := by
  obtain ⟨φ₁, hφ₁⟩ := h₁₂
  obtain ⟨φ₂, hφ₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, fun x hx ↦ ?_⟩
  simp [hφ₁ x hx, hφ₂ x hx]

/-! ### 3. Quartets and Leaf-Pair Edge Sets `ℒ(Q)` -/

/-- `T.HasQuartetSplit a b c d` holds when `a, b, c, d` are pairwise distinct taxa and
`T|_{\{a, b, c, d\}} ≅ ab|cd`, modeled directly via `SimpleGraph.quartetTree` (where leaves `2, 3`
share internal neighbor `0`, leaves `4, 5` share internal neighbor `1`, and `0` is adjacent to
`1`). -/
def HasQuartetSplit (T : BinaryPhyloTree X) (a b c d : X) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∃ φ : T.restrict {a, b, c, d} ≃g SimpleGraph.quartetTree,
    φ (T.restrictLeaf {a, b, c, d} a (by simp)) = 2 ∧
    φ (T.restrictLeaf {a, b, c, d} b (by simp)) = 3 ∧
    φ (T.restrictLeaf {a, b, c, d} c (by simp)) = 4 ∧
    φ (T.restrictLeaf {a, b, c, d} d (by simp)) = 5

/-- Characterization of `T.HasQuartetSplit a b c d`. -/
theorem hasQuartetSplit_iff (T : BinaryPhyloTree X) {a b c d : X} :
    T.HasQuartetSplit a b c d ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∃ φ : T.restrict {a, b, c, d} ≃g SimpleGraph.quartetTree,
        φ (T.restrictLeaf {a, b, c, d} a (by simp)) = 2 ∧
        φ (T.restrictLeaf {a, b, c, d} b (by simp)) = 3 ∧
        φ (T.restrictLeaf {a, b, c, d} c (by simp)) = 4 ∧
        φ (T.restrictLeaf {a, b, c, d} d (by simp)) = 5 :=
  Iff.rfl

/-- For a quartet `Q ⊆ X`, `T.quartetEdges Q` is the edge set `ℒ(Q)` of `T[{a, b}] ∪ T[{c, d}]`
whenever `Q = {a, b, c, d}` satisfies `T|_Q ≅ ab|cd`. -/
def quartetEdges (T : BinaryPhyloTree X) (Q : Set X) : Set (Sym2 T.V) :=
  {e | ∃ a b c d : X, Q = {a, b, c, d} ∧ T.HasQuartetSplit a b c d ∧
    (e ∈ (T.subtree {a, b}).edgeSet ∨ e ∈ (T.subtree {c, d}).edgeSet)}

/-- Membership characterization for `T.quartetEdges Q`. -/
theorem mem_quartetEdges_iff (T : BinaryPhyloTree X) {Q : Set X} {e : Sym2 T.V} :
    e ∈ T.quartetEdges Q ↔
      ∃ a b c d : X, Q = {a, b, c, d} ∧ T.HasQuartetSplit a b c d ∧
        (e ∈ (T.subtree {a, b}).edgeSet ∨ e ∈ (T.subtree {c, d}).edgeSet) :=
  Iff.rfl

/-- Every edge of `T.quartetEdges Q` belongs to `T.graph.edgeSet`. -/
theorem quartetEdges_subset_edgeSet (T : BinaryPhyloTree X) (Q : Set X) :
    T.quartetEdges Q ⊆ T.graph.edgeSet := by
  rintro e ⟨a, b, c, d, -, -, he | he⟩
  · exact (T.subtree {a, b}).edgeSet_subset he
  · exact (T.subtree {c, d}).edgeSet_subset he

/-- The finite set of edges `ℒ(Q) ⊆ E(T)` associated with a quartet `Q`. -/
noncomputable def quartetEdgeFinset (T : BinaryPhyloTree X) (Q : Set X) : Finset (Sym2 T.V) :=
  (T.finite_edgeSet.subset (T.quartetEdges_subset_edgeSet Q)).toFinset

/-- Membership in `T.quartetEdgeFinset Q` is membership in `T.quartetEdges Q`. -/
@[simp]
theorem mem_quartetEdgeFinset_iff (T : BinaryPhyloTree X) (Q : Set X) {e : Sym2 T.V} :
    e ∈ T.quartetEdgeFinset Q ↔ e ∈ T.quartetEdges Q :=
  Set.Finite.mem_toFinset _

/-- `T.quartetEdgeFinset Q` is a subset of `T.edges`. -/
theorem quartetEdgeFinset_subset_edges (T : BinaryPhyloTree X) (Q : Set X) :
    T.quartetEdgeFinset Q ⊆ T.edges := by
  intro e he
  rw [mem_edges_iff]
  exact T.quartetEdges_subset_edgeSet Q ((T.mem_quartetEdgeFinset_iff Q).mp he)

/-- For two taxa `a, b ∈ X`, `T.pathEdgeSet a b` is the edge set of `T[{a, b}]`. -/
noncomputable def pathEdgeSet (T : BinaryPhyloTree X) (a b : X) : Set (Sym2 T.V) :=
  (T.subtree {a, b}).edgeSet

/-- `T.pathEdgeSet a b` is the edge set of `T.subtree {a, b}`. -/
theorem pathEdgeSet_eq_edgeSet (T : BinaryPhyloTree X) (a b : X) :
    T.pathEdgeSet a b = (T.subtree {a, b}).edgeSet := by
  rfl

/-- The edge set of `T[{a, b}]` coincides with the edge set of the unique path between `T.leaf a`
and `T.leaf b` in `T.graph`. -/
theorem subtree_pair_eq_pathSubgraph (T : BinaryPhyloTree X) (a b : X) :
    T.subtree {a, b} = T.isTree.pathSubgraph (T.leaf a) (T.leaf b) := by
  apply le_antisymm
  · apply subtreeHull_le_of_isSubtree (T.isTree.isSubtree_pathSubgraph (T.leaf a) (T.leaf b))
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxa | hxb
    · rw [hxa]
      exact T.isTree.left_mem_verts_pathSubgraph (T.leaf a) (T.leaf b)
    · rw [hxb]
      exact T.isTree.right_mem_verts_pathSubgraph (T.leaf a) (T.leaf b)
  · exact T.isTree.pathSubgraph_le_of_isSubtree (T.isSubtree_subtree ⟨a, by simp⟩)
      (T.leaf_mem_subtree_verts (by simp)) (T.leaf_mem_subtree_verts (by simp))

/-- `T.pathEdgeSet a b` is symmetric in `a` and `b`. -/
theorem pathEdgeSet_symm (T : BinaryPhyloTree X) (a b : X) :
    T.pathEdgeSet a b = T.pathEdgeSet b a := by
  simp only [pathEdgeSet, subtree_pair_eq_pathSubgraph, T.isTree.pathSubgraph_symm]

/-- `T.pathEdgeSet a a` is empty. -/
theorem pathEdgeSet_self (T : BinaryPhyloTree X) (a : X) :
    T.pathEdgeSet a a = ∅ := by
  rw [pathEdgeSet, subtree_pair_eq_pathSubgraph, T.isTree.pathSubgraph_self]
  simp

/-- Triangle inclusion for path edge sets in a tree:
`E(T[{a, c}]) ⊆ E(T[{a, b}]) ∪ E(T[{b, c}])`. -/
theorem pathEdgeSet_subset_union (T : BinaryPhyloTree X) (a b c : X) :
    T.pathEdgeSet a c ⊆ T.pathEdgeSet a b ∪ T.pathEdgeSet b c := by
  classical
  intro e he
  simp only [pathEdgeSet, subtree_pair_eq_pathSubgraph, IsTree.pathSubgraph_def] at he ⊢
  let w := (T.isTree.uniquePath (T.leaf a) (T.leaf b)).append
    (T.isTree.uniquePath (T.leaf b) (T.leaf c))
  have hw : w.toPath.1 = T.isTree.uniquePath (T.leaf a) (T.leaf c) :=
    T.isTree.uniquePath_eq_of_isPath w.toPath.2
  have hmem : e ∈ (T.isTree.uniquePath (T.leaf a) (T.leaf c)).edges := by
    rwa [Walk.edgeSet_toSubgraph] at he
  rw [← hw] at hmem
  have hsub := Walk.edges_toPath_subset_edges w hmem
  rw [Walk.edges_append, List.mem_append] at hsub
  simpa only [Set.mem_union, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] using hsub

/-! ### 4. Edge-Cut Partitions `ℱ_E` -/

/-- Two taxa `a, b` are in the same edge-cut component of `T` for `E` when
`E(T[{a, b}]) ∩ E = ∅`. -/
def SameEdgeComp (T : BinaryPhyloTree X) (E : Finset (Sym2 T.V)) (a b : X) : Prop :=
  Disjoint (T.pathEdgeSet a b) (E : Set (Sym2 T.V))

/-- `SameEdgeComp` is reflexive. -/
theorem SameEdgeComp.refl (T : BinaryPhyloTree X) (E : Finset (Sym2 T.V)) (a : X) :
    T.SameEdgeComp E a a := by
  rw [SameEdgeComp, T.pathEdgeSet_self]
  exact disjoint_bot_left

/-- `SameEdgeComp` is symmetric. -/
theorem SameEdgeComp.symm {T : BinaryPhyloTree X} {E : Finset (Sym2 T.V)} {a b : X}
    (h : T.SameEdgeComp E a b) : T.SameEdgeComp E b a := by
  rwa [SameEdgeComp, T.pathEdgeSet_symm]

/-- `SameEdgeComp` is transitive. -/
theorem SameEdgeComp.trans {T : BinaryPhyloTree X} {E : Finset (Sym2 T.V)} {a b c : X}
    (hab : T.SameEdgeComp E a b) (hbc : T.SameEdgeComp E b c) : T.SameEdgeComp E a c :=
  (hab.union_left hbc).mono_left (T.pathEdgeSet_subset_union a b c)

/-- The partition `ℱ_E` of `X` defined by an edge subset `E`: two leaves `a, b ∈ X` belong to the
same component of `ℱ_E` iff `T[{a, b}] ∩ E = ∅`. -/
noncomputable def partitionOfEdges (T : BinaryPhyloTree X) (E : Finset (Sym2 T.V)) :
    Finpartition (Set.univ : Set X) := by
  have := T.finite_X
  let hfin : (Set.range (fun x : X ↦ {y : X | T.SameEdgeComp E x y})).Finite :=
    Set.finite_range _
  refine
    { parts := hfin.toFinset
      supIndep := ?_
      sup_parts := ?_
      bot_notMem := ?_ }
  · intro t ht A hA hAt
    rw [Set.disjoint_left]
    intro x hxA hxsup
    obtain ⟨a, ha⟩ := hfin.mem_toFinset.mp hA
    dsimp only at ha
    subst ha
    have hmem : ∃ B ∈ t, x ∈ B := by
      have hsup : t.sup id = ⋃₀ (t : Set (Set X)) := Finset.sup_id_set_eq_sUnion t
      rw [hsup, Set.mem_sUnion] at hxsup
      simpa only [Finset.mem_coe] using hxsup
    obtain ⟨B, hBt, hxB⟩ := hmem
    obtain ⟨b, hb⟩ := hfin.mem_toFinset.mp (ht hBt)
    dsimp only at hb
    subst hb
    have hxa : T.SameEdgeComp E a x := hxA
    have hxb : T.SameEdgeComp E b x := hxB
    have heq : {y : X | T.SameEdgeComp E a y} = {y : X | T.SameEdgeComp E b y} := by
      ext y
      exact ⟨fun hy ↦ hxb.trans (hxa.symm.trans hy),
        fun hy ↦ hxa.trans (hxb.symm.trans hy)⟩
    exact hAt (heq ▸ hBt)
  · apply le_antisymm (Set.subset_univ _)
    intro x _
    have hmem : {y : X | T.SameEdgeComp E x y} ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨x, rfl⟩
    exact (Finset.le_sup (f := id) hmem) (SameEdgeComp.refl T E x)
  · intro hbot
    obtain ⟨a, ha⟩ := hfin.mem_toFinset.mp hbot
    dsimp only at ha
    have hmem : a ∈ ({y : X | T.SameEdgeComp E a y} : Set X) := SameEdgeComp.refl T E a
    rw [ha] at hmem
    exact hmem

/-- A subset `Y ⊆ X` is a part of `T.partitionOfEdges E` iff it is the equivalence class of some
taxon `x : X` under `T[{x, y}] ∩ E = ∅`. -/
theorem mem_partitionOfEdges_parts_iff (T : BinaryPhyloTree X) (E : Finset (Sym2 T.V))
    {Y : Set X} :
    Y ∈ (T.partitionOfEdges E).parts ↔
      ∃ x : X, Y = {y : X | Disjoint (T.pathEdgeSet x y) (E : Set (Sym2 T.V))} := by
  simp only [partitionOfEdges, SameEdgeComp, Set.Finite.mem_toFinset, Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- Two taxa `a, b ∈ X` lie in the same component of `T.partitionOfEdges E` iff
`T[{a, b}] ∩ E = ∅`. -/
theorem same_part_partitionOfEdges_iff (T : BinaryPhyloTree X) (E : Finset (Sym2 T.V))
    (a b : X) :
    (∃ Y ∈ (T.partitionOfEdges E).parts, a ∈ Y ∧ b ∈ Y) ↔
      Disjoint (T.pathEdgeSet a b) (E : Set (Sym2 T.V)) := by
  constructor
  · rintro ⟨Y, hY, ha, hb⟩
    obtain ⟨x, rfl⟩ := (T.mem_partitionOfEdges_parts_iff E).mp hY
    exact SameEdgeComp.trans (SameEdgeComp.symm ha) hb
  · intro hab
    refine ⟨{y : X | Disjoint (T.pathEdgeSet a y) (E : Set (Sym2 T.V))}, ?_, ?_, ?_⟩
    · exact (T.mem_partitionOfEdges_parts_iff E).mpr ⟨a, rfl⟩
    · exact SameEdgeComp.refl T E a
    · exact hab

end BinaryPhyloTree

/-! ### 5. Agreement Forests, MAFs, ILP Formulation, and LP Relaxation -/

section TreeFamily

variable {X : Type u} {ι : Type*}

/-- A partition `F` of `X` is an *agreement forest* (AF) of a family of binary phylogenetic trees
`T : ι → BinaryPhyloTree X` if:
1. For all `i, j` and every component `Y ∈ F.parts`, `T i|_Y ≅ T j|_Y`;
2. For all `i` and distinct components `Y₁, Y₂ ∈ F.parts`, the subtrees `(T i)[Y₁]` and
   `(T i)[Y₂]` are vertex-disjoint. -/
def IsAgreementForest (T : ι → BinaryPhyloTree X) (F : Finpartition (Set.univ : Set X)) : Prop :=
  (∀ i j : ι, ∀ Y ∈ F.parts, (T i).RestrictIso (T j) Y) ∧
  (∀ i : ι, ∀ Y₁ ∈ F.parts, ∀ Y₂ ∈ F.parts, Y₁ ≠ Y₂ →
    Disjoint ((T i).subtree Y₁).verts ((T i).subtree Y₂).verts)

/-- Characterization of `IsAgreementForest T F`. -/
theorem isAgreementForest_iff {T : ι → BinaryPhyloTree X} {F : Finpartition (Set.univ : Set X)} :
    IsAgreementForest T F ↔
      (∀ i j : ι, ∀ Y ∈ F.parts, (T i).RestrictIso (T j) Y) ∧
      (∀ i : ι, ∀ Y₁ ∈ F.parts, ∀ Y₂ ∈ F.parts, Y₁ ≠ Y₂ →
        Disjoint ((T i).subtree Y₁).verts ((T i).subtree Y₂).verts) :=
  Iff.rfl

/-- An agreement forest `F` of `T` is a *maximum agreement forest* (MAF) if no agreement forest
of `T` has strictly fewer components. -/
def IsMaxAgreementForest (T : ι → BinaryPhyloTree X) (F : Finpartition (Set.univ : Set X)) : Prop :=
  IsAgreementForest T F ∧
  ∀ F' : Finpartition (Set.univ : Set X), IsAgreementForest T F' → F.parts.card ≤ F'.parts.card

/-- Characterization of `IsMaxAgreementForest T F`. -/
theorem isMaxAgreementForest_iff {T : ι → BinaryPhyloTree X}
    {F : Finpartition (Set.univ : Set X)} :
    IsMaxAgreementForest T F ↔
      IsAgreementForest T F ∧
      ∀ F' : Finpartition (Set.univ : Set X), IsAgreementForest T F' →
        F.parts.card ≤ F'.parts.card :=
  Iff.rfl

/-- A quartet `Q ⊆ X` is an incompatible quartet of two binary phylogenetic trees `T₁, T₂` if
`Q.ncard = 4` and `T₁|_Q ≇ T₂|_Q`. -/
def IsIncompatibleQuartet (T₁ T₂ : BinaryPhyloTree X) (Q : Set X) : Prop :=
  Q.ncard = 4 ∧ ¬ T₁.RestrictIso T₂ Q

/-- Characterization of `IsIncompatibleQuartet T₁ T₂ Q`. -/
theorem isIncompatibleQuartet_iff {T₁ T₂ : BinaryPhyloTree X} {Q : Set X} :
    IsIncompatibleQuartet T₁ T₂ Q ↔ Q.ncard = 4 ∧ ¬ T₁.RestrictIso T₂ Q :=
  Iff.rfl

/-- The set `𝒬` of all quartets `Q ⊆ X` that are incompatible between the reference tree `T i₀`
and at least one tree `T i` in the family `T`. -/
def incompatibleQuartets (T : ι → BinaryPhyloTree X) (i₀ : ι) : Set (Set X) :=
  {Q : Set X | ∃ i : ι, IsIncompatibleQuartet (T i₀) (T i) Q}

/-- Membership characterization for `incompatibleQuartets T i₀`. -/
theorem mem_incompatibleQuartets_iff {T : ι → BinaryPhyloTree X} {i₀ : ι} {Q : Set X} :
    Q ∈ incompatibleQuartets T i₀ ↔ ∃ i : ι, IsIncompatibleQuartet (T i₀) (T i) Q :=
  Iff.rfl

/-- An edge subset `E ⊆ E(T i₀)` is a *feasible solution* of the Van Wersch et al. ILP (1) if
`E` intersects `ℒ(Q)` for every incompatible quartet `Q ∈ 𝒬`. -/
def IsILPFeasible (T : ι → BinaryPhyloTree X) (i₀ : ι) (E : Finset (Sym2 (T i₀).V)) : Prop :=
  E ⊆ (T i₀).edges ∧ ∀ Q ∈ incompatibleQuartets T i₀, ∃ e ∈ E, e ∈ (T i₀).quartetEdges Q

/-- Characterization of `IsILPFeasible T i₀ E`. -/
theorem isILPFeasible_iff {T : ι → BinaryPhyloTree X} {i₀ : ι} {E : Finset (Sym2 (T i₀).V)} :
    IsILPFeasible T i₀ E ↔
      E ⊆ (T i₀).edges ∧ ∀ Q ∈ incompatibleQuartets T i₀, ∃ e ∈ E, e ∈ (T i₀).quartetEdges Q :=
  Iff.rfl

/-- An edge subset `E ⊆ E(T i₀)` is an *optimal solution* of ILP (1) if it is feasible and has
minimum cardinality among all feasible edge subsets. -/
def IsILPOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι) (E : Finset (Sym2 (T i₀).V)) : Prop :=
  IsILPFeasible T i₀ E ∧
  ∀ E' : Finset (Sym2 (T i₀).V), IsILPFeasible T i₀ E' → E.card ≤ E'.card

/-- Characterization of `IsILPOptimal T i₀ E`. -/
theorem isILPOptimal_iff {T : ι → BinaryPhyloTree X} {i₀ : ι} {E : Finset (Sym2 (T i₀).V)} :
    IsILPOptimal T i₀ E ↔
      IsILPFeasible T i₀ E ∧
      ∀ E' : Finset (Sym2 (T i₀).V), IsILPFeasible T i₀ E' → E.card ≤ E'.card :=
  Iff.rfl

/-- The objective value `∑ e ∈ E(T₁), x e` of a fractional assignment `x` on the edges of `T₁`. -/
noncomputable def lpObj (T₁ : BinaryPhyloTree X) (x : Sym2 T₁.V → ℝ) : ℝ :=
  ∑ e ∈ T₁.edges, x e

/-- Formula for `lpObj T₁ x`. -/
theorem lpObj_eq_sum (T₁ : BinaryPhyloTree X) (x : Sym2 T₁.V → ℝ) :
    lpObj T₁ x = ∑ e ∈ T₁.edges, x e := by
  rfl

/-- A real edge weight function `x : Sym2 (T i₀).V → ℝ` is a *feasible fractional solution* of the
LP relaxation of (1) if `x e ≥ 0` for all `e ∈ E(T i₀)` and `∑ e ∈ ℒ(Q), x e ≥ 1` for every
incompatible quartet `Q ∈ 𝒬`. -/
def IsLPFeasible (T : ι → BinaryPhyloTree X) (i₀ : ι) (x : Sym2 (T i₀).V → ℝ) : Prop :=
  (∀ e ∈ (T i₀).edges, 0 ≤ x e) ∧
  ∀ Q ∈ incompatibleQuartets T i₀, 1 ≤ ∑ e ∈ (T i₀).quartetEdgeFinset Q, x e

/-- Characterization of `IsLPFeasible T i₀ x`. -/
theorem isLPFeasible_iff {T : ι → BinaryPhyloTree X} {i₀ : ι} {x : Sym2 (T i₀).V → ℝ} :
    IsLPFeasible T i₀ x ↔
      (∀ e ∈ (T i₀).edges, 0 ≤ x e) ∧
      ∀ Q ∈ incompatibleQuartets T i₀, 1 ≤ ∑ e ∈ (T i₀).quartetEdgeFinset Q, x e :=
  Iff.rfl

/-- A feasible fractional solution `x` is *optimal* for the LP relaxation of (1) if it minimizes
`lpObj (T i₀) x` over all feasible fractional solutions. -/
def IsLPOptimal (T : ι → BinaryPhyloTree X) (i₀ : ι) (x : Sym2 (T i₀).V → ℝ) : Prop :=
  IsLPFeasible T i₀ x ∧
  ∀ x' : Sym2 (T i₀).V → ℝ, IsLPFeasible T i₀ x' → lpObj (T i₀) x ≤ lpObj (T i₀) x'

/-- Characterization of `IsLPOptimal T i₀ x`. -/
theorem isLPOptimal_iff {T : ι → BinaryPhyloTree X} {i₀ : ι} {x : Sym2 (T i₀).V → ℝ} :
    IsLPOptimal T i₀ x ↔
      IsLPFeasible T i₀ x ∧
      ∀ x' : Sym2 (T i₀).V → ℝ, IsLPFeasible T i₀ x' → lpObj (T i₀) x ≤ lpObj (T i₀) x' :=
  Iff.rfl

/-- The `{0, 1}`-indicator vector associated with a subset `E` of edges of `T₁`. -/
noncomputable def edgeIndicator {T₁ : BinaryPhyloTree X} (E : Finset (Sym2 T₁.V)) :
    Sym2 T₁.V → ℝ :=
  fun e ↦ by classical exact if e ∈ E then 1 else 0

/-- For `E ⊆ E(T₁)`, the LP objective value of `edgeIndicator E` is `E.card`. -/
theorem lpObj_edgeIndicator {T₁ : BinaryPhyloTree X} {E : Finset (Sym2 T₁.V)}
    (hE : E ⊆ T₁.edges) :
    lpObj T₁ (edgeIndicator E) = (E.card : ℝ) := by
  classical
  simp only [lpObj, edgeIndicator, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hE]

/-- Equivalence between set-based ILP feasibility `IsILPFeasible` and `{0, 1}`-indicator
LP feasibility `IsLPFeasible` (equation (1) of `arXiv:2409.08440`). -/
theorem isILPFeasible_iff_lpFeasible_indicator (T : ι → BinaryPhyloTree X) (i₀ : ι)
    {E : Finset (Sym2 (T i₀).V)} (hE : E ⊆ (T i₀).edges) :
    IsILPFeasible T i₀ E ↔ IsLPFeasible T i₀ (edgeIndicator E) := by
  classical
  constructor
  · rintro ⟨-, hQ⟩
    refine ⟨fun e _ ↦ by dsimp only [edgeIndicator]; split_ifs <;> norm_num, fun Q hQmem ↦ ?_⟩
    obtain ⟨e, heE, heQ⟩ := hQ Q hQmem
    have hmem : e ∈ (T i₀).quartetEdgeFinset Q := ((T i₀).mem_quartetEdgeFinset_iff Q).mpr heQ
    have h1 : (1 : ℝ) ≤ edgeIndicator E e := by simp [edgeIndicator, heE]
    refine h1.trans (Finset.single_le_sum (f := edgeIndicator E) ?_ hmem)
    intro f _
    dsimp only [edgeIndicator]
    split_ifs <;> norm_num
  · rintro ⟨-, hQ⟩
    refine ⟨hE, fun Q hQmem ↦ ?_⟩
    have hsum := hQ Q hQmem
    by_contra hnone
    push Not at hnone
    have hzero : ∑ e ∈ (T i₀).quartetEdgeFinset Q, edgeIndicator E e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heQ : e ∈ (T i₀).quartetEdges Q := ((T i₀).mem_quartetEdgeFinset_iff Q).mp he
      have henot : e ∉ E := fun hmem ↦ hnone e hmem heQ
      simp [edgeIndicator, henot]
    linarith

/-- The optimal integral objective value of ILP (1). -/
noncomputable def ilpOptVal (T : ι → BinaryPhyloTree X) (i₀ : ι) : ℝ :=
  sInf ((fun E : Finset (Sym2 (T i₀).V) ↦ (E.card : ℝ)) '' {E | IsILPFeasible T i₀ E})

/-- Formula for `ilpOptVal T i₀`. -/
theorem ilpOptVal_eq_sInf (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    ilpOptVal T i₀ =
      sInf ((fun E : Finset (Sym2 (T i₀).V) ↦ (E.card : ℝ)) '' {E | IsILPFeasible T i₀ E}) := by
  rfl

/-- The optimal fractional objective value of the LP relaxation of (1). -/
noncomputable def lpOptVal (T : ι → BinaryPhyloTree X) (i₀ : ι) : ℝ :=
  sInf (lpObj (T i₀) '' {x | IsLPFeasible T i₀ x})

/-- Formula for `lpOptVal T i₀`. -/
theorem lpOptVal_eq_sInf (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    lpOptVal T i₀ = sInf (lpObj (T i₀) '' {x | IsLPFeasible T i₀ x}) := by
  rfl

/-- The integrality gap of ILP (1) for the tree family `T` with reference tree `T i₀`:
the ratio `ilpOptVal T i₀ / lpOptVal T i₀`. -/
noncomputable def integralityGap (T : ι → BinaryPhyloTree X) (i₀ : ι) : ℝ :=
  ilpOptVal T i₀ / lpOptVal T i₀

/-- Formula for `integralityGap T i₀`. -/
theorem integralityGap_eq_div (T : ι → BinaryPhyloTree X) (i₀ : ι) :
    integralityGap T i₀ = ilpOptVal T i₀ / lpOptVal T i₀ := by
  rfl

end TreeFamily

end Papers.arxiv_2409_08440
