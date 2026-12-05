module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.TriangleDiagrams

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Super-Triangle Trees, Dual Cluster Graphs, and `(E, V)` Plane Bounds

This module formalizes co-triangle clusters (`TriDiagram.Cluster`), the cluster dual graph
(`TriDiagram.dualGraph`) and bipartite cluster-edge incidence graph
(`TriDiagram.clusterEdgeGraph`), the fundamental `(E, V)` upper-border inequality
`2 * D.V ≤ D.graph.edgeFinset.card + 3` and its equality characterization
(`TriDiagram.IsSuperTriangleTree`, `TriDiagram.IsMaxTriTree`, `TriDiagram.IsMinTriTree`), and the
`k = 4` dual-tree separation witness under standard Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».TriDiagram.Cluster`,
  `Papers.«arxiv-2407.11667».TriDiagram.dualGraph`,
  `Papers.«arxiv-2407.11667».TriDiagram.clusterEdgeGraph`,
  `Papers.«arxiv-2407.11667».TriDiagram.two_mul_V_le_edgeCard_add_three`,
  `Papers.«arxiv-2407.11667».TriDiagram.V_le_card_cluster_add_two`.
- `Papers.«arxiv-2407.11667».TriDiagram.IsSuperTriangleTree`,
  `Papers.«arxiv-2407.11667».TriDiagram.IsMaxTriTree`,
  `Papers.«arxiv-2407.11667».TriDiagram.IsMinTriTree`,
  `Papers.«arxiv-2407.11667».TriDiagram.isSuperTriangleTree_iff`,
  `Papers.«arxiv-2407.11667».TriDiagram.IsSuperTriangleTree.clusterEdgeGraph_isTree`,
  `Papers.«arxiv-2407.11667».exists_triDiagram_four_dualTree_not_superTriangleTree`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 5.2, `(5.3)–(5.10)` and Figure 5: co-triangle clusters, dual graph, `(E, V)` plane
  upper-border classification.

## Formalization notes

- For `k = 4`, requiring only `D.dualGraph.IsTree` allows a 4-triangle diagram on `5` vertices and
  `9` edges (`2 * V = 10 < 12 = E + 3`) when the fourth triangle shares one edge with the third and
  one isolated vertex with the first (`exists_triDiagram_four_dualTree_not_superTriangleTree`);
  `TriDiagram.IsSuperTriangleTree` (`2 * D.V = E + 3`, equivalently `D.V = |Cluster| + 2` and
  `E = 2 * |Cluster| + 1`) characterizes the exact main diagonal of Figure 5.
-/

public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Filter Topology Set Function
open scoped BigOperators

/-! ### 1. Co-Triangle Clusters, `dualGraph`, `clusterEdgeGraph`, and `(E, V)` Plane Bounds -/

/-- A vertex belongs to `D.triVerts j` iff it is incident to some edge in `D.triEdges j`. -/
theorem TriDiagram.mem_triVerts_iff_exists_mem_triEdges {k : ℕ} (D : TriDiagram k) (j : Fin k)
    (v : Fin D.V) : v ∈ D.triVerts j ↔ ∃ e ∈ D.triEdges j, v ∈ e := by
  refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (D.mem_triVerts j v).mp hv
    exact ⟨s(D.vmap j a, D.vmap j (a + 1)), (D.mem_triEdges j _).mpr ⟨a, rfl⟩,
      Sym2.mem_mk_left _ _⟩
  · obtain ⟨a, rfl⟩ := (D.mem_triEdges j e).mp he
    exact (Sym2.mem_iff.mp hve).elim (fun h ↦ (D.mem_triVerts j _).mpr ⟨a, h.symm⟩)
      (fun h ↦ (D.mem_triVerts j _).mpr ⟨a + 1, h.symm⟩)

/-- Two triangles in `D` have the same vertex set iff they have the same edge set. -/
theorem TriDiagram.triVerts_eq_iff_triEdges_eq {k : ℕ} (D : TriDiagram k) (j₁ j₂ : Fin k) :
    D.triVerts j₁ = D.triVerts j₂ ↔ D.triEdges j₁ = D.triEdges j₂ :=
  ⟨fun hv ↦ Finset.ext fun _ ↦ by
      rw [D.mem_triEdges_iff_mem_triVerts, D.mem_triEdges_iff_mem_triVerts, hv],
   fun he ↦ Finset.ext fun _ ↦ by
      rw [D.mem_triVerts_iff_exists_mem_triEdges, D.mem_triVerts_iff_exists_mem_triEdges, he]⟩

/-- Two triangles in `D` share at least `2` edges iff they have the same `3`-vertex set. -/
theorem TriDiagram.two_le_card_inter_triEdges_iff {k : ℕ} (D : TriDiagram k) (j₁ j₂ : Fin k) :
    2 ≤ (D.triEdges j₁ ∩ D.triEdges j₂).card ↔ D.triVerts j₁ = D.triVerts j₂ := by
  refine ⟨fun h2 ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (D.triEdges j₁ ∩ D.triEdges j₂).card)
    obtain ⟨he₁_1, he₁_2⟩ := Finset.mem_inter.mp he₁
    obtain ⟨he₂_1, he₂_2⟩ := Finset.mem_inter.mp he₂
    obtain ⟨u₁, hu₁_1, v₁, hv₁_1, huv₁, rfl⟩ := (D.mem_triEdges_iff_mem_triVerts j₁ e₁).mp he₁_1
    obtain ⟨u₂, hu₂_1, v₂, hv₂_1, huv₂, rfl⟩ := (D.mem_triEdges_iff_mem_triVerts j₁ e₂).mp he₂_1
    have hex : ∃ w, (w = u₂ ∨ w = v₂) ∧ w ≠ u₁ ∧ w ≠ v₁ := by
      by_contra hno; push Not at hno
      have hu₂ : u₂ = u₁ ∨ u₂ = v₁ := or_iff_not_imp_left.mpr (hno u₂ (Or.inl rfl))
      have hv₂ : v₂ = u₁ ∨ v₂ = v₁ := or_iff_not_imp_left.mpr (hno v₂ (Or.inr rfl))
      rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
      · exact huv₂ rfl
      · exact hne rfl
      · exact hne Sym2.eq_swap
      · exact huv₂ rfl
    obtain ⟨w, hw_or, hwu₁, hwv₁⟩ := hex
    have hend : ∀ {j a b}, s(a, b) ∈ D.triEdges j → a ∈ D.triVerts j ∧ b ∈ D.triVerts j :=
      fun {j a b} he ↦ ⟨(D.mem_triVerts_iff_exists_mem_triEdges j a).mpr ⟨_, he, by simp⟩,
        (D.mem_triVerts_iff_exists_mem_triEdges j b).mpr ⟨_, he, by simp⟩⟩
    obtain ⟨hu₁_2, hv₁_2⟩ := hend he₁_2
    obtain ⟨hu₂_2, hv₂_2⟩ := hend he₂_2
    have hw_1 : w ∈ D.triVerts j₁ := hw_or.elim (· ▸ hu₂_1) (· ▸ hv₂_1)
    have hw_2 : w ∈ D.triVerts j₂ := hw_or.elim (· ▸ hu₂_2) (· ▸ hv₂_2)
    have hScard : ({w, u₁, v₁} : Finset (Fin D.V)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hwu₁, hwv₁]), Finset.card_pair huv₁]
    have heq : ∀ j, w ∈ D.triVerts j → u₁ ∈ D.triVerts j → v₁ ∈ D.triVerts j →
        ({w, u₁, v₁} : Finset (Fin D.V)) = D.triVerts j := fun j h1 h2 h3 ↦
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                       rcases hx with rfl | rfl | rfl <;> assumption)
        (by rw [D.card_triVerts j, hScard])
    exact (heq j₁ hw_1 hu₁_1 hv₁_1).symm.trans (heq j₂ hw_2 hu₁_2 hv₁_2)
  · rw [(D.triVerts_eq_iff_triEdges_eq j₁ j₂).mp hv, Finset.inter_self, D.card_triEdges]; omega

/-- Two triangles in `D` share at least `2` edges iff they have the same `3`-edge set. -/
theorem TriDiagram.two_le_card_inter_triEdges_iff_triEdges_eq {k : ℕ} (D : TriDiagram k)
    (j₁ j₂ : Fin k) :
    2 ≤ (D.triEdges j₁ ∩ D.triEdges j₂).card ↔ D.triEdges j₁ = D.triEdges j₂ :=
  (D.two_le_card_inter_triEdges_iff j₁ j₂).trans (D.triVerts_eq_iff_triEdges_eq j₁ j₂)

/-- Co-triangle clusters of `D : TriDiagram k`: `3`-vertex subsets realized by `D.triVerts`. -/
abbrev TriDiagram.Cluster {k : ℕ} (D : TriDiagram k) : Type :=
  {S : Finset (Fin D.V) // ∃ j : Fin k, D.triVerts j = S}

/-- Finite type instance on `D.Cluster`. -/
instance instFintypeTriDiagramCluster {k : ℕ} (D : TriDiagram k) : Fintype D.Cluster :=
  Fintype.subtype (Finset.univ.image D.triVerts) (by simp)

/-- Underlying `3`-vertex set of a cluster `C : D.Cluster`. -/
def TriDiagram.clusterVerts {k : ℕ} (D : TriDiagram k) (C : D.Cluster) : Finset (Fin D.V) := C.1

/-- Definitional unfolding of `TriDiagram.clusterVerts`. -/
theorem TriDiagram.clusterVerts_def {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    D.clusterVerts C = C.1 := by unfold TriDiagram.clusterVerts; rfl

/-- Injectivity of `D.clusterVerts`. -/
theorem TriDiagram.clusterVerts_injective {k : ℕ} (D : TriDiagram k) :
    Function.Injective D.clusterVerts := fun _ _ h ↦ Subtype.ext (by
  rwa [← D.clusterVerts_def, ← D.clusterVerts_def])

/-- The co-triangle cluster containing triangle `j : Fin k`. -/
def TriDiagram.clusterOf {k : ℕ} (D : TriDiagram k) (j : Fin k) : D.Cluster :=
  ⟨D.triVerts j, j, rfl⟩

/-- Definitional unfolding of `TriDiagram.clusterOf`. -/
theorem TriDiagram.clusterOf_def {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.clusterOf j = ⟨D.triVerts j, j, rfl⟩ := by unfold TriDiagram.clusterOf; rfl

/-- `D.clusterVerts (D.clusterOf j)` is `D.triVerts j`. -/
@[simp, grind =]
theorem TriDiagram.clusterVerts_clusterOf {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.clusterVerts (D.clusterOf j) = D.triVerts j := by
  rw [clusterVerts_def, clusterOf_def]

/-- Equality of `D.clusterOf` values characterizes co-triangle equivalence. -/
@[simp, grind =]
theorem TriDiagram.clusterOf_eq_iff {k : ℕ} (D : TriDiagram k) (j₁ j₂ : Fin k) :
    D.clusterOf j₁ = D.clusterOf j₂ ↔ D.triVerts j₁ = D.triVerts j₂ := by
  rw [clusterOf_def, clusterOf_def, Subtype.ext_iff]

/-- Surjectivity of `D.clusterOf : Fin k → D.Cluster`. -/
theorem TriDiagram.clusterOf_surjective {k : ℕ} (D : TriDiagram k) :
    Function.Surjective D.clusterOf :=
  fun ⟨_, j, hj⟩ ↦ ⟨j, by rw [clusterOf_def]; exact Subtype.ext hj⟩

/-- `D` has at most `k` co-triangle clusters. -/
theorem TriDiagram.card_cluster_le {k : ℕ} (D : TriDiagram k) : Fintype.card D.Cluster ≤ k := by
  simpa using Fintype.card_le_of_surjective D.clusterOf D.clusterOf_surjective

/-- Every cluster has `3` vertices. -/
theorem TriDiagram.card_clusterVerts {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    (D.clusterVerts C).card = 3 := by
  obtain ⟨j, rfl⟩ := D.clusterOf_surjective C; simp [D.card_triVerts]

/-- The `3`-element edge set of a co-triangle cluster `C : D.Cluster`. -/
def TriDiagram.clusterEdges {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    Finset (Sym2 (Fin D.V)) :=
  (D.clusterVerts C).sym2.filter (fun e ↦ ¬ e.IsDiag)

/-- Definitional unfolding of `TriDiagram.clusterEdges`. -/
theorem TriDiagram.clusterEdges_def {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    D.clusterEdges C = (D.clusterVerts C).sym2.filter (fun e ↦ ¬ e.IsDiag) := by
  unfold TriDiagram.clusterEdges; rfl

/-- Membership characterization for `D.clusterEdges C`. -/
theorem TriDiagram.mem_clusterEdges_iff {k : ℕ} (D : TriDiagram k) (C : D.Cluster)
    (e : Sym2 (Fin D.V)) :
    e ∈ D.clusterEdges C ↔
      ∃ u ∈ D.clusterVerts C, ∃ v ∈ D.clusterVerts C, u ≠ v ∧ e = s(u, v) := by
  rw [clusterEdges_def, Finset.mem_filter, Finset.mem_sym2_iff]
  rcases e with ⟨u, v⟩; simp only [Sym2.mk_isDiag_iff]
  refine ⟨fun ⟨hmem, hne⟩ ↦ ⟨u, hmem u (by simp), v, hmem v (by simp), hne, rfl⟩, ?_⟩
  rintro ⟨u', hu', v', hv', hne', heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hu') (· ▸ hv'), hne'⟩
  · exact ⟨fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hv') (· ▸ hu'), hne'.symm⟩

/-- `D.clusterEdges (D.clusterOf j)` equals `D.triEdges j`. -/
@[simp, grind =]
theorem TriDiagram.clusterEdges_clusterOf {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    D.clusterEdges (D.clusterOf j) = D.triEdges j := by
  ext e; rw [D.mem_clusterEdges_iff, D.clusterVerts_clusterOf, D.mem_triEdges_iff_mem_triVerts]

/-- Every cluster has `3` edges. -/
theorem TriDiagram.card_clusterEdges {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    (D.clusterEdges C).card = 3 := by
  obtain ⟨j, rfl⟩ := D.clusterOf_surjective C; simp [D.card_triEdges]

/-- All edges of any cluster belong to `D.graph.edgeFinset`. -/
theorem TriDiagram.clusterEdges_subset_edgeFinset {k : ℕ} (D : TriDiagram k) (C : D.Cluster) :
    D.clusterEdges C ⊆ D.graph.edgeFinset := by
  obtain ⟨j, rfl⟩ := D.clusterOf_surjective C
  rw [D.clusterEdges_clusterOf]; exact D.triEdges_subset_edgeFinset j

/-- Two clusters have the same edge set iff they are equal. -/
theorem TriDiagram.clusterEdges_eq_iff {k : ℕ} (D : TriDiagram k) (C₁ C₂ : D.Cluster) :
    D.clusterEdges C₁ = D.clusterEdges C₂ ↔ C₁ = C₂ := by
  obtain ⟨j₁, rfl⟩ := D.clusterOf_surjective C₁
  obtain ⟨j₂, rfl⟩ := D.clusterOf_surjective C₂
  simp [triVerts_eq_iff_triEdges_eq]

/-- Two clusters share `≥ 2` edges iff they are equal. -/
theorem TriDiagram.two_le_card_inter_clusterEdges_iff {k : ℕ} (D : TriDiagram k)
    (C₁ C₂ : D.Cluster) :
    2 ≤ (D.clusterEdges C₁ ∩ D.clusterEdges C₂).card ↔ C₁ = C₂ := by
  obtain ⟨j₁, rfl⟩ := D.clusterOf_surjective C₁
  obtain ⟨j₂, rfl⟩ := D.clusterOf_surjective C₂
  simp [two_le_card_inter_triEdges_iff]

/-- The dual graph `𝒢(D)` on co-triangle clusters `D.Cluster`, with edges between distinct clusters
sharing an edge. -/
def TriDiagram.dualGraph {k : ℕ} (D : TriDiagram k) : SimpleGraph D.Cluster where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ¬ Disjoint (D.clusterEdges C₁) (D.clusterEdges C₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `D.dualGraph`. -/
@[simp, grind =]
theorem TriDiagram.dualGraph_adj_iff {k : ℕ} (D : TriDiagram k) (C₁ C₂ : D.Cluster) :
    D.dualGraph.Adj C₁ C₂ ↔ C₁ ≠ C₂ ∧ ¬ Disjoint (D.clusterEdges C₁) (D.clusterEdges C₂) := by
  unfold TriDiagram.dualGraph; rfl

/-- Decidability of adjacency in `D.dualGraph`. -/
instance instDecidableRelTriDiagramDualGraphAdj {k : ℕ} (D : TriDiagram k) :
    DecidableRel D.dualGraph.Adj := fun C₁ C₂ ↦
  decidable_of_iff (C₁ ≠ C₂ ∧ ¬ Disjoint (D.clusterEdges C₁) (D.clusterEdges C₂))
    (D.dualGraph_adj_iff C₁ C₂).symm

/-- `D` is e-connected iff its cluster dual graph `D.dualGraph` is connected. -/
theorem TriDiagram.isEConnected_iff_dualGraph_connected {k : ℕ} (D : TriDiagram k) :
    D.IsEConnected ↔ D.dualGraph.Connected := by
  rw [D.isEConnected_def]
  refine ⟨fun hconn ↦ ?_, fun hconn ↦ ?_⟩
  · obtain ⟨j₀⟩ := hconn.nonempty
    refine { preconnected := fun C₁ C₂ ↦ ?_, nonempty := ⟨D.clusterOf j₀⟩ }
    obtain ⟨j₁, rfl⟩ := D.clusterOf_surjective C₁
    obtain ⟨j₂, rfl⟩ := D.clusterOf_surjective C₂
    have hwalk : ∀ {a b : Fin k}, D.stepGraph.Walk a b →
        D.dualGraph.Reachable (D.clusterOf a) (D.clusterOf b) := by
      intro a b wk; induction wk with
      | nil => exact .rfl
      | @cons a m _ hadj _ ih =>
        by_cases heq : D.clusterOf a = D.clusterOf m
        · exact heq ▸ ih
        · exact (SimpleGraph.Adj.reachable ((D.dualGraph_adj_iff _ _).mpr
            ⟨heq, by simpa using ((D.stepGraph_adj_iff a m).mp hadj).2⟩)).trans ih
    obtain ⟨w⟩ := hconn.preconnected j₁ j₂; exact hwalk w
  · obtain ⟨C₀⟩ := hconn.nonempty
    obtain ⟨j₀, _⟩ := D.clusterOf_surjective C₀
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨j₀⟩ }
    have hsame : ∀ {a b : Fin k}, D.clusterOf a = D.clusterOf b → D.stepGraph.Reachable a b := by
      intro a b hab
      rcases eq_or_ne a b with rfl | hne
      · exact .rfl
      · have heqE : D.triEdges a = D.triEdges b :=
          (D.triVerts_eq_iff_triEdges_eq a b).mp ((D.clusterOf_eq_iff a b).mp hab)
        refine SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff a b).mpr ⟨hne, ?_⟩)
        rw [heqE, Finset.disjoint_self_iff_empty]
        exact (Finset.card_pos.mp (by rw [D.card_triEdges b]; decide)).ne_empty
    have hwalk : ∀ {C₁ C₂ : D.Cluster}, D.dualGraph.Walk C₁ C₂ →
        ∀ a b : Fin k, D.clusterOf a = C₁ → D.clusterOf b = C₂ → D.stepGraph.Reachable a b := by
      intro C₁ C₂ wk; induction wk with
      | nil => intro a b ha hb; exact hsame (ha.trans hb.symm)
      | @cons C₁ Cm _ hadj _ ih =>
        intro a b ha hb
        obtain ⟨hne_C, hnd⟩ := (D.dualGraph_adj_iff C₁ Cm).mp hadj
        obtain ⟨m, hm⟩ := D.clusterOf_surjective Cm
        have hne_am : a ≠ m := fun h ↦ hne_C (ha ▸ hm ▸ congrArg D.clusterOf h)
        have hadj_am : D.stepGraph.Adj a m := (D.stepGraph_adj_iff a m).mpr
          ⟨hne_am, by rwa [← D.clusterEdges_clusterOf, ← D.clusterEdges_clusterOf, ha, hm]⟩
        exact hadj_am.reachable.trans (ih m b hm hb)
    obtain ⟨w⟩ := hconn.preconnected (D.clusterOf j₁) (D.clusterOf j₂)
    exact hwalk w j₁ j₂ rfl rfl

/-- Bipartite cluster-edge incidence graph on `D.Cluster ⊕ D.graph.edgeFinset`: cluster `C` is
adjacent to edge `e` iff `e.1 ∈ D.clusterEdges C`. -/
def TriDiagram.clusterEdgeGraph {k : ℕ} (D : TriDiagram k) :
    SimpleGraph (D.Cluster ⊕ D.graph.edgeFinset) where
  Adj x y := match x, y with
    | Sum.inl C, Sum.inr e => e.1 ∈ D.clusterEdges C
    | Sum.inr e, Sum.inl C => e.1 ∈ D.clusterEdges C
    | _, _ => False
  symm := ⟨by rintro (C₁ | e₁) (C₂ | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (C | e) h <;> exact h⟩

/-- Incidence characterization `Sum.inl C ~ Sum.inr e` in `D.clusterEdgeGraph`. -/
@[simp, grind =]
theorem TriDiagram.clusterEdgeGraph_adj_inl_inr {k : ℕ} (D : TriDiagram k)
    (C : D.Cluster) (e : D.graph.edgeFinset) :
    D.clusterEdgeGraph.Adj (Sum.inl C) (Sum.inr e) ↔ e.1 ∈ D.clusterEdges C := by
  unfold TriDiagram.clusterEdgeGraph; rfl

/-- Incidence characterization `Sum.inr e ~ Sum.inl C` in `D.clusterEdgeGraph`. -/
@[simp, grind =]
theorem TriDiagram.clusterEdgeGraph_adj_inr_inl {k : ℕ} (D : TriDiagram k)
    (e : D.graph.edgeFinset) (C : D.Cluster) :
    D.clusterEdgeGraph.Adj (Sum.inr e) (Sum.inl C) ↔ e.1 ∈ D.clusterEdges C := by
  unfold TriDiagram.clusterEdgeGraph; rfl

/-- No two cluster vertices are adjacent in `D.clusterEdgeGraph`. -/
@[simp]
theorem TriDiagram.not_clusterEdgeGraph_adj_inl_inl {k : ℕ} (D : TriDiagram k)
    (C₁ C₂ : D.Cluster) : ¬ D.clusterEdgeGraph.Adj (Sum.inl C₁) (Sum.inl C₂) := by
  unfold TriDiagram.clusterEdgeGraph; exact id

/-- No two edge vertices are adjacent in `D.clusterEdgeGraph`. -/
@[simp]
theorem TriDiagram.not_clusterEdgeGraph_adj_inr_inr {k : ℕ} (D : TriDiagram k)
    (e₁ e₂ : D.graph.edgeFinset) : ¬ D.clusterEdgeGraph.Adj (Sum.inr e₁) (Sum.inr e₂) := by
  unfold TriDiagram.clusterEdgeGraph; exact id

/-- Decidability of adjacency in `D.clusterEdgeGraph`. -/
instance instDecidableRelTriDiagramClusterEdgeGraphAdj {k : ℕ} (D : TriDiagram k) :
    DecidableRel D.clusterEdgeGraph.Adj := fun x y ↦
  match x, y with
  | Sum.inl C, Sum.inr e =>
    decidable_of_iff (e.1 ∈ D.clusterEdges C) (D.clusterEdgeGraph_adj_inl_inr C e).symm
  | Sum.inr e, Sum.inl C =>
    decidable_of_iff (e.1 ∈ D.clusterEdges C) (D.clusterEdgeGraph_adj_inr_inl e C).symm
  | Sum.inl C₁, Sum.inl C₂ => isFalse (D.not_clusterEdgeGraph_adj_inl_inl C₁ C₂)
  | Sum.inr e₁, Sum.inr e₂ => isFalse (D.not_clusterEdgeGraph_adj_inr_inr e₁ e₂)

/-- `D.clusterEdgeGraph` has `3 * Fintype.card D.Cluster` edges. -/
theorem TriDiagram.card_edgeFinset_clusterEdgeGraph {k : ℕ} (D : TriDiagram k) :
    D.clusterEdgeGraph.edgeFinset.card = 3 * Fintype.card D.Cluster := by
  have hbij : D.clusterEdgeGraph.edgeFinset =
      (Finset.univ : Finset D.Cluster).biUnion fun C ↦
        (D.clusterEdges C).attach.image fun e ↦
          (s(Sum.inl C, Sum.inr ⟨e.1, D.clusterEdges_subset_edgeFinset C e.2⟩) :
            Sym2 (D.Cluster ⊕ D.graph.edgeFinset)) := by
    ext x; rcases x with ⟨a, b⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    rcases a with C | e <;> rcases b with C' | e'
    · simp
    · simp only [clusterEdgeGraph_adj_inl_inr]
      refine ⟨fun he ↦ ⟨C, ⟨e'.1, he⟩, rfl⟩, fun ⟨C₁, ⟨e₁, he₁⟩, h⟩ ↦ ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · cases h1; cases h2; exact he₁
      · cases h1
    · simp only [clusterEdgeGraph_adj_inr_inl]
      refine ⟨fun he ↦ ⟨C', ⟨e.1, he⟩, Sym2.eq_swap⟩, fun ⟨C₁, ⟨e₁, he₁⟩, h⟩ ↦ ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · cases h1
      · cases h1; cases h2; exact he₁
    · simp
  rw [hbij, Finset.card_biUnion]
  · have h3 : ∀ C : D.Cluster,
        ((D.clusterEdges C).attach.image fun e ↦
          (s(Sum.inl C, Sum.inr ⟨e.1, D.clusterEdges_subset_edgeFinset C e.2⟩) :
            Sym2 (D.Cluster ⊕ D.graph.edgeFinset))).card = 3 := fun C ↦ by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, D.card_clusterEdges]
      · intro e₁ e₂ h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hinj : (⟨e₁.1, D.clusterEdges_subset_edgeFinset C e₁.2⟩ : D.graph.edgeFinset) =
              ⟨e₂.1, D.clusterEdges_subset_edgeFinset C e₂.2⟩ := Sum.inr.inj h2
          exact Subtype.ext (congrArg (fun x : D.graph.edgeFinset ↦ x.1) hinj)
        · cases h1
    simp_rw [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx₂
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1.symm
    · cases h1

/-- If `D` is e-connected, then `D.clusterEdgeGraph` is connected. -/
theorem TriDiagram.IsEConnected.clusterEdgeGraph_connected {k : ℕ} {D : TriDiagram k}
    (hD : D.IsEConnected) : D.clusterEdgeGraph.Connected := by
  have hd := (D.isEConnected_iff_dualGraph_connected).mp hD
  obtain ⟨C₀⟩ := hd.nonempty
  have hwalk : ∀ {C₁ C₂ : D.Cluster}, D.dualGraph.Walk C₁ C₂ →
      D.clusterEdgeGraph.Reachable (Sum.inl C₁) (Sum.inl C₂) := by
    intro C₁ C₂ wk; induction wk with
    | nil => exact .rfl
    | @cons C₁ Cm _ hadj _ ih =>
      obtain ⟨e, he₁, hem⟩ := Finset.not_disjoint_iff.mp ((D.dualGraph_adj_iff C₁ Cm).mp hadj).2
      let ev : D.graph.edgeFinset := ⟨e, D.clusterEdges_subset_edgeFinset C₁ he₁⟩
      exact (SimpleGraph.Adj.reachable ((D.clusterEdgeGraph_adj_inl_inr C₁ ev).mpr he₁)).trans
        ((SimpleGraph.Adj.reachable ((D.clusterEdgeGraph_adj_inr_inl ev Cm).mpr hem)).trans ih)
  have hreach_C₀ : ∀ x : D.Cluster ⊕ D.graph.edgeFinset,
      D.clusterEdgeGraph.Reachable (Sum.inl C₀) x := by
    rintro (C | e)
    · obtain ⟨w⟩ := hd.preconnected C₀ C; exact hwalk w
    · obtain ⟨j, hj⟩ := (D.mem_edgeFinset_iff e.1).mp e.2
      obtain ⟨w⟩ := hd.preconnected C₀ (D.clusterOf j)
      exact (hwalk w).trans (SimpleGraph.Adj.reachable
        ((D.clusterEdgeGraph_adj_inl_inr (D.clusterOf j) e).mpr (by simpa using hj)))
  exact { preconnected := fun x y ↦ (hreach_C₀ x).symm.trans (hreach_C₀ y)
          nonempty := ⟨Sum.inl C₀⟩ }

private lemma natCard_edgeSet_eq_card_edgeFinset {W : Type*} (G : SimpleGraph W)
    [Fintype G.edgeSet] : Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl

/-- For any e-connected diagram `D`, `D.graph.edgeFinset.card ≤ 2 * Fintype.card D.Cluster + 1`. -/
theorem TriDiagram.card_edgeFinset_le_two_mul_card_cluster_add_one {k : ℕ} {D : TriDiagram k}
    (hD : D.IsEConnected) :
    D.graph.edgeFinset.card ≤ 2 * Fintype.card D.Cluster + 1 := by
  have hle := hD.clusterEdgeGraph_connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe,
    natCard_edgeSet_eq_card_edgeFinset, D.card_edgeFinset_clusterEdgeGraph] at hle
  omega

private lemma exists_connected_prefix_equiv {α : Type*} [Fintype α]
    (G : SimpleGraph α) (hG : G.Connected) :
    ∃ C : Fin (Fintype.card α) ≃ α,
      ∀ r : Fin (Fintype.card α), 0 < r.1 →
        ∃ s : Fin (Fintype.card α), s < r ∧ G.Adj (C s) (C r) := by
  classical
  have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr hG.nonempty
  have hbuild : ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card α →
      ∃ g : Fin m ↪ α, ∀ r : Fin m, 0 < r.1 → ∃ s : Fin m, s < r ∧ G.Adj (g s) (g r) := by
    intro m hm1; induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_zero_or_pos m with rfl | hmpos
      · intro _; exact ⟨⟨fun _ ↦ hG.nonempty.some, fun i j _ ↦ Fin.ext (by omega)⟩,
          fun r hr ↦ absurd hr (by have := r.2; omega)⟩
      · intro hm_le
        obtain ⟨g, hg⟩ := ih hmpos (by omega)
        let S : Finset α := Finset.univ.map g
        have hdiff_ne : (Finset.univ \ S).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
            Finset.card_univ]
          have : S.card = m := by simp [S]
          omega
        obtain ⟨y, hy⟩ := hdiff_ne
        obtain ⟨wk⟩ := hG.preconnected (g ⟨0, hmpos⟩) y
        have hex_edge : ∀ {u v : α}, G.Walk u v → u ∈ S → v ∉ S →
            ∃ u' ∈ S, ∃ v' ∉ S, G.Adj u' v' := by
          intro u v w; induction w with
          | nil => intro hu hv; exact (hv hu).elim
          | @cons u z _ hadj _ ihw =>
            intro hu hv; exact if hz : z ∈ S then ihw hz hv else ⟨u, hu, z, hz, hadj⟩
        obtain ⟨u', hu'S, v', hv'S, hadj_uv⟩ :=
          hex_edge wk (Finset.mem_map_of_mem g (Finset.mem_univ _)) (Finset.mem_sdiff.mp hy).2
        obtain ⟨s₀, _, rfl⟩ := Finset.mem_map.mp hu'S
        let g' : Fin (m + 1) → α := Fin.snoc g v'
        have hg'_inj : Function.Injective g' := by
          intro i j hij
          cases i using Fin.lastCases with
          | last =>
            cases j using Fin.lastCases with
            | last => rfl
            | cast j' =>
              exfalso; dsimp [g'] at hij
              rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact hv'S (hij ▸ Finset.mem_map_of_mem g (Finset.mem_univ j'))
          | cast i' =>
            cases j using Fin.lastCases with
            | last =>
              exfalso; dsimp [g'] at hij
              rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
              exact hv'S (hij.symm ▸ Finset.mem_map_of_mem g (Finset.mem_univ i'))
            | cast j' =>
              dsimp [g'] at hij
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
              exact congrArg Fin.castSucc (g.injective hij)
        refine ⟨⟨g', hg'_inj⟩, fun r hr ↦ ?_⟩
        cases r using Fin.lastCases with
        | last =>
          exact ⟨Fin.castSucc s₀, Fin.castSucc_lt_last s₀, by simpa [g'] using hadj_uv⟩
        | cast r' =>
          obtain ⟨s, hs_lt, hadj_s⟩ := hg r' (by simpa using hr)
          exact ⟨Fin.castSucc s, Fin.castSucc_lt_castSucc_iff.mpr hs_lt, by simpa [g'] using hadj_s⟩
  obtain ⟨g, hg⟩ := hbuild (Fintype.card α) hcard_pos le_rfl
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨g.injective, Fintype.card_fin _⟩), hg⟩

private lemma clusterEdges_eq_of_clusterVerts_eq_three {k : ℕ} (D : TriDiagram k) (C : D.Cluster)
    {x y z : Fin D.V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hC : D.clusterVerts C = {x, y, z}) :
    D.clusterEdges C = {s(x, y), s(x, z), s(y, z)} := by
  ext e; rw [D.mem_clusterEdges_iff, hC]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | simp [Sym2.eq_swap]
  · rcases he with rfl | rfl | rfl
    · exact ⟨x, by simp, y, by simp, hxy, rfl⟩
    · exact ⟨x, by simp, z, by simp, hxz, rfl⟩
    · exact ⟨y, by simp, z, by simp, hyz, rfl⟩

private lemma connected_cluster_plane_induction {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected) :
    2 * D.V ≤ D.graph.edgeFinset.card + 3 ∧
      (2 * D.V = D.graph.edgeFinset.card + 3 →
        D.V = Fintype.card D.Cluster + 2 ∧
          D.graph.edgeFinset.card = 2 * Fintype.card D.Cluster + 1) := by
  have hd : D.dualGraph.Connected := D.isEConnected_iff_dualGraph_connected.mp hD
  obtain ⟨C, hC_adj⟩ := exists_connected_prefix_equiv D.dualGraph hd
  let U := Fintype.card D.Cluster
  have hU : 1 ≤ U := Fintype.card_pos_iff.mpr hd.nonempty
  let Vm (m : ℕ) : Finset (Fin D.V) :=
    (Finset.univ.filter (fun s : Fin U ↦ s.1 < m)).biUnion (fun s ↦ D.clusterVerts (C s))
  let Em (m : ℕ) : Finset (Sym2 (Fin D.V)) :=
    (Finset.univ.filter (fun s : Fin U ↦ s.1 < m)).biUnion (fun s ↦ D.clusterEdges (C s))
  have hend : ∀ {m : ℕ} {a b : Fin D.V}, s(a, b) ∈ Em m → a ∈ Vm m ∧ b ∈ Vm m := by
    intro m a b he
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp he
    obtain ⟨u, hu, v, hv, _, heq⟩ := (D.mem_clusterEdges_iff (C s) s(a, b)).mp hes
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨s, hs, hu⟩, Finset.mem_biUnion.mpr ⟨s, hs, hv⟩⟩
    · exact ⟨Finset.mem_biUnion.mpr ⟨s, hs, hv⟩, Finset.mem_biUnion.mpr ⟨s, hs, hu⟩⟩
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ U →
      2 * (Vm m).card ≤ (Em m).card + 3 ∧
        (2 * (Vm m).card = (Em m).card + 3 →
          (Vm m).card = m + 2 ∧ (Em m).card = 2 * m + 1 ∧
            ∀ T : Finset (Fin D.V), T.card = 3 →
              (∀ u ∈ T, ∀ v ∈ T, u ≠ v → s(u, v) ∈ Em m) →
              ∃ s : Fin U, s.1 < m ∧ D.clusterVerts (C s) = T) := by
    intro m hm1; induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_zero_or_pos m with rfl | hmpos
      · intro _; rw [Nat.zero_add]
        have hflt : Finset.univ.filter (fun s : Fin U ↦ s.1 < 1) = {⟨0, hU⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        have hV1 : Vm 1 = D.clusterVerts (C ⟨0, hU⟩) := by
          dsimp only [Vm]; rw [hflt, Finset.singleton_biUnion]
        have hE1 : Em 1 = D.clusterEdges (C ⟨0, hU⟩) := by
          dsimp only [Em]; rw [hflt, Finset.singleton_biUnion]
        have hcV : (Vm 1).card = 3 := by rw [hV1, D.card_clusterVerts]
        have hcE : (Em 1).card = 3 := by rw [hE1, D.card_clusterEdges]
        refine ⟨by omega, fun _ ↦ ⟨by omega, by omega, fun T hT3 hTpairs ↦ ?_⟩⟩
        refine ⟨⟨0, hU⟩, Nat.zero_lt_one,
          (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_).symm⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
          obtain ⟨v, hv, huv⟩ : ∃ v ∈ T, u ≠ v :=
            if hux : u = x then ⟨y, hy, hux ▸ hxy⟩ else ⟨x, hx, hux⟩
          obtain ⟨a, ha, b, hb, _, heq⟩ :=
            (D.mem_clusterEdges_iff _ _).mp (hE1 ▸ hTpairs u hu v hv huv)
          exact (Sym2.eq_iff.mp heq).elim (fun h ↦ h.1 ▸ ha) (fun h ↦ h.1 ▸ hb)
        · rw [D.card_clusterVerts, hT3]
      · intro hmU
        obtain ⟨ih_le, ih_eq⟩ := ih hmpos (by omega)
        let r : Fin U := ⟨m, hmU⟩
        have hflt : Finset.univ.filter (fun s : Fin U ↦ s.1 < m + 1) =
            insert r (Finset.univ.filter (fun s : Fin U ↦ s.1 < m)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r]; omega
        have hVm_succ : Vm (m + 1) = D.clusterVerts (C r) ∪ Vm m := by
          dsimp only [Vm]; rw [hflt, Finset.biUnion_insert]
        have hEm_succ : Em (m + 1) = D.clusterEdges (C r) ∪ Em m := by
          dsimp only [Em]; rw [hflt, Finset.biUnion_insert]
        obtain ⟨s₀, hs₀_lt, hadj_s₀⟩ := hC_adj r hmpos
        obtain ⟨e₀, he₀_s₀, he₀_r⟩ :=
          Finset.not_disjoint_iff.mp ((D.dualGraph_adj_iff (C s₀) (C r)).mp hadj_s₀).2
        have he₀_Em : e₀ ∈ Em m := Finset.mem_biUnion.mpr
          ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt⟩, he₀_s₀⟩
        obtain ⟨x, hx_r, y, hy_r, hxy, rfl⟩ := (D.mem_clusterEdges_iff (C r) e₀).mp he₀_r
        obtain ⟨hx_Vm, hy_Vm⟩ := hend he₀_Em
        have hsub_xy : ({x, y} : Finset (Fin D.V)) ⊆ D.clusterVerts (C r) := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          exact hw.elim (· ▸ hx_r) (· ▸ hy_r)
        obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset hsub_xy, D.card_clusterVerts, Finset.card_pair hxy] :
            (D.clusterVerts (C r) \ {x, y}).card = 1)
        obtain ⟨hz_r, hz_not_xy⟩ := Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)
        have hzx : z ≠ x := fun h ↦ hz_not_xy (by simp [h])
        have hzy : z ≠ y := fun h ↦ hz_not_xy (by simp [h])
        have hCr_verts : D.clusterVerts (C r) = {x, y, z} :=
          (Finset.eq_of_subset_of_card_le
            (fun w hw ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                           rcases hw with rfl | rfl | rfl <;> assumption)
            (by rw [D.card_clusterVerts, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
                  Finset.card_pair hzy.symm])).symm
        have hCr_edges : D.clusterEdges (C r) = {s(x, y), s(x, z), s(y, z)} :=
          clusterEdges_eq_of_clusterVerts_eq_three D (C r) hxy hzx.symm hzy.symm hCr_verts
        by_cases hzVm : z ∈ Vm m
        · have hVeq : Vm (m + 1) = Vm m := by
            rw [hVm_succ, hCr_verts, Finset.union_eq_right]
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hEsub : Em m ⊆ Em (m + 1) := by rw [hEm_succ]; exact Finset.subset_union_right
          have hEcard_le : (Em m).card ≤ (Em (m + 1)).card := Finset.card_le_card hEsub
          refine ⟨by rw [hVeq]; omega, fun heq_succ ↦ ?_⟩
          exfalso; rw [hVeq] at heq_succ
          have hE_eq : Em (m + 1) = Em m :=
            (Finset.eq_of_subset_of_card_le hEsub (by omega)).symm
          obtain ⟨_, _, hcliques⟩ := ih_eq (by omega)
          have hCr_sub : D.clusterEdges (C r) ⊆ Em m := by
            rw [← hE_eq, hEm_succ]; exact Finset.subset_union_left
          obtain ⟨s, hs_lt, hs_eq⟩ := hcliques (D.clusterVerts (C r)) (D.card_clusterVerts _)
            (fun u hu v hv huv ↦
              hCr_sub ((D.mem_clusterEdges_iff _ _).mpr ⟨u, hu, v, hv, huv, rfl⟩))
          have hsr : s = r := C.injective (D.clusterVerts_injective hs_eq)
          have hlt' : s.1 < m := hs_lt
          rw [hsr] at hlt'
          exact lt_irrefl m hlt'
        · have hVins : Vm (m + 1) = insert z (Vm m) := by
            ext w; simp only [hVm_succ, hCr_verts, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨by rintro ((rfl | rfl | rfl) | hw)
                      exacts [Or.inr hx_Vm, Or.inr hy_Vm, Or.inl rfl, Or.inr hw],
              by rintro (rfl | hw); exacts [Or.inl (Or.inr (Or.inr rfl)), Or.inr hw]⟩
          have hEins : Em (m + 1) = insert s(x, z) (insert s(y, z) (Em m)) := by
            ext e; simp only [hEm_succ, hCr_edges, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨by rintro ((rfl | rfl | rfl) | he)
                      exacts [Or.inr (Or.inr he₀_Em), Or.inl rfl, Or.inr (Or.inl rfl),
                        Or.inr (Or.inr he)],
              by rintro (rfl | rfl | he)
                 exacts [Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr rfl)), Or.inr he]⟩
          have hxz_not : s(x, z) ∉ Em m := fun h ↦ hzVm (hend h).2
          have hyz_not : s(y, z) ∉ Em m := fun h ↦ hzVm (hend h).2
          have hxz_ne_yz : s(x, z) ≠ s(y, z) := fun h ↦
            (Sym2.eq_iff.mp h).elim (fun h1 ↦ hxy h1.1) (fun h2 ↦ hzx h2.1.symm)
          have hVcard_succ : (Vm (m + 1)).card = (Vm m).card + 1 := by
            rw [hVins, Finset.card_insert_of_notMem hzVm]
          have hEcard_succ : (Em (m + 1)).card = (Em m).card + 2 := by
            rw [hEins, Finset.card_insert_of_notMem (by simp [hxz_ne_yz, hxz_not]),
              Finset.card_insert_of_notMem hyz_not]
          refine ⟨by omega, fun heq_succ ↦ ?_⟩
          obtain ⟨hVc_m, hEc_m, hcliques⟩ := ih_eq (by omega)
          refine ⟨by omega, by omega, fun T hT3 hTpairs ↦ ?_⟩
          by_cases hzT : z ∈ T
          · refine ⟨r, by dsimp [r]; omega, ?_⟩
            rw [hCr_verts]
            refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by
              rw [hT3, Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]),
                Finset.card_pair hzy.symm])).symm
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            rcases eq_or_ne u z with rfl | huz
            · exact Or.inr (Or.inr rfl)
            · have he := hTpairs u hu z hzT huz
              rw [hEins, Finset.mem_insert, Finset.mem_insert] at he
              rcases he with he_xz | he_yz | he_Em
              · exact Or.inl ((Sym2.eq_iff.mp he_xz).elim And.left (fun h ↦ absurd h.1 huz))
              · exact Or.inr (Or.inl ((Sym2.eq_iff.mp he_yz).elim And.left
                  (fun h ↦ absurd h.1 huz)))
              · exact absurd (hend he_Em).2 hzVm
          · obtain ⟨s, hs_lt, hs_eq⟩ := hcliques T hT3 fun u hu v hv huv ↦ by
              have he := hTpairs u hu v hv huv
              rw [hEins, Finset.mem_insert, Finset.mem_insert] at he
              rcases he with he_xz | he_yz | he_Em
              · exact absurd ((Sym2.eq_iff.mp he_xz).elim (fun h ↦ h.2 ▸ hv)
                  (fun h ↦ h.1 ▸ hu)) hzT
              · exact absurd ((Sym2.eq_iff.mp he_yz).elim (fun h ↦ h.2 ▸ hv)
                  (fun h ↦ h.1 ▸ hu)) hzT
              · exact he_Em
            exact ⟨s, by omega, hs_eq⟩
  have hfltU : Finset.univ.filter (fun s : Fin U ↦ s.1 < U) = Finset.univ :=
    Finset.filter_true_of_mem fun s _ ↦ s.2
  have hVU : Vm U = Finset.univ := by
    ext v; simp only [Vm, hfltU, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, a, rfl⟩ := D.surj v
    exact ⟨C.symm (D.clusterOf j), by
      rw [C.apply_symm_apply, D.clusterVerts_clusterOf]
      exact (D.mem_triVerts j _).mpr ⟨a, rfl⟩⟩
  have hEU : Em U = D.graph.edgeFinset := by
    ext e; simp only [Em, hfltU, Finset.mem_biUnion, Finset.mem_univ, true_and,
      D.mem_edgeFinset_iff]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨C.symm (D.clusterOf j), ?_⟩⟩
    · obtain ⟨j, hj⟩ := D.clusterOf_surjective (C s)
      exact ⟨j, by rwa [← hj, D.clusterEdges_clusterOf] at hs⟩
    · rwa [C.apply_symm_apply, D.clusterEdges_clusterOf]
  obtain ⟨hleU, heqU⟩ := hind U hU le_rfl
  rw [hVU, Finset.card_univ, Fintype.card_fin, hEU] at hleU heqU
  exact ⟨hleU, fun h ↦ ⟨(heqU h).1, (heqU h).2.1⟩⟩

/-- **Fundamental Triangle-Plane Inequality**: every e-connected triangle diagram `D` satisfies
`2 * D.V ≤ D.graph.edgeFinset.card + 3`. -/
theorem TriDiagram.two_mul_V_le_edgeCard_add_three {k : ℕ} {D : TriDiagram k}
    (hD : D.IsEConnected) :
    2 * D.V ≤ D.graph.edgeFinset.card + 3 :=
  (connected_cluster_plane_induction hD).1

/-- Every e-connected triangle diagram `D` satisfies `D.V ≤ Fintype.card D.Cluster + 2`. -/
theorem TriDiagram.V_le_card_cluster_add_two {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected) :
    D.V ≤ Fintype.card D.Cluster + 2 := by
  have h1 := D.two_mul_V_le_edgeCard_add_three hD
  have h2 := D.card_edgeFinset_le_two_mul_card_cluster_add_one hD
  omega

/-- Every e-connected triangle diagram `D` satisfies `D.V ≤ k + 2`. -/
theorem TriDiagram.V_le_add_two {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected) :
    D.V ≤ k + 2 :=
  (D.V_le_card_cluster_add_two hD).trans (Nat.add_le_add_right D.card_cluster_le 2)

/-- Every e-connected triangle diagram `D` satisfies `D.graph.edgeFinset.card ≤ 2 * k + 1`. -/
theorem TriDiagram.card_edgeFinset_le {k : ℕ} {D : TriDiagram k} (hD : D.IsEConnected) :
    D.graph.edgeFinset.card ≤ 2 * k + 1 :=
  (D.card_edgeFinset_le_two_mul_card_cluster_add_one hD).trans (by
    have := D.card_cluster_le; omega)

/-- Upper-border super-triangle tree predicate (`2 * D.V = D.graph.edgeFinset.card + 3` for an
e-connected diagram `D`, corresponding to the main diagonal `I_l` of Figure 5). -/
def TriDiagram.IsSuperTriangleTree {k : ℕ} (D : TriDiagram k) : Prop :=
  D.IsEConnected ∧ 2 * D.V = D.graph.edgeFinset.card + 3

/-- Definitional unfolding of `TriDiagram.IsSuperTriangleTree`. -/
theorem TriDiagram.isSuperTriangleTree_def {k : ℕ} (D : TriDiagram k) :
    D.IsSuperTriangleTree = (D.IsEConnected ∧ 2 * D.V = D.graph.edgeFinset.card + 3) := by
  unfold TriDiagram.IsSuperTriangleTree; rfl

/-- Decidability of `TriDiagram.IsSuperTriangleTree`. -/
noncomputable instance instDecidablePredIsSuperTriangleTree (k : ℕ) :
    DecidablePred (TriDiagram.IsSuperTriangleTree (k := k)) := fun D ↦
  decidable_of_iff (D.IsEConnected ∧ 2 * D.V = D.graph.edgeFinset.card + 3)
    (D.isSuperTriangleTree_def ▸ Iff.rfl)

/-- Maximal triangle-tree predicate (`D.V = k + 2` and `D.graph.edgeFinset.card = 2 * k + 1`). -/
def TriDiagram.IsMaxTriTree {k : ℕ} (D : TriDiagram k) : Prop :=
  D.IsEConnected ∧ D.V = k + 2 ∧ D.graph.edgeFinset.card = 2 * k + 1

/-- Definitional unfolding of `TriDiagram.IsMaxTriTree`. -/
theorem TriDiagram.isMaxTriTree_def {k : ℕ} (D : TriDiagram k) :
    D.IsMaxTriTree = (D.IsEConnected ∧ D.V = k + 2 ∧ D.graph.edgeFinset.card = 2 * k + 1) := by
  unfold TriDiagram.IsMaxTriTree; rfl

/-- Decidability of `TriDiagram.IsMaxTriTree`. -/
noncomputable instance instDecidablePredIsMaxTriTree (k : ℕ) :
    DecidablePred (TriDiagram.IsMaxTriTree (k := k)) := fun D ↦
  decidable_of_iff (D.IsEConnected ∧ D.V = k + 2 ∧ D.graph.edgeFinset.card = 2 * k + 1)
    (D.isMaxTriTree_def ▸ Iff.rfl)

/-- Minimal triangle-tree predicate (`D.V = 3` and `D.graph.edgeFinset.card = 3`). -/
def TriDiagram.IsMinTriTree {k : ℕ} (D : TriDiagram k) : Prop :=
  D.IsEConnected ∧ D.V = 3 ∧ D.graph.edgeFinset.card = 3

/-- Definitional unfolding of `TriDiagram.IsMinTriTree`. -/
theorem TriDiagram.isMinTriTree_def {k : ℕ} (D : TriDiagram k) :
    D.IsMinTriTree = (D.IsEConnected ∧ D.V = 3 ∧ D.graph.edgeFinset.card = 3) := by
  unfold TriDiagram.IsMinTriTree; rfl

/-- Decidability of `TriDiagram.IsMinTriTree`. -/
noncomputable instance instDecidablePredIsMinTriTree (k : ℕ) :
    DecidablePred (TriDiagram.IsMinTriTree (k := k)) := fun D ↦
  decidable_of_iff (D.IsEConnected ∧ D.V = 3 ∧ D.graph.edgeFinset.card = 3)
    (D.isMinTriTree_def ▸ Iff.rfl)

/-- Exact cluster-count characterization of `IsSuperTriangleTree`. -/
theorem TriDiagram.isSuperTriangleTree_iff {k : ℕ} (D : TriDiagram k) :
    D.IsSuperTriangleTree ↔
      D.IsEConnected ∧ D.V = Fintype.card D.Cluster + 2 ∧
        D.graph.edgeFinset.card = 2 * Fintype.card D.Cluster + 1 := by
  rw [isSuperTriangleTree_def]
  refine ⟨fun ⟨hD, heq⟩ ↦ ?_, fun ⟨hD, hV, hE⟩ ↦ ⟨hD, by omega⟩⟩
  obtain ⟨hV, hE⟩ := (connected_cluster_plane_induction hD).2 heq
  exact ⟨hD, hV, hE⟩

/-- For any super-triangle tree `D`, `D.clusterEdgeGraph` is a tree. -/
theorem TriDiagram.IsSuperTriangleTree.clusterEdgeGraph_isTree {k : ℕ} {D : TriDiagram k}
    (h : D.IsSuperTriangleTree) : D.clusterEdgeGraph.IsTree := by
  obtain ⟨hD, _, hE⟩ := D.isSuperTriangleTree_iff.mp h
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hD.clusterEdgeGraph_connected, ?_⟩
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_coe, D.card_edgeFinset_clusterEdgeGraph, hE]
  omega

/-- Vertex-count characterization of `IsMaxTriTree`:
`D.IsMaxTriTree ↔ D.IsEConnected ∧ D.V = k + 2`. -/
theorem TriDiagram.isMaxTriTree_iff {k : ℕ} (D : TriDiagram k) :
    D.IsMaxTriTree ↔ D.IsEConnected ∧ D.V = k + 2 := by
  rw [isMaxTriTree_def]
  refine ⟨fun ⟨hD, hV, _⟩ ↦ ⟨hD, hV⟩, fun ⟨hD, hV⟩ ↦ ⟨hD, hV, ?_⟩⟩
  have h1 := D.two_mul_V_le_edgeCard_add_three hD
  have h2 := D.card_edgeFinset_le hD
  omega

/-- Every maximal triangle tree is a super-triangle tree with `Fintype.card D.Cluster = k`. -/
theorem TriDiagram.IsMaxTriTree.isSuperTriangleTree_and_card_cluster {k : ℕ} {D : TriDiagram k}
    (h : D.IsMaxTriTree) : D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = k := by
  rw [isMaxTriTree_def] at h
  obtain ⟨hD, hV, hE⟩ := h
  have hsup : D.IsSuperTriangleTree := D.isSuperTriangleTree_def ▸ ⟨hD, by omega⟩
  obtain ⟨_, hVc, _⟩ := D.isSuperTriangleTree_iff.mp hsup
  exact ⟨hsup, by omega⟩

/-- Every maximal triangle tree is a super-triangle tree. -/
theorem TriDiagram.IsMaxTriTree.isSuperTriangleTree {k : ℕ} {D : TriDiagram k}
    (h : D.IsMaxTriTree) : D.IsSuperTriangleTree :=
  h.isSuperTriangleTree_and_card_cluster.1

/-- Every maximal triangle tree has `k` distinct co-triangle clusters. -/
theorem TriDiagram.IsMaxTriTree.card_cluster {k : ℕ} {D : TriDiagram k}
    (h : D.IsMaxTriTree) : Fintype.card D.Cluster = k :=
  h.isSuperTriangleTree_and_card_cluster.2

/-- In a maximal triangle tree, `D.clusterOf : Fin k → D.Cluster` is bijective. -/
theorem TriDiagram.IsMaxTriTree.clusterOf_bijective {k : ℕ} {D : TriDiagram k}
    (h : D.IsMaxTriTree) : Function.Bijective D.clusterOf :=
  (Fintype.bijective_iff_surjective_and_card D.clusterOf).mpr
    ⟨D.clusterOf_surjective, by rw [Fintype.card_fin, h.card_cluster]⟩

/-- Cluster characterization of `IsMinTriTree`: `D.IsMinTriTree ↔ D.IsSuperTriangleTree ∧
Fintype.card D.Cluster = 1`. -/
theorem TriDiagram.isMinTriTree_iff {k : ℕ} (D : TriDiagram k) :
    D.IsMinTriTree ↔ D.IsSuperTriangleTree ∧ Fintype.card D.Cluster = 1 := by
  rw [isMinTriTree_def, isSuperTriangleTree_iff]
  refine ⟨fun ⟨hD, hV, hE⟩ ↦ ?_, fun ⟨⟨hD, hV, hE⟩, hC⟩ ↦ ⟨hD, by omega, by omega⟩⟩
  have hsup : D.IsSuperTriangleTree := D.isSuperTriangleTree_def ▸ ⟨hD, by omega⟩
  obtain ⟨_, hVc, hEc⟩ := D.isSuperTriangleTree_iff.mp hsup
  exact ⟨⟨hD, hVc, hEc⟩, by omega⟩

/-- Every minimal triangle tree is a super-triangle tree. -/
theorem TriDiagram.IsMinTriTree.isSuperTriangleTree {k : ℕ} {D : TriDiagram k}
    (h : D.IsMinTriTree) : D.IsSuperTriangleTree :=
  (D.isMinTriTree_iff.mp h).1

/-- Vertex-count characterization of `IsMinTriTree`: `D.IsMinTriTree ↔ D.V = 3`. -/
theorem TriDiagram.isMinTriTree_iff_V_eq_three {k : ℕ} (D : TriDiagram k) :
    D.IsMinTriTree ↔ D.V = 3 := by
  refine ⟨fun h ↦ (D.isMinTriTree_def ▸ h).2.1, fun hV ↦ ?_⟩
  have hk : 1 ≤ k := by have := D.V_le; omega
  have hverts : ∀ j : Fin k, D.triVerts j = Finset.univ := fun j ↦
    Finset.eq_univ_of_card (D.triVerts j)
      (by rw [Fintype.card_fin]; exact (D.card_triVerts j).trans hV.symm)
  have hedges_eq : ∀ j : Fin k, D.triEdges j = D.triEdges ⟨0, hk⟩ := fun j ↦
    (D.triVerts_eq_iff_triEdges_eq j ⟨0, hk⟩).mp ((hverts j).trans (hverts ⟨0, hk⟩).symm)
  have hconn : D.IsEConnected := by
    rw [D.isEConnected_def]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨⟨0, hk⟩⟩ }
    rcases eq_or_ne j₁ j₂ with rfl | hne
    · exact .rfl
    · refine SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff j₁ j₂).mpr ⟨hne, ?_⟩)
      rw [hedges_eq j₁, hedges_eq j₂, Finset.disjoint_self_iff_empty]
      exact (Finset.card_pos.mp (by rw [D.card_triEdges ⟨0, hk⟩]; decide)).ne_empty
  have hE : D.graph.edgeFinset = D.triEdges ⟨0, hk⟩ := by
    ext e; rw [D.mem_edgeFinset_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hedges_eq j ▸ hj, fun h0 ↦ ⟨⟨0, hk⟩, h0⟩⟩
  rw [D.isMinTriTree_def]
  exact ⟨hconn, hV, by rw [hE, D.card_triEdges]⟩

private abbrev dualTreeCounterexample : TriDiagram 4 where
  V := 5
  vmap
    | 0 => ![0, 1, 2]
    | 1 => ![1, 2, 3]
    | 2 => ![2, 3, 4]
    | 3 => ![3, 4, 0]
  surj := by decide
  canonical := by decide
  proper := by decide

/-- **Dual-Tree Separation Witness (`k = 4`)**: the `4`-triangle diagram with triangles
`(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 0)` on `Fin 5` is e-connected and its cluster dual graph
`D.dualGraph` is a `4`-vertex path tree, yet `D.V = 5` and `D.graph.edgeFinset.card = 9`, so
`2 * D.V = 10 < 12 = E + 3` (`¬ D.IsSuperTriangleTree`). -/
theorem exists_triDiagram_four_dualTree_not_superTriangleTree :
    ∃ D : TriDiagram 4,
      D.IsEConnected ∧ D.dualGraph.IsTree ∧ ¬ D.IsSuperTriangleTree ∧
        D.V = 5 ∧ D.graph.edgeFinset.card = 9 := by
  let D := dualTreeCounterexample
  let rawE : Fin 4 → Finset (Sym2 (Fin D.V))
    | 0 => {s(0, 1), s(1, 2), s(2, 0)}
    | 1 => {s(1, 2), s(2, 3), s(3, 1)}
    | 2 => {s(2, 3), s(3, 4), s(4, 2)}
    | 3 => {s(3, 4), s(4, 0), s(0, 3)}
  have htriE : ∀ j : Fin 4, D.triEdges j = rawE j := fun j ↦ by
    rw [D.triEdges_def]; fin_cases j <;> rfl
  have hE : D.graph.edgeFinset.card = 9 := by
    rw [D.edgeFinset_eq_biUnion, Finset.biUnion_congr rfl fun j _ ↦ htriE j]
    decide
  have hstep_adj : ∀ a b : Fin 4, D.stepGraph.Adj a b ↔ a ≠ b ∧ ¬ Disjoint (rawE a) (rawE b) :=
    fun a b ↦ by rw [D.stepGraph_adj_iff, htriE a, htriE b]
  have h01 : D.stepGraph.Adj 0 1 := (hstep_adj 0 1).mpr (by decide)
  have h12 : D.stepGraph.Adj 1 2 := (hstep_adj 1 2).mpr (by decide)
  have h23 : D.stepGraph.Adj 2 3 := (hstep_adj 2 3).mpr (by decide)
  have hD : D.IsEConnected := by
    rw [D.isEConnected_def]
    refine { preconnected := fun j₁ j₂ ↦ ?_, nonempty := ⟨0⟩ }
    have h0 : ∀ j : Fin 4, D.stepGraph.Reachable 0 j := fun j ↦ by
      fin_cases j
      · exact .rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact (h0 j₁).symm.trans (h0 j₂)
  have hinj_cl : Function.Injective D.clusterOf := fun a b h ↦ by
    have heqE : rawE a = rawE b := by
      have heqE' := (D.triVerts_eq_iff_triEdges_eq a b).mp ((D.clusterOf_eq_iff a b).mp h)
      rw [htriE a, htriE b] at heqE'
      exact heqE'
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd heqE (by decide)
  have hbij_cl : Function.Bijective D.clusterOf := ⟨hinj_cl, D.clusterOf_surjective⟩
  have hCcard : Fintype.card D.Cluster = 4 := by
    simpa using (Fintype.card_of_bijective hbij_cl).symm
  let eqv := Equiv.ofBijective D.clusterOf hbij_cl
  have hdual_edges : D.dualGraph.edgeFinset.card = 3 := by
    let pathE : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
    have hpath_mem : ∀ a b : Fin 4, s(a, b) ∈ pathE ↔ a ≠ b ∧ ¬ Disjoint (rawE a) (rawE b) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hcard_path : pathE.card = 3 := by decide
    rw [← hcard_path]; symm
    refine Finset.card_bij (fun e _ ↦ e.map eqv)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Sym2.map.injective eqv.injective h) (fun e he ↦ ?_)
    · induction e using Sym2.inductionOn with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet, D.dualGraph_adj_iff]
        change eqv a ≠ eqv b ∧ ¬ Disjoint (D.clusterEdges (D.clusterOf a))
          (D.clusterEdges (D.clusterOf b))
        rw [eqv.injective.ne_iff, D.clusterEdges_clusterOf, D.clusterEdges_clusterOf,
          htriE a, htriE b]
        exact (hpath_mem a b).mp he
    · induction e using Sym2.inductionOn with
      | _ c₁ c₂ =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, D.dualGraph_adj_iff] at he
        refine ⟨s(eqv.symm c₁, eqv.symm c₂), ?_, by simp⟩
        rw [hpath_mem, eqv.symm.injective.ne_iff]
        refine ⟨he.1, ?_⟩
        have hd : ¬ Disjoint (D.clusterEdges (eqv (eqv.symm c₁)))
            (D.clusterEdges (eqv (eqv.symm c₂))) := by simpa using he.2
        change ¬ Disjoint (D.clusterEdges (D.clusterOf (eqv.symm c₁)))
          (D.clusterEdges (D.clusterOf (eqv.symm c₂))) at hd
        rwa [D.clusterEdges_clusterOf, D.clusterEdges_clusterOf, htriE, htriE] at hd
  have htree : D.dualGraph.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, natCard_edgeSet_eq_card_edgeFinset,
      Nat.card_eq_fintype_card, hdual_edges, hCcard]
    exact ⟨D.isEConnected_iff_dualGraph_connected.mp hD, rfl⟩
  have hnot_sup : ¬ D.IsSuperTriangleTree := fun hs ↦ by
    have h2 : 2 * D.V = D.graph.edgeFinset.card + 3 := (D.isSuperTriangleTree_def ▸ hs).2
    change 2 * 5 = D.graph.edgeFinset.card + 3 at h2; omega
  exact ⟨D, hD, htree, hnot_sup, rfl, hE⟩

end Papers.arxiv_2407_11667
