module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Tuzhilin, "Relations between
   average shortest path length and another centralities in graphs", arXiv:2412.03601 (v1),
   https://arxiv.org/abs/2412.03601, DOI: https://doi.org/10.31857/S0005231025050072. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.03601/README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Centrality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Centrality Bridges for Tuzhilin (`arXiv:2412.03601v1`)

This module introduces the shared graph-theoretic notation and bridges used throughout the
formalization of Mikhail Tuzhilin, *"Relations between average shortest path length and another
centralities in graphs"* (`arXiv:2412.03601v1`), built directly on canonical `Mathlib` and
`PaperLib` `SimpleGraph` carriers (`SimpleGraph.meanDist`, `SimpleGraph.subsetMeanDist`,
`SimpleGraph.vertexClusteringCoeff`, `SimpleGraph.localClusteringCoeff`,
`SimpleGraph.globalClusteringCoeff`, `SimpleGraph.closenessCentrality`, `SimpleGraph.radiality`,
`SimpleGraph.stressCentrality`, `SimpleGraph.pendantCount`, `SimpleGraph.IsGeodetic`, and
`SimpleGraph.closedNeighborSet`).

## Main declarations

* `Papers.«arxiv-2412.03601».openNeighborhoodGraph`, `closedNeighborhoodGraph`,
  `openNeighborhoodFinset`, `closedNeighborhoodFinset`: induced open neighborhood `N(i)` and
  closed neighborhood `N'(i)` of vertex `i` in `G`.
* `Papers.«arxiv-2412.03601».openNeighborhoodMeanDist`, `closedNeighborhoodMeanDist`: ambient
  average shortest-path lengths `L(N(i))` and `L(N'(i))` with respect to ambient graph distance
  `G.dist`.
* `Papers.«arxiv-2412.03601».closedNeighborhoodRadiality`,
  `closedNeighborhoodAvgRadiality`: restricted radiality `\overline{\mathrm{Rad}}(v)` on `N'(i)`
  and its average over `N(i)`.
* `Papers.«arxiv-2412.03601».nonPendantVertices`: the finset `{i : V | 2 ≤ G.degree i}`.
* Basic `_def` and `@[simp]`/`_apply` API lemmas, `globalClusteringCoeff_eq_ordered_triplets_div`,
  and neighborhood cardinality/edge-count bridges.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.03601v1`), Section 2
("Main definitions", lines `67–105`) and Section 3 (`N(i)`, `N'(i)`, ambient `L`, and pendant
division convention, lines `108–109`, `225`, `305`). See `README.md#formalization-notes` for
formalization notes on the compiled source prose and theorems.
-/

@[expose] public section

namespace Papers.arxiv_2412_03601

open SimpleGraph

section NeighborhoodsAndCentralities

variable {V : Type*}

/-- The open neighborhood subgraph `N(i)` induced on `G.neighborSet i`. -/
def openNeighborhoodGraph (G : SimpleGraph V) (i : V) :
    SimpleGraph (G.neighborSet i) :=
  G.induce (G.neighborSet i)

/-- Definitional expansion of `openNeighborhoodGraph`. -/
theorem openNeighborhoodGraph_def (G : SimpleGraph V) (i : V) :
    openNeighborhoodGraph G i = G.induce (G.neighborSet i) := rfl

@[simp, grind =]
theorem openNeighborhoodGraph_adj (G : SimpleGraph V) (i : V) (u v : G.neighborSet i) :
    (openNeighborhoodGraph G i).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- The closed neighborhood subgraph `N'(i)` induced on `G.closedNeighborSet i`. -/
def closedNeighborhoodGraph (G : SimpleGraph V) (i : V) :
    SimpleGraph (G.closedNeighborSet i) :=
  G.induce (G.closedNeighborSet i)

/-- Definitional expansion of `closedNeighborhoodGraph`. -/
theorem closedNeighborhoodGraph_def (G : SimpleGraph V) (i : V) :
    closedNeighborhoodGraph G i = G.induce (G.closedNeighborSet i) := rfl

@[simp, grind =]
theorem closedNeighborhoodGraph_adj (G : SimpleGraph V) (i : V)
    (u v : G.closedNeighborSet i) :
    (closedNeighborhoodGraph G i).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- The finite vertex set of `N(i)` in a finite graph `G`. -/
noncomputable def openNeighborhoodFinset [Fintype V] (G : SimpleGraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.Adj i u

/-- Definitional expansion of `openNeighborhoodFinset`. -/
theorem openNeighborhoodFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    openNeighborhoodFinset G i = G.neighborFinset i := by
  ext u
  classical
  simp [openNeighborhoodFinset, mem_neighborFinset]

@[simp, grind =]
theorem mem_openNeighborhoodFinset [Fintype V] {G : SimpleGraph V} {i u : V} :
    u ∈ openNeighborhoodFinset G i ↔ G.Adj i u := by
  classical
  simp [openNeighborhoodFinset]

@[simp]
theorem card_openNeighborhoodFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : (openNeighborhoodFinset G i).card = G.degree i := by
  rw [openNeighborhoodFinset_def, card_neighborFinset_eq_degree]

/-- The finite vertex set of `N'(i)` in a finite graph `G`. -/
noncomputable def closedNeighborhoodFinset [Fintype V] (G : SimpleGraph V) (i : V) :
    Finset V := by
  classical exact insert i (openNeighborhoodFinset G i)

/-- Definitional expansion of `closedNeighborhoodFinset`. -/
theorem closedNeighborhoodFinset_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (i : V) :
    closedNeighborhoodFinset G i = G.closedNeighborFinset i := by
  ext u
  classical
  simp [closedNeighborhoodFinset]

@[simp, grind =]
theorem mem_closedNeighborhoodFinset [Fintype V] {G : SimpleGraph V} {i u : V} :
    u ∈ closedNeighborhoodFinset G i ↔ u = i ∨ G.Adj i u := by
  classical
  simp [closedNeighborhoodFinset]

@[simp]
theorem card_closedNeighborhoodFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : (closedNeighborhoodFinset G i).card = G.degree i + 1 := by
  classical
  rw [closedNeighborhoodFinset, Finset.card_insert_of_notMem, card_openNeighborhoodFinset]
  rw [mem_openNeighborhoodFinset]
  exact G.loopless.irrefl i

/-- Ambient average shortest-path length `L(N(i))` on the open neighborhood of `i`, using ambient
graph distances in `G`. -/
noncomputable def openNeighborhoodMeanDist [Fintype V] (G : SimpleGraph V) (i : V) : ℝ :=
  G.subsetMeanDist (openNeighborhoodFinset G i)

/-- Definitional expansion of `openNeighborhoodMeanDist`. -/
theorem openNeighborhoodMeanDist_def [Fintype V] (G : SimpleGraph V) (i : V) :
    openNeighborhoodMeanDist G i = G.subsetMeanDist (openNeighborhoodFinset G i) := rfl

/-- Ambient average shortest-path length `L(N'(i))` on the closed neighborhood of `i`, using
ambient graph distances in `G`. -/
noncomputable def closedNeighborhoodMeanDist [Fintype V] (G : SimpleGraph V) (i : V) : ℝ :=
  G.subsetMeanDist (closedNeighborhoodFinset G i)

/-- Definitional expansion of `closedNeighborhoodMeanDist`. -/
theorem closedNeighborhoodMeanDist_def [Fintype V] (G : SimpleGraph V) (i : V) :
    closedNeighborhoodMeanDist G i = G.subsetMeanDist (closedNeighborhoodFinset G i) := rfl

/-- Local clustering coefficient `c_i` expressed as `2 * |E(N(i))| / (d_i * (d_i - 1))`, matching
the source formula directly from `SimpleGraph.vertexClusteringCoeff`. -/
theorem vertexClusteringCoeff_eq_two_mul_edges_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) [inst : Fintype (openNeighborhoodGraph G i).edgeSet] :
    G.vertexClusteringCoeff i =
      (2 * ((openNeighborhoodGraph G i).edgeFinset.card : ℝ)) /
        ((G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
  classical
  rw [vertexClusteringCoeff_def, triangleCountAt_eq_two_mul_card_edgeFinset_induce]
  have hcast : ((G.degree i * (G.degree i - 1) : ℕ) : ℝ) =
      (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by
    cases hdeg : G.degree i with
    | zero => simp
    | succ d => push_cast; ring
  have hcard : (G.induce (G.neighborSet i)).edgeFinset.card =
      (openNeighborhoodGraph G i).edgeFinset.card := by
    rw [edgeFinset, edgeFinset, Set.toFinset_card, Set.toFinset_card]
    refine Fintype.card_congr ?_
    exact Equiv.refl _
  rw [hcast, Nat.cast_mul, Nat.cast_ofNat, hcard]

/-- Global clustering coefficient `C(G)` equals the ordered triangle count divided by
`∑ i, d_i * (d_i - 1)`, matching the source adjacency-sum definition. -/
theorem globalClusteringCoeff_eq_ordered_triplets_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.globalClusteringCoeff =
      (∑ i : V, ∑ j : V, ∑ k : V, if G.Adj i j ∧ G.Adj j k ∧ G.Adj k i then (1 : ℝ) else 0) /
        (∑ i : V, (G.degree i : ℝ) * ((G.degree i : ℝ) - 1)) := by
  rw [globalClusteringCoeff_def, orderedTriangleCount_def, wedgeCount_def]
  have hnum : ((∑ i : V, G.triangleCountAt i : ℕ) : ℝ) =
      ∑ i : V, ∑ j : V, ∑ k : V, if G.Adj i j ∧ G.Adj j k ∧ G.Adj k i then (1 : ℝ) else 0 := by
    simp_rw [triangleCountAt_def]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : G.Adj u i ∧ G.Adj i w ∧ G.Adj w u
    · simp [h, adj_comm]
    · have h' : ¬ (G.Adj i w ∧ G.Adj w u ∧ G.Adj u i) := fun h1 ↦ h ⟨h1.2.2, h1.1, h1.2.1⟩
      simp [h, h']
  have hden : ((∑ i : V, G.degree i * (G.degree i - 1) : ℕ) : ℝ) =
      ∑ i : V, (G.degree i : ℝ) * ((G.degree i : ℝ) - 1) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases G.degree i with
    | zero => simp
    | succ d => push_cast; ring
  rw [hnum, hden]

/-- Restricted radiality `\overline{\mathrm{Rad}}(v)` evaluated in the closed neighborhood graph
`N'(i)`. -/
noncomputable def closedNeighborhoodRadiality [Fintype V] (G : SimpleGraph V) (i : V)
    (v : G.closedNeighborSet i) : ℝ := by
  classical
  exact (closedNeighborhoodGraph G i).radiality v

/-- Definitional expansion of `closedNeighborhoodRadiality`. -/
theorem closedNeighborhoodRadiality_def [Fintype V] (G : SimpleGraph V) (i : V)
    [inst : Fintype (G.closedNeighborSet i)] (v : G.closedNeighborSet i) :
    closedNeighborhoodRadiality G i v =
      @SimpleGraph.radiality (G.closedNeighborSet i) inst (closedNeighborhoodGraph G i) v := by
  unfold closedNeighborhoodRadiality
  convert rfl

/-- Average restricted radiality over the open neighborhood `N(i)` of `i`:
`(1 / d_i) * ∑ v ∈ N(i), \overline{\mathrm{Rad}}(v)`. -/
noncomputable def closedNeighborhoodAvgRadiality [Fintype V] (G : SimpleGraph V) (i : V) : ℝ := by
  classical
  exact (∑ v : G.neighborSet i,
      closedNeighborhoodRadiality G i ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩) /
    (Fintype.card (G.neighborSet i) : ℝ)

/-- Definitional expansion of `closedNeighborhoodAvgRadiality`. -/
theorem closedNeighborhoodAvgRadiality_def [Fintype V] (G : SimpleGraph V) (i : V)
    [inst : Fintype (G.neighborSet i)] :
    closedNeighborhoodAvgRadiality G i =
      (@Finset.univ (G.neighborSet i) inst |>.sum fun v ↦
          closedNeighborhoodRadiality G i ⟨v.1, G.neighborSet_subset_closedNeighborSet i v.2⟩) /
        (@Fintype.card (G.neighborSet i) inst : ℝ) := by
  unfold closedNeighborhoodAvgRadiality
  convert rfl

/-- The finset of non-pendant vertices of degree at least `2` in a finite simple graph `G`. -/
def nonPendantVertices [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ 2 ≤ G.degree v

/-- Definitional expansion of `nonPendantVertices`. -/
theorem nonPendantVertices_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    nonPendantVertices G = Finset.univ.filter fun v ↦ 2 ≤ G.degree v := rfl

@[simp, grind =]
theorem mem_nonPendantVertices [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} :
    v ∈ nonPendantVertices G ↔ 2 ≤ G.degree v := by
  simp [nonPendantVertices_def]

end NeighborhoodsAndCentralities

end Papers.arxiv_2412_03601
