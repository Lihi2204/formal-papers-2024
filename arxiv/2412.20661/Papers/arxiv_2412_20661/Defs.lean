module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sawyer Jack Robertson, "A Comparative Study of Curvature on Trees", arXiv:2412.20661
(source file version_2_rev2.tex, 2025-10-31), https://arxiv.org/abs/2412.20661. Original paper
copyright (c) 2025 Sawyer Jack Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definitions and Beckmann Flow Equivalence for Curvature on Graphs

This module introduces the weighted graph invariants, oriented incidence structure, Beckmann
minimum-cost flow formulation of the 1-Wasserstein distance, lazy weighted random walk measures,
and discrete curvature definitions used in the study of curvature on trees.

## Main declarations

- **Weighted degrees, volume, and leaf edges**: `SimpleGraph.weightedDeg`,
  `SimpleGraph.weightedDeg_def`, `SimpleGraph.weightedDeg_eq_sum_neighborFinset`,
  `SimpleGraph.weightedDeg_one_eq_degree`, `SimpleGraph.weightedDeg_nonneg`,
  `SimpleGraph.IsPosEdgeWeight.weightedDeg_pos_of_adj`,
  `SimpleGraph.IsPosEdgeWeight.weightedDeg_pos_of_connected`,
  `SimpleGraph.IsPosEdgeWeight.le_weightedDeg_of_adj`, `SimpleGraph.graphVolume`,
  `SimpleGraph.graphVolume_def`, `SimpleGraph.graphVolume_one_eq_sum_degree`,
  `SimpleGraph.graphVolume_one_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.IsPosEdgeWeight.graphVolume_eq_two_mul_sum_edgeFinset`,
  `SimpleGraph.IsTree.graphVolume_one_eq`,
  `SimpleGraph.IsPosEdgeWeight.graphVolume_pos_of_connected`, `SimpleGraph.IsLeafEdge`,
  `SimpleGraph.isLeafEdge_def`, `SimpleGraph.isLeafEdge_iff`, `SimpleGraph.isLeafEdge_comm`,
  `SimpleGraph.Connected.two_le_degree_of_not_isLeaf`,
  `SimpleGraph.Connected.two_le_degree_of_adj_of_not_isLeafEdge`,
  `SimpleGraph.Connected.two_le_degree_of_adj_of_isLeaf`.
- **Index-oriented edges and oriented incidence matrix**: `SimpleGraph.OrientedEdge`,
  `SimpleGraph.instFintypeOrientedEdge`, `SimpleGraph.orientedEdgeEquivEdgeSet`,
  `SimpleGraph.orientedEdgeEquivEdgeSet_apply`, `SimpleGraph.card_orientedEdge_eq_card_edgeFinset`,
  `SimpleGraph.orientedIncMatrix`, `SimpleGraph.orientedIncMatrix_def`,
  `SimpleGraph.orientedIncMatrix_apply`, `SimpleGraph.orientedIncMatrix_mulVec_apply`,
  `SimpleGraph.sum_orientedIncMatrix_mulVec`, `SimpleGraph.dotProduct_orientedIncMatrix_mulVec`,
  `SimpleGraph.orientedIncMatrix_transpose_mulVec_apply`,
  `SimpleGraph.Connected.orientedIncMatrix_transpose_mulVec_eq_zero_iff`.
- **Beckmann minimum-cost flow formulation**: `SimpleGraph.beckmannFlowDist`,
  `SimpleGraph.beckmannFlowDist_def`,
  `SimpleGraph.graphTransportDist_le_sum_abs_of_orientedIncMatrix_mulVec`,
  `SimpleGraph.exists_orientedIncMatrix_mulVec_eq_and_sum_abs_le`,
  `SimpleGraph.Connected.beckmannFlowDist_eq_graphTransportDist`.
- **Lazy weighted random walk measure**: `SimpleGraph.lazyWalkMeasure`,
  `SimpleGraph.lazyWalkMeasure_def`, `SimpleGraph.lazyWalkMeasure_self`,
  `SimpleGraph.lazyWalkMeasure_of_adj`, `SimpleGraph.lazyWalkMeasure_of_not_adj_of_ne`,
  `SimpleGraph.isWeightVec_lazyWalkMeasure`.
- **Curvature definitions**: `SimpleGraph.ollivierRicciWeighted`,
  `SimpleGraph.ollivierRicciWeighted_def`, `SimpleGraph.ollivierRicciWeighted_comm`,
  `SimpleGraph.ollivierRicciWeighted_of_adj`, `SimpleGraph.linLuYauWeighted`,
  `SimpleGraph.linLuYauWeighted_def`, `SimpleGraph.linLuYauWeighted_comm`,
  `SimpleGraph.steinerbergerCurvature`, `SimpleGraph.steinerbergerCurvature_def`,
  `SimpleGraph.IsUnit.steinerbergerCurvature_eq_of_mulVec_eq`,
  `SimpleGraph.weightedDistanceMatrix`, `SimpleGraph.weightedDistanceMatrix_def`,
  `SimpleGraph.weightedDistanceMatrix_apply`, `SimpleGraph.weightedDistanceMatrix_self`,
  `SimpleGraph.isSymm_weightedDistanceMatrix`, `SimpleGraph.weightedSteinerbergerCurvature`,
  `SimpleGraph.weightedSteinerbergerCurvature_def`,
  `SimpleGraph.IsUnit.weightedSteinerbergerCurvature_eq_of_mulVec_eq`.

## Source correspondence

Corresponds to `version_2_rev2.tex` (arXiv:2412.20661):
- Section 1 (leaf edges) and Section 2 (`\label{sec:notation}`): `weightedDeg`, `graphVolume`,
  `IsLeafEdge`, `OrientedEdge`, `orientedIncMatrix` (`\label{eq:defn-incidence}`),
  `beckmannFlowDist` and `Connected.beckmannFlowDist_eq_graphTransportDist`
  (`\label{eq:coupling-form}`, `\label{eq:flow-form}`).
- Subsection 2.1: `lazyWalkMeasure` (`\label{eq:lazy-rw-measure}`), `ollivierRicciWeighted`
  (`\label{defn:orc}`), `linLuYauWeighted` (`\label{defn:lly}`).
- Subsection 2.2 and Section 4: `steinerbergerCurvature` (`\label{defn:steiner}`,
  `\label{eq:steinerberger-defn}`), `weightedDistanceMatrix`, and
  `weightedSteinerbergerCurvature` (`\label{rmk:steinerberger-weights}`).

-/

@[expose] public section

open scoped Matrix
open SimpleGraph

namespace Papers.arxiv_2412_20661

/-! ### 1. Weighted Degrees, Volume, and Leaf Edges -/

section WeightedDegreeAndVolume

variable {V : Type*}

/-- The **weighted degree** of a vertex `i` in a finite graph `G` with edge weights `w`, defined as
the sum of `w i j` over all neighbors `j` of `i`. -/
noncomputable def weightedDeg (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (i : V) : ℝ := by
  classical
  exact ∑ j : V, if G.Adj i j then w i j else 0

/-- Definitional formula for `weightedDeg` with a decidable adjacency relation. -/
theorem weightedDeg_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (i : V) :
    weightedDeg G w i = ∑ j : V, if G.Adj i j then w i j else 0 := by
  classical
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

/-- The weighted degree of `i` equals the sum of `w i j` over `G.neighborFinset i`. -/
theorem weightedDeg_eq_sum_neighborFinset (G : SimpleGraph V) [Fintype V]
    (w : V → V → ℝ) (i : V) [Fintype (G.neighborSet i)] :
    weightedDeg G w i = ∑ j ∈ G.neighborFinset i, w i j := by
  classical
  rw [weightedDeg_def G, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp

/-- For unit edge weights, the weighted degree of `i` equals its combinatorial degree. -/
@[simp, grind =]
theorem weightedDeg_one_eq_degree (G : SimpleGraph V) [Fintype V] (i : V)
    [Fintype (G.neighborSet i)] :
    weightedDeg G (fun _ _ ↦ 1) i = (G.degree i : ℝ) := by
  rw [weightedDeg_eq_sum_neighborFinset G, Finset.sum_const, nsmul_eq_mul, mul_one,
    G.card_neighborFinset_eq_degree]

/-- The weighted degree of any vertex is nonnegative whenever all incident edge weights are
nonnegative. -/
theorem weightedDeg_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : ∀ ⦃i j : V⦄, G.Adj i j → 0 ≤ w i j) (i : V) :
    0 ≤ weightedDeg G w i := by
  classical
  rw [weightedDeg_def G]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs with h <;> [exact hw h; exact le_rfl]

/-- For a positive edge weight, each incident edge weight is bounded above by the weighted
degree. -/
theorem IsPosEdgeWeight.le_weightedDeg_of_adj {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {i j : V} (hij : G.Adj i j) :
    w i j ≤ weightedDeg G w i := by
  classical
  rw [weightedDeg_def G]
  have hterm : w i j = if G.Adj i j then w i j else 0 := (ite_eq_left hij).symm
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun k ↦ if G.Adj i k then w i k else 0)
    (fun k _ ↦ by split_ifs with h <;> [exact hw.nonneg h; exact le_rfl])
    (Finset.mem_univ j)

/-- For a positive edge weight, any vertex with an incident edge has strictly positive weighted
degree. -/
theorem IsPosEdgeWeight.weightedDeg_pos_of_adj {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {i j : V} (hij : G.Adj i j) :
    0 < weightedDeg G w i :=
  (hw.pos hij).trans_le (IsPosEdgeWeight.le_weightedDeg_of_adj hw hij)

/-- In a connected graph on a nontrivial finite vertex type with positive edge weights, every
vertex has strictly positive weighted degree. -/
theorem IsPosEdgeWeight.weightedDeg_pos_of_connected [Nontrivial V] {G : SimpleGraph V}
    [Fintype V] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hG : G.Connected) (i : V) :
    0 < weightedDeg G w i := by
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨p⟩ := hG.preconnected i j
  cases p with
  | nil => exact absurd rfl hji.symm
  | cons hadj _ => exact IsPosEdgeWeight.weightedDeg_pos_of_adj hw hadj

/-- The **volume** of a finite weighted graph `G`, defined as the sum of weighted degrees over all
vertices. -/
noncomputable def graphVolume (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  ∑ i : V, weightedDeg G w i

/-- Definitional equation for `graphVolume`. -/
theorem graphVolume_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    graphVolume G w = ∑ i : V, weightedDeg G w i := rfl

/-- For unit edge weights, the volume of a finite graph equals the sum of combinatorial vertex
degrees. -/
theorem graphVolume_one_eq_sum_degree (G : SimpleGraph V) [Fintype V] [G.LocallyFinite] :
    graphVolume G (fun _ _ ↦ 1) = ∑ i : V, (G.degree i : ℝ) := by
  rw [graphVolume_def]
  exact Finset.sum_congr rfl fun i _ ↦ weightedDeg_one_eq_degree G i

/-- For unit edge weights, the volume of a finite graph equals twice its number of edges. -/
theorem graphVolume_one_eq_two_mul_card_edgeFinset (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] [G.LocallyFinite] :
    graphVolume G (fun _ _ ↦ 1) = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  rw [graphVolume_one_eq_sum_degree G]
  have hdeg : ∑ i : V, G.degree i = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  exact_mod_cast hdeg

/-- For a positive symmetric edge weight on a finite graph, the graph volume equals twice the sum
of edge weights over `G.edgeFinset`. -/
theorem IsPosEdgeWeight.graphVolume_eq_two_mul_sum_edgeFinset {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    graphVolume G w = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨w, hw.symm⟩ e := by
  classical
  have hvol : graphVolume G w =
      ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2), w p.1 p.2 := by
    rw [graphVolume_def]
    simp_rw [weightedDeg_def G]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hvol, Finset.mul_sum]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
      s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact (G.mem_edgeFinset).mpr hp.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := (G.mem_edgeFinset).mp he
    have hne : a ≠ b := G.ne_of_adj hab
    have hfib : ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2)).filter
        (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h ↦ h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1), Sym2.lift_mk,
      hw.symm b a, two_mul]

/-- The unweighted volume of a finite tree `T` on `V` is `2 * (Fintype.card V - 1)`. -/
theorem IsTree.graphVolume_one_eq {T : SimpleGraph V} [Fintype V] (hT : T.IsTree) :
    graphVolume T (fun _ _ ↦ 1) = 2 * ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [graphVolume_one_eq_two_mul_card_edgeFinset T]
  have hcard : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hcardR : (T.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hcard
  linarith

/-- In a connected graph on a nontrivial finite vertex type with positive edge weights, the graph
volume is strictly positive. -/
theorem IsPosEdgeWeight.graphVolume_pos_of_connected [Nontrivial V] {G : SimpleGraph V}
    [Fintype V] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hG : G.Connected) :
    0 < graphVolume G w := by
  rw [graphVolume_def]
  exact Finset.sum_pos (fun i _ ↦ IsPosEdgeWeight.weightedDeg_pos_of_connected hw hG i)
    Finset.univ_nonempty

/-- An edge `{i, j}` of `G` is a **leaf edge** if `i` and `j` are adjacent and at least one of
them is a leaf (`SimpleGraph.IsLeaf`). -/
def IsLeafEdge (G : SimpleGraph V) (i j : V) : Prop :=
  G.Adj i j ∧ (G.IsLeaf i ∨ G.IsLeaf j)

/-- Definitional equation for `IsLeafEdge`. -/
theorem isLeafEdge_def (G : SimpleGraph V) (i j : V) :
    IsLeafEdge G i j = (G.Adj i j ∧ (G.IsLeaf i ∨ G.IsLeaf j)) := rfl

/-- Characterization of `IsLeafEdge`. -/
@[simp, grind =]
theorem isLeafEdge_iff {G : SimpleGraph V} {i j : V} :
    IsLeafEdge G i j ↔ G.Adj i j ∧ (G.IsLeaf i ∨ G.IsLeaf j) := Iff.rfl

/-- Symmetry of `IsLeafEdge` in its endpoints. -/
theorem isLeafEdge_comm {G : SimpleGraph V} {i j : V} :
    IsLeafEdge G i j ↔ IsLeafEdge G j i := by
  simp only [isLeafEdge_iff, adj_comm, or_comm]

/-- In a finite connected graph with at least `2` vertices, every non-leaf vertex has degree at
least `2`. -/
theorem Connected.two_le_degree_of_not_isLeaf {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {i : V} [Fintype (G.neighborSet i)]
    (hi : ¬ G.IsLeaf i) : 2 ≤ G.degree i := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact isNonLeaf_iff_two_le_degree.mp ((isNonLeaf_iff_not_isLeaf hG).mpr hi)

/-- In a connected graph, both endpoints of a non-leaf edge have degree at least `2`. -/
theorem Connected.two_le_degree_of_adj_of_not_isLeafEdge {G : SimpleGraph V}
    (hG : G.Connected) {i j : V} [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)]
    (hij : G.Adj i j) (hnot : ¬ IsLeafEdge G i j) :
    2 ≤ G.degree i ∧ 2 ≤ G.degree j := by
  have : Nontrivial V := ⟨⟨i, j, G.ne_of_adj hij⟩⟩
  refine ⟨isNonLeaf_iff_two_le_degree.mp ?_, isNonLeaf_iff_two_le_degree.mp ?_⟩
  · exact (isNonLeaf_iff_not_isLeaf hG).mpr fun hi ↦ hnot ⟨hij, Or.inl hi⟩
  · exact (isNonLeaf_iff_not_isLeaf hG).mpr fun hj ↦ hnot ⟨hij, Or.inr hj⟩

/-- In a finite connected graph with at least `3` vertices, the neighbor of a leaf has degree at
least `2`. -/
theorem Connected.two_le_degree_of_adj_of_isLeaf {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) {i j : V} [Fintype (G.neighborSet j)]
    (hij : G.Adj i j) (hi : G.IsLeaf i) : 2 ≤ G.degree j := by
  have hcard' : 3 ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  exact isNonLeaf_iff_two_le_degree.mp (hG.isNonLeaf_of_adj_isLeaf hcard' hij.symm hi)

end WeightedDegreeAndVolume

/-! ### 2. Index-Oriented Edges and Oriented Incidence Matrix -/

section OrientedIncidence

variable {V : Type*}

/-- The subtype of **index-oriented edges** `{(i, j) : V × V | G.Adj i j ∧ i < j}` of a simple
graph `G` on a linearly ordered vertex set `V`. -/
abbrev OrientedEdge (G : SimpleGraph V) [LinearOrder V] : Type _ :=
  { e : V × V // G.Adj e.1 e.2 ∧ e.1 < e.2 }

/-- Finiteness instance on `OrientedEdge G` when `V` is finite. -/
noncomputable instance instFintypeOrientedEdge [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    Fintype (OrientedEdge G) :=
  Fintype.ofFinite (OrientedEdge G)

/-- Canonical equivalence between the index-oriented edges `OrientedEdge G` and the undirected
edge set `G.edgeSet`. -/
def orientedEdgeEquivEdgeSet [LinearOrder V] (G : SimpleGraph V) : OrientedEdge G ≃ G.edgeSet where
  toFun e := ⟨s(e.1.1, e.1.2), e.2.1⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun a b ↦ (min a b, max a b), fun a b ↦ by simp [min_comm, max_comm]⟩ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        have hne : a ≠ b := G.ne_of_adj hab
        rw [Sym2.lift_mk]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using ⟨hab, hlt⟩
        · simpa [min_eq_right hlt.le, max_eq_left hlt.le] using ⟨hab.symm, hlt⟩⟩
  left_inv e := by
    rcases e with ⟨⟨i, j⟩, hij, hlt⟩
    apply Subtype.ext
    simp [min_eq_left hlt.le, max_eq_right hlt.le]
  right_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only
      rw [Sym2.lift_mk]
      rcases le_total a b with hle | hle
      · simp [min_eq_left hle, max_eq_right hle]
      · simp [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]

/-- Evaluation of `orientedEdgeEquivEdgeSet` on an oriented edge. -/
@[simp, grind =]
theorem orientedEdgeEquivEdgeSet_apply [LinearOrder V] (G : SimpleGraph V) (e : OrientedEdge G) :
    (orientedEdgeEquivEdgeSet G e).1 = s(e.1.1, e.1.2) := rfl

/-- The number of index-oriented edges equals `G.edgeFinset.card`. -/
theorem card_orientedEdge_eq_card_edgeFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Fintype.card (OrientedEdge G) = G.edgeFinset.card := by
  rw [Fintype.card_congr (orientedEdgeEquivEdgeSet G), ← Set.toFinset_card G.edgeSet]
  rfl

/-- The **node-edge oriented incidence matrix** `B : Matrix V (OrientedEdge G) ℝ` of a simple graph
`G`, with entry `1` at `(i, (i, j))`, `-1` at `(j, (i, j))`, and `0` otherwise. -/
def orientedIncMatrix (G : SimpleGraph V) [LinearOrder V] : Matrix V (OrientedEdge G) ℝ :=
  Matrix.of fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0

/-- Definitional equation for `orientedIncMatrix`. -/
theorem orientedIncMatrix_def (G : SimpleGraph V) [LinearOrder V] :
    orientedIncMatrix G =
      Matrix.of fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0 := rfl

/-- Entrywise evaluation of `orientedIncMatrix`. -/
@[simp, grind =]
theorem orientedIncMatrix_apply (G : SimpleGraph V) [LinearOrder V] (i : V)
    (e : OrientedEdge G) :
    orientedIncMatrix G i e = if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0 := rfl

/-- Divergence formula for `orientedIncMatrix G *ᵥ J`: the `i`-th entry equals the outgoing flow
sum minus the incoming flow sum at vertex `i`. -/
theorem orientedIncMatrix_mulVec_apply [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (J : OrientedEdge G → ℝ) (i : V) :
    (orientedIncMatrix G *ᵥ J) i =
      (∑ e ∈ Finset.univ.filter (fun e : OrientedEdge G ↦ e.1.1 = i), J e) -
        ∑ e ∈ Finset.univ.filter (fun e : OrientedEdge G ↦ e.1.2 = i), J e := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : e.1.1 ≠ e.1.2 := e.2.2.ne
  rw [orientedIncMatrix_apply]
  by_cases h1 : i = e.1.1
  · subst h1
    simp [hne.symm]
  · by_cases h2 : i = e.1.2
    · subst h2
      simp [hne, hne.symm]
    · simp [h1, h2, eq_comm]

/-- Every vector in the range of `orientedIncMatrix G` sums to `0` over all vertices. -/
theorem sum_orientedIncMatrix_mulVec [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (J : OrientedEdge G → ℝ) :
    ∑ i : V, (orientedIncMatrix G *ᵥ J) i = 0 := by
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : e.1.1 ≠ e.1.2 := e.2.2.ne
  have hcol : ∑ i : V, orientedIncMatrix G i e * J e =
      (∑ i : V, orientedIncMatrix G i e) * J e := (Finset.sum_mul _ _ _).symm
  rw [hcol]
  have hsum : ∑ i : V, orientedIncMatrix G i e = 0 := by
    have hterm : ∀ i : V, orientedIncMatrix G i e =
        (if i = e.1.1 then (1 : ℝ) else 0) + (if i = e.1.2 then (-1 : ℝ) else 0) := fun i ↦ by
      rw [orientedIncMatrix_apply]
      by_cases h1 : i = e.1.1
      · subst h1; simp [hne]
      · by_cases h2 : i = e.1.2
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  rw [hsum, zero_mul]

/-- Discrete integration by parts: the inner product of `f` with `orientedIncMatrix G *ᵥ J` equals
the edge sum of `(f e.1.1 - f e.1.2) * J e`. -/
theorem dotProduct_orientedIncMatrix_mulVec [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (f : V → ℝ) (J : OrientedEdge G → ℝ) :
    ∑ i : V, f i * (orientedIncMatrix G *ᵥ J) i =
      ∑ e : OrientedEdge G, (f e.1.1 - f e.1.2) * J e := by
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne : e.1.1 ≠ e.1.2 := e.2.2.ne
  have hterm : ∀ i : V, f i * (orientedIncMatrix G i e * J e) =
      (if i = e.1.1 then f i * J e else 0) - (if i = e.1.2 then f i * J e else 0) := fun i ↦ by
    rw [orientedIncMatrix_apply]
    by_cases h1 : i = e.1.1
    · subst h1; simp [hne]
    · by_cases h2 : i = e.1.2
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp [sub_mul]

/-- Discrete gradient formula: `((orientedIncMatrix G)ᵀ *ᵥ f) e = f e.1.1 - f e.1.2`. -/
@[simp, grind =]
theorem orientedIncMatrix_transpose_mulVec_apply [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (f : V → ℝ) (e : OrientedEdge G) :
    ((orientedIncMatrix G)ᵀ *ᵥ f) e = f e.1.1 - f e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := e.2.2.ne
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : V, (orientedIncMatrix G)ᵀ e i * f i =
      (if i = e.1.1 then f i else 0) - (if i = e.1.2 then f i else 0) := fun i ↦ by
    rw [Matrix.transpose_apply, orientedIncMatrix_apply]
    by_cases h1 : i = e.1.1
    · subst h1; simp [hne]
    · by_cases h2 : i = e.1.2
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp

/-- On a connected finite graph, the kernel of `(orientedIncMatrix G)ᵀ` consists precisely of the
constant functions on `V`. -/
theorem Connected.orientedIncMatrix_transpose_mulVec_eq_zero_iff [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (f : V → ℝ) :
    (orientedIncMatrix G)ᵀ *ᵥ f = 0 ↔ ∀ u v : V, f u = f v := by
  constructor
  · intro hzero
    have hadj : ∀ a b : V, G.Adj a b → f a = f b := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have h := congrFun hzero ⟨(a, b), hab, hlt⟩
        rw [orientedIncMatrix_transpose_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h
        exact h
      · exact absurd hab (G.loopless.irrefl a)
      · have h := congrFun hzero ⟨(b, a), hab.symm, hgt⟩
        rw [orientedIncMatrix_transpose_mulVec_apply, Pi.zero_apply, sub_eq_zero] at h
        exact h.symm
    intro u v
    obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  · intro hconst
    ext e
    rw [orientedIncMatrix_transpose_mulVec_apply, Pi.zero_apply, hconst e.1.1 e.1.2, sub_self]

end OrientedIncidence

/-! ### 3. Beckmann Minimum-Cost Flow Formulation -/

section BeckmannFlow

variable {V : Type*}

/-- The **Beckmann minimum-cost flow distance** between `μ, ν : V → ℝ` on a finite linearly ordered
graph `G`, defined as the infimum of `∑ e, |J e|` over all edge flows `J` satisfying
`orientedIncMatrix G *ᵥ J = μ - ν`. -/
noncomputable def beckmannFlowDist (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    (μ ν : V → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ J : OrientedEdge G → ℝ, orientedIncMatrix G *ᵥ J = μ - ν ∧
    r = ∑ e : OrientedEdge G, |J e| }

/-- Definitional equation for `beckmannFlowDist`. -/
theorem beckmannFlowDist_def (G : SimpleGraph V) [Fintype V] [LinearOrder V] (μ ν : V → ℝ) :
    beckmannFlowDist G μ ν =
      sInf { r : ℝ | ∃ J : OrientedEdge G → ℝ, orientedIncMatrix G *ᵥ J = μ - ν ∧
        r = ∑ e : OrientedEdge G, |J e| } := rfl

/-- Any feasible edge flow `J` with `orientedIncMatrix G *ᵥ J = μ - ν` on a connected finite graph
has total `ℓ₁`-cost at least the shortest-path 1-Wasserstein distance `G.graphTransportDist μ ν`. -/
theorem graphTransportDist_le_sum_abs_of_orientedIncMatrix_mulVec [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν)
    {J : OrientedEdge G → ℝ} (hJ : orientedIncMatrix G *ᵥ J = μ - ν) :
    G.graphTransportDist μ ν ≤ ∑ e : OrientedEdge G, |J e| := by
  obtain ⟨f, hf_lip, hf_eq⟩ := G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hG hμ hν
  rw [← hf_eq]
  have hsub : ∑ x : V, f x * (μ x - ν x) = ∑ x : V, f x * (orientedIncMatrix G *ᵥ J) x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [congrFun hJ x, Pi.sub_apply]
  rw [hsub, dotProduct_orientedIncMatrix_mulVec G f J]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  calc (f e.1.1 - f e.1.2) * J e
      ≤ |(f e.1.1 - f e.1.2) * J e| := le_abs_self _
    _ = |f e.1.1 - f e.1.2| * |J e| := abs_mul _ _
    _ ≤ 1 * |J e| := mul_le_mul_of_nonneg_right (hf_lip e.1.1 e.1.2 e.2.1) (abs_nonneg _)
    _ = |J e| := one_mul _

private def edgeUnitFlow [LinearOrder V] {G : SimpleGraph V} {a b : V} (_ : G.Adj a b)
    (e : OrientedEdge G) : ℝ :=
  if e.1 = (a, b) then 1 else if e.1 = (b, a) then -1 else 0

private lemma orientedIncMatrix_mulVec_edgeUnitFlow [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) (x : V) :
    (orientedIncMatrix G *ᵥ edgeUnitFlow hab) x =
      (if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0) := by
  have hne : a ≠ b := G.ne_of_adj hab
  rw [Matrix.mulVec, dotProduct]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let e₀ : OrientedEdge G := ⟨(a, b), hab, hlt⟩
    rw [Finset.sum_eq_single e₀]
    · simp only [e₀, orientedIncMatrix_apply, edgeUnitFlow, ↓reduceIte, mul_one]
      by_cases hxa : x = a
      · subst hxa; simp [hne]
      · by_cases hxb : x = b
        · subst hxb; simp [hne.symm]
        · simp [hxa, hxb]
    · intro e _ he
      have h1 : e.1 ≠ (a, b) := fun h ↦ he (Subtype.ext h)
      have h2 : e.1 ≠ (b, a) := by
        intro h
        have hlt' := e.2.2
        rw [h] at hlt'
        exact not_lt_of_gt hlt hlt'
      simp [edgeUnitFlow, h1, h2]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  · let e₀ : OrientedEdge G := ⟨(b, a), hab.symm, hlt⟩
    rw [Finset.sum_eq_single e₀]
    · have hba : (b, a) ≠ (a, b) := fun h ↦ hne (Prod.mk.inj h).1.symm
      simp only [e₀, orientedIncMatrix_apply, edgeUnitFlow, hba, ↓reduceIte, mul_neg, mul_one]
      by_cases hxb : x = b
      · subst hxb; simp [hne.symm]
      · by_cases hxa : x = a
        · subst hxa; simp [hne]
        · simp [hxa, hxb]
    · intro e _ he
      have h2 : e.1 ≠ (b, a) := fun h ↦ he (Subtype.ext h)
      have h1 : e.1 ≠ (a, b) := by
        intro h
        have hlt' := e.2.2
        rw [h] at hlt'
        exact not_lt_of_gt hlt hlt'
      simp [edgeUnitFlow, h1, h2]
    · intro h; exact absurd (Finset.mem_univ e₀) h

private lemma sum_abs_edgeUnitFlow [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) :
    ∑ e : OrientedEdge G, |edgeUnitFlow hab e| = 1 := by
  have hne : a ≠ b := G.ne_of_adj hab
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let e₀ : OrientedEdge G := ⟨(a, b), hab, hlt⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, edgeUnitFlow]
    · intro e _ he
      have h1 : e.1 ≠ (a, b) := fun h ↦ he (Subtype.ext h)
      have h2 : e.1 ≠ (b, a) := by
        intro h; have hlt' := e.2.2; rw [h] at hlt'; exact not_lt_of_gt hlt hlt'
      simp [edgeUnitFlow, h1, h2]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  · let e₀ : OrientedEdge G := ⟨(b, a), hab.symm, hlt⟩
    rw [Finset.sum_eq_single e₀]
    · have hba : (b, a) ≠ (a, b) := fun h ↦ hne (Prod.mk.inj h).1.symm
      simp [e₀, edgeUnitFlow, hba]
    · intro e _ he
      have h2 : e.1 ≠ (b, a) := fun h ↦ he (Subtype.ext h)
      have h1 : e.1 ≠ (a, b) := by
        intro h; have hlt' := e.2.2; rw [h] at hlt'; exact not_lt_of_gt hlt hlt'
      simp [edgeUnitFlow, h1, h2]
    · intro h; exact absurd (Finset.mem_univ e₀) h

private def walkUnitFlow [LinearOrder V] {G : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → OrientedEdge G → ℝ
  | _, _, .nil => 0
  | _, _, .cons hab q => edgeUnitFlow hab + walkUnitFlow q

private lemma orientedIncMatrix_mulVec_walkUnitFlow [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x : V) :
    (orientedIncMatrix G *ᵥ walkUnitFlow p) x =
      (if x = u then (1 : ℝ) else 0) - (if x = v then 1 else 0) := by
  induction p with
  | nil => simp [walkUnitFlow]
  | cons hab q ih =>
    simp only [walkUnitFlow, Matrix.mulVec_add, Pi.add_apply,
      orientedIncMatrix_mulVec_edgeUnitFlow hab x, ih]
    ring

private lemma sum_abs_walkUnitFlow_le [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∑ e : OrientedEdge G, |walkUnitFlow p e| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [walkUnitFlow]
  | cons hab q ih =>
    calc ∑ e : OrientedEdge G, |walkUnitFlow (Walk.cons hab q) e|
        ≤ ∑ e : OrientedEdge G, (|edgeUnitFlow hab e| + |walkUnitFlow q e|) :=
          Finset.sum_le_sum fun e _ ↦ abs_add_le _ _
      _ = (∑ e : OrientedEdge G, |edgeUnitFlow hab e|) +
            ∑ e : OrientedEdge G, |walkUnitFlow q e| := Finset.sum_add_distrib
      _ ≤ 1 + (q.length : ℝ) := by rw [sum_abs_edgeUnitFlow hab]; linarith
      _ = ((Walk.cons hab q).length : ℝ) := by simp [add_comm]

/-- On a connected finite graph, routing an optimal discrete coupling between weight vectors `μ`
and `ν` along shortest paths yields a feasible flow `J` with `orientedIncMatrix G *ᵥ J = μ - ν`
and `∑ e, |J e| ≤ G.graphTransportDist μ ν`. -/
theorem exists_orientedIncMatrix_mulVec_eq_and_sum_abs_le [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    ∃ J : OrientedEdge G → ℝ, orientedIncMatrix G *ᵥ J = μ - ν ∧
      ∑ e : OrientedEdge G, |J e| ≤ G.graphTransportDist μ ν := by
  obtain ⟨P, hP, hPeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq hμ hν
  let p : ∀ u v : V, G.Walk u v := fun u v ↦ (hG.exists_walk_length_eq_dist u v).choose
  have hp_len : ∀ u v : V, (p u v).length = G.dist u v :=
    fun u v ↦ (hG.exists_walk_length_eq_dist u v).choose_spec
  let J : OrientedEdge G → ℝ := fun e ↦ ∑ u : V, ∑ v : V, P u v * walkUnitFlow (p u v) e
  refine ⟨J, ?_, ?_⟩
  · ext x
    have hmul : (orientedIncMatrix G *ᵥ J) x =
        ∑ u : V, ∑ v : V, P u v * (orientedIncMatrix G *ᵥ walkUnitFlow (p u v)) x := by
      simp only [J, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hmul]
    simp_rw [orientedIncMatrix_mulVec_walkUnitFlow, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ u : V, ∑ v : V, P u v * (if x = u then (1 : ℝ) else 0) = μ x := by
      calc ∑ u : V, ∑ v : V, P u v * (if x = u then (1 : ℝ) else 0)
          = ∑ u : V, if x = u then ∑ v : V, P u v else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ v : V, P x v := by simp
        _ = μ x := hP.sum_snd x
    have h2 : ∑ u : V, ∑ v : V, P u v * (if x = v then (1 : ℝ) else 0) = ν x := by
      calc ∑ u : V, ∑ v : V, P u v * (if x = v then (1 : ℝ) else 0)
          = ∑ u : V, P u x := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp
        _ = ν x := hP.sum_fst x
    rw [h1, h2, Pi.sub_apply]
  · rw [← hPeq]
    calc ∑ e : OrientedEdge G, |J e|
        ≤ ∑ e : OrientedEdge G, ∑ u : V, ∑ v : V, |P u v * walkUnitFlow (p u v) e| := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e : OrientedEdge G, ∑ u : V, ∑ v : V, P u v * |walkUnitFlow (p u v) e| := by
          refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun v _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP.nonneg u v)]
      _ = ∑ u : V, ∑ v : V, P u v * ∑ e : OrientedEdge G, |walkUnitFlow (p u v) e| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : V, ∑ v : V, P u v * ((p u v).length : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (sum_abs_walkUnitFlow_le (p u v)) (hP.nonneg u v)
      _ = ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * P u v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hp_len u v, mul_comm]

/-- **Beckmann–Wasserstein equivalence**: on any finite connected graph with a linear order on its
vertices, the Beckmann minimum-cost flow distance equals the shortest-path 1-Wasserstein distance
between any two weight vectors `μ` and `ν`. -/
theorem Connected.beckmannFlowDist_eq_graphTransportDist [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) {μ ν : V → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) (hν : MeasureTheory.IsWeightVec ν) :
    beckmannFlowDist G μ ν = G.graphTransportDist μ ν := by
  obtain ⟨J₀, hJ₀, hle₀⟩ := exists_orientedIncMatrix_mulVec_eq_and_sum_abs_le hG hμ hν
  rw [beckmannFlowDist_def]
  have hbdd : BddBelow { r : ℝ | ∃ J : OrientedEdge G → ℝ, orientedIncMatrix G *ᵥ J = μ - ν ∧
      r = ∑ e : OrientedEdge G, |J e| } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨J, _, rfl⟩
    exact Finset.sum_nonneg fun e _ ↦ abs_nonneg (J e)
  refine le_antisymm ?_ ?_
  · exact (csInf_le hbdd ⟨J₀, hJ₀, rfl⟩).trans hle₀
  · refine le_csInf ⟨∑ e, |J₀ e|, J₀, hJ₀, rfl⟩ ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact graphTransportDist_le_sum_abs_of_orientedIncMatrix_mulVec hG hμ hν hJ

end BeckmannFlow

/-! ### 4. Lazy Weighted Random Walk Measure -/

section LazyWalkMeasure

variable {V : Type*}

/-- The **`α`-lazy weighted random walk transition measure** `m_i^{(α)}` starting at vertex `i` in
a finite graph `G` with edge weights `w`, assigning mass `α` at `i` and
`(1 - α) * w i x / weightedDeg G w i` at each neighbor `x` of `i`. -/
noncomputable def lazyWalkMeasure (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (α : ℝ)
    (i x : V) : ℝ := by
  classical
  exact if x = i then α else if G.Adj i x then (1 - α) * w i x / weightedDeg G w i else 0

/-- Definitional formula for `lazyWalkMeasure` with decidable equality and adjacency. -/
theorem lazyWalkMeasure_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (w : V → V → ℝ) (α : ℝ) (i x : V) :
    lazyWalkMeasure G w α i x =
      if x = i then α else if G.Adj i x then (1 - α) * w i x / weightedDeg G w i else 0 := by
  classical
  by_cases hxi : x = i
  · simp [lazyWalkMeasure, hxi]
  · by_cases hadj : G.Adj i x <;> simp [lazyWalkMeasure, hxi, hadj]

/-- The `α`-lazy random walk measure at its base vertex `i` evaluates to `α`. -/
@[simp, grind =]
theorem lazyWalkMeasure_self (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (α : ℝ) (i : V) :
    lazyWalkMeasure G w α i i = α := by
  classical
  simp [lazyWalkMeasure_def G]

/-- Evaluation of the `α`-lazy random walk measure at a neighbor `x` of `i`. -/
theorem lazyWalkMeasure_of_adj {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ) (α : ℝ)
    {i x : V} (hix : G.Adj i x) :
    lazyWalkMeasure G w α i x = (1 - α) * w i x / weightedDeg G w i := by
  classical
  have hne : x ≠ i := (G.ne_of_adj hix).symm
  simp [lazyWalkMeasure_def G, hne, hix]

/-- The `α`-lazy random walk measure vanishes at vertices distinct from and non-adjacent to `i`. -/
theorem lazyWalkMeasure_of_not_adj_of_ne {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ) (α : ℝ)
    {i x : V} (hxi : x ≠ i) (hix : ¬ G.Adj i x) :
    lazyWalkMeasure G w α i x = 0 := by
  classical
  simp [lazyWalkMeasure_def G, hxi, hix]

/-- For a positive edge weight, `α ∈ [0, 1]`, and a vertex `i` of strictly positive weighted
degree, `lazyWalkMeasure G w α i` is a probability weight vector. -/
theorem isWeightVec_lazyWalkMeasure {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i : V}
    (hd : 0 < weightedDeg G w i) :
    MeasureTheory.IsWeightVec (lazyWalkMeasure G w α i) := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hxi : x = i
    · subst hxi; simpa using hα0
    · by_cases hix : G.Adj i x
      · rw [lazyWalkMeasure_of_adj w α hix]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (hw.nonneg hix)) hd.le
      · rw [lazyWalkMeasure_of_not_adj_of_ne w α hxi hix]
  · have hsplit : ∀ x : V, lazyWalkMeasure G w α i x =
        (if x = i then α else 0) +
          (if G.Adj i x then w i x else 0) * ((1 - α) / weightedDeg G w i) := fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; simp
      · by_cases hix : G.Adj i x
        · rw [lazyWalkMeasure_of_adj w α hix, ite_eq_right hxi, ite_eq_left hix, zero_add]
          ring
        · rw [lazyWalkMeasure_of_not_adj_of_ne w α hxi hix, ite_eq_right hxi, ite_eq_right hix]
          ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← weightedDeg_def G]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hd.ne']
    ring

end LazyWalkMeasure

/-! ### 5. Ollivier–Ricci, Lin–Lu–Yau, and Steinerberger Curvatures -/

section Curvatures

variable {V : Type*}

/-- The **`α`-lazy weighted Ollivier–Ricci curvature** between vertices `i` and `j` of a finite
graph `G` with edge weights `w`, defined as
`1 - G.graphTransportDist (lazyWalkMeasure G w α i) (lazyWalkMeasure G w α j) / G.dist i j`. -/
noncomputable def ollivierRicciWeighted (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (α : ℝ) (i j : V) : ℝ :=
  1 - G.graphTransportDist (lazyWalkMeasure G w α i) (lazyWalkMeasure G w α j) / (G.dist i j : ℝ)

/-- Definitional equation for `ollivierRicciWeighted`. -/
theorem ollivierRicciWeighted_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (α : ℝ) (i j : V) :
    ollivierRicciWeighted G w α i j =
      1 - G.graphTransportDist (lazyWalkMeasure G w α i) (lazyWalkMeasure G w α j) /
        (G.dist i j : ℝ) := rfl

/-- Symmetry of `ollivierRicciWeighted` in `i` and `j`. -/
theorem ollivierRicciWeighted_comm (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (α : ℝ) (i j : V) :
    ollivierRicciWeighted G w α i j = ollivierRicciWeighted G w α j i := by
  simp only [ollivierRicciWeighted_def, G.graphTransportDist_comm, G.dist_comm]

/-- For adjacent vertices `i` and `j`, the weighted Ollivier–Ricci curvature simplifies to
`1 - G.graphTransportDist (lazyWalkMeasure G w α i) (lazyWalkMeasure G w α j)`. -/
theorem ollivierRicciWeighted_of_adj {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ) (α : ℝ)
    {i j : V} (hij : G.Adj i j) :
    ollivierRicciWeighted G w α i j =
      1 - G.graphTransportDist (lazyWalkMeasure G w α i) (lazyWalkMeasure G w α j) := by
  rw [ollivierRicciWeighted_def, SimpleGraph.dist_eq_one_iff_adj.mpr hij, Nat.cast_one, div_one]

/-- The **weighted Lin–Lu–Yau curvature** between vertices `i` and `j` of a finite graph `G` with
edge weights `w`, defined as the left limit of `ollivierRicciWeighted G w α i j / (1 - α)` as
`α → 1⁻`. -/
noncomputable def linLuYauWeighted (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ)
    (i j : V) : ℝ :=
  Filter.limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
    (fun α ↦ ollivierRicciWeighted G w α i j / (1 - α))

/-- Definitional equation for `linLuYauWeighted`. -/
theorem linLuYauWeighted_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (i j : V) :
    linLuYauWeighted G w i j =
      Filter.limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (fun α ↦ ollivierRicciWeighted G w α i j / (1 - α)) := rfl

/-- Symmetry of `linLuYauWeighted` in `i` and `j`. -/
theorem linLuYauWeighted_comm (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (i j : V) :
    linLuYauWeighted G w i j = linLuYauWeighted G w j i := by
  simp only [linLuYauWeighted_def, ollivierRicciWeighted_comm]

/-- The **Steinerberger curvature** vector `κˢ = D⁺ (n 1)` of a finite simple graph `G`, where `D`
is the shortest-path distance matrix `G.distanceMatrix ℝ` and `D⁺` is its Moore–Penrose
pseudoinverse. -/
noncomputable def steinerbergerCurvature (G : SimpleGraph V) [Fintype V] : V → ℝ :=
  (G.distanceMatrix ℝ).pinv *ᵥ fun _ ↦ (Fintype.card V : ℝ)

/-- Definitional equation for `steinerbergerCurvature`. -/
theorem steinerbergerCurvature_def (G : SimpleGraph V) [Fintype V] :
    steinerbergerCurvature G = (G.distanceMatrix ℝ).pinv *ᵥ fun _ ↦ (Fintype.card V : ℝ) := rfl

/-- When the distance matrix `G.distanceMatrix ℝ` is invertible, any solution `κ` to
`G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ Fintype.card V` equals `steinerbergerCurvature G`. -/
theorem IsUnit.steinerbergerCurvature_eq_of_mulVec_eq {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] (hD : IsUnit (G.distanceMatrix ℝ)) {κ : V → ℝ}
    (hκ : G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ)) :
    steinerbergerCurvature G = κ := by
  rw [steinerbergerCurvature_def, Matrix.IsUnit.pinv_eq_inv hD, ← hκ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]

/-- The **weighted shortest-path distance matrix** of a simple graph `G` with edge weights `w`,
whose `(i, j)`-entry is `G.weightedDist w i j`. -/
noncomputable def weightedDistanceMatrix (G : SimpleGraph V) (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ G.weightedDist w i j

/-- Definitional equation for `weightedDistanceMatrix`. -/
theorem weightedDistanceMatrix_def (G : SimpleGraph V) (w : V → V → ℝ) :
    weightedDistanceMatrix G w = Matrix.of fun i j ↦ G.weightedDist w i j := rfl

/-- Entrywise evaluation of `weightedDistanceMatrix`. -/
@[simp, grind =]
theorem weightedDistanceMatrix_apply (G : SimpleGraph V) (w : V → V → ℝ) (i j : V) :
    weightedDistanceMatrix G w i j = G.weightedDist w i j := rfl

/-- For a positive edge weight, every diagonal entry of `weightedDistanceMatrix G w` is `0`. -/
theorem weightedDistanceMatrix_self {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (i : V) :
    weightedDistanceMatrix G w i i = 0 := by
  simp [weightedDist_self fun _ _ h ↦ hw.nonneg h]

/-- For a positive symmetric edge weight, `weightedDistanceMatrix G w` is symmetric. -/
theorem isSymm_weightedDistanceMatrix {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) :
    (weightedDistanceMatrix G w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedDistanceMatrix_apply, weightedDist_symm hw.symm]

/-- The **weighted Steinerberger curvature** vector `κˢ_w = D_w⁺ (n 1)` of a finite graph `G` with
edge weights `w`, where `D_w` is `weightedDistanceMatrix G w`. -/
noncomputable def weightedSteinerbergerCurvature (G : SimpleGraph V) [Fintype V]
    (w : V → V → ℝ) : V → ℝ :=
  (weightedDistanceMatrix G w).pinv *ᵥ fun _ ↦ (Fintype.card V : ℝ)

/-- Definitional equation for `weightedSteinerbergerCurvature`. -/
theorem weightedSteinerbergerCurvature_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    weightedSteinerbergerCurvature G w =
      (weightedDistanceMatrix G w).pinv *ᵥ fun _ ↦ (Fintype.card V : ℝ) := rfl

/-- When the weighted distance matrix `weightedDistanceMatrix G w` is invertible, any solution `κ`
to `weightedDistanceMatrix G w *ᵥ κ = fun _ ↦ Fintype.card V` equals
`weightedSteinerbergerCurvature G w`. -/
theorem IsUnit.weightedSteinerbergerCurvature_eq_of_mulVec_eq {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] {w : V → V → ℝ} (hD : IsUnit (weightedDistanceMatrix G w)) {κ : V → ℝ}
    (hκ : weightedDistanceMatrix G w *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ)) :
    weightedSteinerbergerCurvature G w = κ := by
  rw [weightedSteinerbergerCurvature_def, Matrix.IsUnit.pinv_eq_inv hD, ← hκ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD), Matrix.one_mulVec]

end Curvatures

end Papers.arxiv_2412_20661
