module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Optimization.Combinatorial.SteinerTree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hardware Connectivity Graphs, Cut Vertices, and Steiner Trees

This module formalizes the graph-theoretic preliminaries on NISQ hardware connectivity graphs,
cut vertices, Steiner trees, the 12-vertex grid example, and the empirical IBM fake backend
topologies and CNOT error rates, in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2405_19891.HardwareGraph`,
  `Papers.arxiv_2405_19891.HardwareGraph.IsValid`,
  `Papers.arxiv_2405_19891.HardwareGraph.HasBoundedPositiveWeights`:
  undirected edge-weighted hardware graphs, validity (connectivity, symmetric weights,
  nonnegative sub-unit error rates), and positive upper-bounded weight predicates.
- `Papers.arxiv_2405_19891.IsCutVertex`,
  `Papers.arxiv_2405_19891.IsNonCutVertex`,
  `Papers.arxiv_2405_19891.exists_isNonCutVertex_of_connected`:
  cut and non-cut vertices via vertex deletion, and existence of a non-cut vertex in any finite
  connected graph with at least two vertices (realized by a distance maximizer from a base
  vertex).
- `Papers.arxiv_2405_19891.SteinerNodes`,
  `Papers.arxiv_2405_19891.IsSteinerTreeSolution`,
  `Papers.arxiv_2405_19891.sym2Weight`,
  `Papers.arxiv_2405_19891.weightedSteinerCost`,
  `Papers.arxiv_2405_19891.weightedSteinerCost_unit`,
  `Papers.arxiv_2405_19891.weightedSteinerCost_eq_of_symm`,
  `Papers.arxiv_2405_19891.weightedSteinerCost_nonneg`:
  Steiner nodes, Steiner tree solutions, and weighted Steiner edge cost built on
  `SimpleGraph.IsSteinerTree` and `SimpleGraph.steinerEdgeCost`, together with rooted Steiner
  tree structural lemmas built on `SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.IsAncestor`,
  `SimpleGraph.IsTree.IsDescendant`, `SimpleGraph.IsTree.IsChild`, and
  `SimpleGraph.IsTree.treeParent`.
- `Papers.arxiv_2405_19891.grid12Graph`, `Papers.arxiv_2405_19891.grid12Terminals`,
  `Papers.arxiv_2405_19891.grid12Tree0`, `Papers.arxiv_2405_19891.grid12Tree1`,
  `Papers.arxiv_2405_19891.grid12Tree0_isSteinerTree`,
  `Papers.arxiv_2405_19891.grid12Tree1_isSteinerTree`,
  `Papers.arxiv_2405_19891.grid12Tree0_steinerNodes`,
  `Papers.arxiv_2405_19891.grid12Tree1_steinerNodes`,
  `Papers.arxiv_2405_19891.grid12Tree0_cost_eq_six`,
  `Papers.arxiv_2405_19891.grid12Tree1_cost_eq_six`,
  `Papers.arxiv_2405_19891.grid12Tree0_ne_grid12Tree1`:
  the 12-vertex `3 × 4` grid graph with terminal set `{2, 3, 7, 11}` and two distinct
  minimum-weight Steiner trees of cost `6`.
- `Papers.arxiv_2405_19891.ibmNairobi`, `Papers.arxiv_2405_19891.ibmGuadalupe`,
  `Papers.arxiv_2405_19891.ibmCairo`,
  `Papers.arxiv_2405_19891.ibmNairobi_isValid`,
  `Papers.arxiv_2405_19891.ibmGuadalupe_isValid`,
  `Papers.arxiv_2405_19891.ibmCairo_isValid`,
  `Papers.arxiv_2405_19891.ibmNairobi_weights_bounded`,
  `Papers.arxiv_2405_19891.ibmGuadalupe_weights_bounded`,
  `Papers.arxiv_2405_19891.ibmCairo_weights_bounded`,
  `Papers.arxiv_2405_19891.isTree_ibmNairobi`,
  `Papers.arxiv_2405_19891.not_isTree_ibmGuadalupe`,
  `Papers.arxiv_2405_19891.not_isTree_ibmCairo`,
  `Papers.arxiv_2405_19891.ibmNairobi_weight_0_1`,
  `Papers.arxiv_2405_19891.ibmGuadalupe_weight_10_12`,
  `Papers.arxiv_2405_19891.ibmCairo_weight_8_11`:
  IBM's fake Nairobi (`Fin 7`, tree), Guadalupe (`Fin 16`, contains a 12-cycle), and Cairo
  (`Fin 27`, contains a 12-cycle) backends with exact empirical CNOT error weights.

## Source correspondence

Corresponds to `arXiv:2405.19891v1`:
- `scripts/2-newprelim.tex` (`\label{subsubsec:steinertree}`, lines 385–591):
  - Undirected edge-weighted connected graphs, cut and non-cut vertices, trees, and subgraphs.
  - `\label{defn:steinerTree}`: `SteinerNodes`, `IsSteinerTreeSolution`, `weightedSteinerCost`.
  - `\label{fig:steiner}`: `grid12Graph`,
    `grid12Terminals`, `grid12Tree0`, `grid12Tree1`, and non-uniqueness of Steiner trees.
- `scripts/8-5-comp_v3.tex` (`\label{sec:backends}`, lines 1–113):
  - `\label{fig:Nairobi}`, `graphics/circuits/nairobi.tikz`, `\label{tab: noises nairobi}`:
    `ibmNairobi`.
  - `\label{fig:Guadalupe}`, `graphics/circuits/guadalupe.tikz`, `\label{tab: noises guadalupe}`:
    `ibmGuadalupe`.
  - `\label{fig:Cairo}`, `graphics/circuits/cairo.tikz`, `\label{tab:noises cairo}`:
    `ibmCairo` (noting that `\label{fig:Cairo}` has a typographical `|V_G| = 16` in its figure
    caption whereas `cairo.tikz`, and the benchmark captions use all
    27 qubits `0..26`).

## Formalization Notes

- In `\label{fig:Cairo}` (`arXiv:2405.19891v1`, `scripts/8-5-comp_v3.tex:110`), the caption prints
  `|V_G| = 16`, whereas `cairo.tikz`, and the benchmark captions in
  `scripts/8-5-comp_v3.tex:426,518` specify the 27-qubit Cairo topology `0..26`. See
  `erratum_fig_cairo_vertex_count`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

/-! ### 1. Hardware Connectivity Graphs -/

section HardwareGraph

/-- An undirected edge-weighted NISQ hardware connectivity graph on vertex type `V`, bundling a
simple connectivity graph `graph` and a pairwise coupling weight function `weight`. -/
@[ext]
structure HardwareGraph (V : Type*) where
  /-- Underlying undirected qubit connectivity graph. -/
  graph : SimpleGraph V
  /-- Symmetric pairwise CNOT gate error-rate weight function. -/
  weight : V → V → ℝ

variable {V : Type*}

/-- Validity predicate for a hardware graph `G`: `G.graph` is connected, `G.weight` is
symmetric, and every adjacent qubit pair has a nonnegative sub-unit error rate in `[0, 1)`. -/
def HardwareGraph.IsValid (G : HardwareGraph V) : Prop :=
  G.graph.Connected ∧
    (∀ u v, G.weight u v = G.weight v u) ∧
    (∀ u v, G.graph.Adj u v → 0 ≤ G.weight u v) ∧
    (∀ u v, G.graph.Adj u v → G.weight u v < 1)

/-- Definitional equality for `HardwareGraph.IsValid`. -/
lemma HardwareGraph.isValid_def (G : HardwareGraph V) :
    G.IsValid =
      (G.graph.Connected ∧
        (∀ u v, G.weight u v = G.weight v u) ∧
        (∀ u v, G.graph.Adj u v → 0 ≤ G.weight u v) ∧
        (∀ u v, G.graph.Adj u v → G.weight u v < 1)) := rfl

/-- Characterization of `HardwareGraph.IsValid`. -/
@[simp, grind =]
lemma HardwareGraph.isValid_iff {G : HardwareGraph V} :
    G.IsValid ↔
      G.graph.Connected ∧
        (∀ u v, G.weight u v = G.weight v u) ∧
        (∀ u v, G.graph.Adj u v → 0 ≤ G.weight u v) ∧
        (∀ u v, G.graph.Adj u v → G.weight u v < 1) := Iff.rfl

/-- A valid hardware graph has a connected underlying simple graph. -/
theorem HardwareGraph.IsValid.connected {G : HardwareGraph V} (h : G.IsValid) :
    G.graph.Connected := h.1

/-- A valid hardware graph has a symmetric weight function. -/
theorem HardwareGraph.IsValid.weight_symm {G : HardwareGraph V} (h : G.IsValid)
    (u v : V) : G.weight u v = G.weight v u := h.2.1 u v

/-- A valid hardware graph has nonnegative edge weights on adjacent pairs. -/
theorem HardwareGraph.IsValid.weight_nonneg {G : HardwareGraph V} (h : G.IsValid)
    {u v : V} (hadj : G.graph.Adj u v) : 0 ≤ G.weight u v := h.2.2.1 u v hadj

/-- A valid hardware graph has edge weights strictly below `1` on adjacent pairs. -/
theorem HardwareGraph.IsValid.weight_lt_one {G : HardwareGraph V} (h : G.IsValid)
    {u v : V} (hadj : G.graph.Adj u v) : G.weight u v < 1 := h.2.2.2 u v hadj

/-- Predicate asserting that every adjacent pair in `G` has strictly positive weight bounded above
by `B`. -/
def HardwareGraph.HasBoundedPositiveWeights (G : HardwareGraph V) (B : ℝ) : Prop :=
  ∀ u v, G.graph.Adj u v → 0 < G.weight u v ∧ G.weight u v ≤ B

/-- Definitional equality for `HardwareGraph.HasBoundedPositiveWeights`. -/
lemma HardwareGraph.hasBoundedPositiveWeights_def (G : HardwareGraph V) (B : ℝ) :
    G.HasBoundedPositiveWeights B =
      (∀ u v, G.graph.Adj u v → 0 < G.weight u v ∧ G.weight u v ≤ B) := rfl

/-- Characterization of `HardwareGraph.HasBoundedPositiveWeights`. -/
@[simp, grind =]
lemma HardwareGraph.hasBoundedPositiveWeights_iff {G : HardwareGraph V} {B : ℝ} :
    G.HasBoundedPositiveWeights B ↔
      ∀ u v, G.graph.Adj u v → 0 < G.weight u v ∧ G.weight u v ≤ B := Iff.rfl

/-- Strict positivity of edge weights under `HardwareGraph.HasBoundedPositiveWeights`. -/
theorem HardwareGraph.HasBoundedPositiveWeights.pos {G : HardwareGraph V} {B : ℝ}
    (h : G.HasBoundedPositiveWeights B) {u v : V} (hadj : G.graph.Adj u v) :
    0 < G.weight u v := (h u v hadj).1

/-- Upper bound on edge weights under `HardwareGraph.HasBoundedPositiveWeights`. -/
theorem HardwareGraph.HasBoundedPositiveWeights.le {G : HardwareGraph V} {B : ℝ}
    (h : G.HasBoundedPositiveWeights B) {u v : V} (hadj : G.graph.Adj u v) :
    G.weight u v ≤ B := (h u v hadj).2

/-- A connected symmetric hardware graph with positive weights bounded by `B < 1` is valid. -/
theorem HardwareGraph.isValid_of_hasBoundedPositiveWeights {G : HardwareGraph V}
    {B : ℝ} (hconn : G.graph.Connected) (hsymm : ∀ u v, G.weight u v = G.weight v u)
    (hbdd : G.HasBoundedPositiveWeights B) (hB : B < 1) : G.IsValid :=
  ⟨hconn, hsymm, fun u v hadj ↦ (hbdd u v hadj).1.le,
    fun u v hadj ↦ (hbdd u v hadj).2.trans_lt hB⟩

end HardwareGraph

/-! ### 2. Cut Vertices and Non-Cut Vertices -/

section CutVertices

variable {V : Type*}

/-- A vertex `v` is a cut vertex of `G` if deleting `v` yields a disconnected induced subgraph
`G.induce {u | u ≠ v}`. -/
def IsCutVertex (G : SimpleGraph V) (v : V) : Prop :=
  ¬ (G.induce {u | u ≠ v}).Connected

/-- Definitional equality for `IsCutVertex`. -/
lemma isCutVertex_def (G : SimpleGraph V) (v : V) :
    IsCutVertex G v = ¬ (G.induce {u | u ≠ v}).Connected := rfl

/-- Characterization of `IsCutVertex`. -/
@[simp, grind =]
lemma isCutVertex_iff {G : SimpleGraph V} {v : V} :
    IsCutVertex G v ↔ ¬ (G.induce {u | u ≠ v}).Connected := Iff.rfl

/-- A vertex `v` is a non-cut vertex of `G` if deleting `v` leaves `G.induce {u | u ≠ v}`
connected. -/
def IsNonCutVertex (G : SimpleGraph V) (v : V) : Prop :=
  (G.induce {u | u ≠ v}).Connected

/-- Definitional equality for `IsNonCutVertex`. -/
lemma isNonCutVertex_def (G : SimpleGraph V) (v : V) :
    IsNonCutVertex G v = (G.induce {u | u ≠ v}).Connected := rfl

/-- Characterization of `IsNonCutVertex`. -/
@[simp, grind =]
lemma isNonCutVertex_iff {G : SimpleGraph V} {v : V} :
    IsNonCutVertex G v ↔ (G.induce {u | u ≠ v}).Connected := Iff.rfl

/-- A vertex is a non-cut vertex if and only if it is not a cut vertex. -/
lemma isNonCutVertex_iff_not_isCutVertex {G : SimpleGraph V} {v : V} :
    IsNonCutVertex G v ↔ ¬ IsCutVertex G v :=
  not_not.symm

/-- A vertex is a cut vertex if and only if it is not a non-cut vertex. -/
lemma isCutVertex_iff_not_isNonCutVertex {G : SimpleGraph V} {v : V} :
    IsCutVertex G v ↔ ¬ IsNonCutVertex G v :=
  Iff.rfl

/-- Every finite connected graph `G` on at least two vertices admits at least one non-cut vertex
`v` (namely any vertex maximizing graph distance `G.dist r v` from a base vertex `r`). -/
theorem exists_isNonCutVertex_of_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, IsNonCutVertex G v := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨v, -, hv_max⟩ :=
    Finset.univ.exists_max_image (fun u ↦ G.dist r u) ⟨r, Finset.mem_univ r⟩
  have hvr : v ≠ r := by
    rintro rfl
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    have hpos : 0 < G.dist v w := hG.pos_dist_of_ne hw.symm
    have hle : G.dist v w ≤ G.dist v v := hv_max w (Finset.mem_univ w)
    rw [G.dist_self] at hle
    omega
  refine ⟨v, ?_⟩
  rw [isNonCutVertex_iff, connected_iff_exists_forall_reachable]
  refine ⟨⟨r, Ne.symm hvr⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist r x
  have hv_notMem : v ∉ p.support := by
    intro hv_mem
    have hlen : (p.takeUntil v hv_mem).length + (p.dropUntil v hv_mem).length = p.length := by
      rw [← Walk.length_append, p.take_spec hv_mem]
    have hdrop_pos : 0 < (p.dropUntil v hv_mem).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hx))
    have hdist_rv : G.dist r v ≤ (p.takeUntil v hv_mem).length :=
      SimpleGraph.dist_le (p.takeUntil v hv_mem)
    have hdist_rx : G.dist r x ≤ G.dist r v := hv_max x (Finset.mem_univ x)
    omega
  exact ⟨p.induce {u | u ≠ v} fun y hy hvy ↦ hv_notMem (hvy ▸ hy)⟩

end CutVertices

/-! ### 3. Steiner Trees, Costs, and Rooted Tree Structure -/

section SteinerTrees

variable {V : Type*}

/-- The set of Steiner (non-terminal) nodes `T.verts \ Q` of a subgraph `T` with respect to
terminal set `Q`. -/
def SteinerNodes {G : SimpleGraph V} (Q : Set V) (T : G.Subgraph) : Set V :=
  T.verts \ Q

/-- Definitional equality for `SteinerNodes`. -/
lemma steinerNodes_def {G : SimpleGraph V} (Q : Set V) (T : G.Subgraph) :
    SteinerNodes Q T = T.verts \ Q := rfl

/-- Membership characterization for `SteinerNodes`. -/
@[simp, grind =]
lemma steinerNodes_iff {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph} {v : V} :
    v ∈ SteinerNodes Q T ↔ v ∈ T.verts ∧ v ∉ Q := Iff.rfl

/-- Predicate asserting that `T` is a Steiner tree subgraph of `G` spanning terminal set `Q`. -/
def IsSteinerTreeSolution (G : SimpleGraph V) (Q : Set V) (T : G.Subgraph) : Prop :=
  G.IsSteinerTree Q T

/-- Definitional equality for `IsSteinerTreeSolution`. -/
lemma isSteinerTreeSolution_def (G : SimpleGraph V) (Q : Set V) (T : G.Subgraph) :
    IsSteinerTreeSolution G Q T = G.IsSteinerTree Q T := rfl

/-- Characterization of `IsSteinerTreeSolution`. -/
@[simp, grind =]
lemma isSteinerTreeSolution_iff {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph} :
    IsSteinerTreeSolution G Q T ↔ G.IsSteinerTree Q T := Iff.rfl

/-- Every connected graph `G` admits a Steiner tree solution for any terminal set `Q`. -/
theorem exists_isSteinerTreeSolution_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (Q : Set V) : ∃ T : G.Subgraph, IsSteinerTreeSolution G Q T :=
  hG.exists_isSteinerTree Q

/-- Symmetrized unordered-pair edge weight `Sym2 V → ℝ` induced by `w : V → V → ℝ`. -/
noncomputable def sym2Weight (w : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (w u v + w v u) / 2, fun u v ↦ by ring⟩

/-- Definitional equality for `sym2Weight`. -/
lemma sym2Weight_def (w : V → V → ℝ) :
    sym2Weight w = Sym2.lift ⟨fun u v ↦ (w u v + w v u) / 2, fun u v ↦ by ring⟩ := rfl

/-- Evaluation of `sym2Weight` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
lemma sym2Weight_mk (w : V → V → ℝ) (u v : V) :
    sym2Weight w s(u, v) = (w u v + w v u) / 2 := rfl

/-- On symmetric weight functions `w`, `sym2Weight w s(u, v)` reduces to `w u v`. -/
lemma sym2Weight_mk_of_symm {w : V → V → ℝ} (hw : ∀ u v, w u v = w v u) (u v : V) :
    sym2Weight w s(u, v) = w u v := by
  rw [sym2Weight_mk, hw u v]
  ring

/-- Total edge cost of a subgraph `T` of `G` under binary edge weight `w : V → V → ℝ`, defined via
`SimpleGraph.steinerEdgeCost`. -/
noncomputable def weightedSteinerCost [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℝ) (T : G.Subgraph) : ℝ :=
  G.steinerEdgeCost (sym2Weight w) T

/-- Definitional equality for `weightedSteinerCost`. -/
lemma weightedSteinerCost_def [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℝ) (T : G.Subgraph) :
    weightedSteinerCost w T = G.steinerEdgeCost (sym2Weight w) T := rfl

/-- Evaluation of `weightedSteinerCost` as a finite sum over `T.edgeFinset'`. -/
@[simp, grind =]
lemma weightedSteinerCost_apply [Fintype V]
    {G : SimpleGraph V} (w : V → V → ℝ) (T : G.Subgraph) :
    weightedSteinerCost w T = ∑ e ∈ T.edgeFinset', sym2Weight w e := rfl

/-- Under unit edge weights, `weightedSteinerCost` equals the number of edges in `T.edgeFinset'`. -/
theorem weightedSteinerCost_unit [Fintype V]
    {G : SimpleGraph V} (T : G.Subgraph) :
    weightedSteinerCost (fun _ _ ↦ 1) T = (T.edgeFinset'.card : ℝ) := by
  rw [weightedSteinerCost_apply]
  have hterm : ∀ e ∈ T.edgeFinset', sym2Weight (fun _ _ ↦ (1 : ℝ)) e = 1 := by
    intro e _
    induction e using Sym2.ind with | _ u v =>
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- On symmetric weight functions `w`, `weightedSteinerCost w T` agrees with
`G.steinerEdgeCost (Sym2.lift ⟨w, hw⟩) T`. -/
theorem weightedSteinerCost_eq_of_symm [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ u v, w u v = w v u) (T : G.Subgraph) :
    weightedSteinerCost w T = G.steinerEdgeCost (Sym2.lift ⟨w, hw⟩) T := by
  rw [weightedSteinerCost_apply, steinerEdgeCost_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  exact sym2Weight_mk_of_symm hw u v

/-- For a valid hardware graph `G`, `weightedSteinerCost G.weight T` is nonnegative on every
subgraph `T` of `G.graph`. -/
theorem weightedSteinerCost_nonneg [Fintype V]
    {G : HardwareGraph V}
    (hG : G.IsValid) (T : G.graph.Subgraph) :
    0 ≤ weightedSteinerCost G.weight T := by
  rw [weightedSteinerCost_apply]
  refine Finset.sum_nonneg fun e he ↦ ?_
  rw [Subgraph.mem_edgeFinset'] at he
  induction e using Sym2.ind with | _ u v =>
  rw [Subgraph.mem_edgeSet] at he
  rw [sym2Weight_mk_of_symm hG.weight_symm]
  exact hG.weight_nonneg (T.adj_sub he)

/-- In a Steiner tree solution `T` rooted at `r : T.verts`, any simple path in `T.coe` between `u`
and `v` equals `hT.isTree.uniquePath u v`. -/
theorem IsSteinerTreeSolution.uniquePath_eq_of_isPath {G : SimpleGraph V} {Q : Set V}
    {T : G.Subgraph} (hT : IsSteinerTreeSolution G Q T) {u v : T.verts} {p : T.coe.Walk u v}
    (hp : p.IsPath) : p = hT.isTree.uniquePath u v :=
  hT.isTree.uniquePath_eq_of_isPath hp

/-- In a Steiner tree solution `T` rooted at `r : T.verts`, `v` is a descendant of `u` if and only
if `u` lies on the unique path from `r` to `v`. -/
theorem IsSteinerTreeSolution.isDescendant_iff_mem_uniquePath {G : SimpleGraph V} {Q : Set V}
    {T : G.Subgraph} (hT : IsSteinerTreeSolution G Q T) (r u v : T.verts) :
    hT.isTree.IsDescendant r v u ↔ u ∈ (hT.isTree.uniquePath r v).support :=
  Iff.rfl

/-- In a Steiner tree solution `T` rooted at `r : T.verts`, every non-root vertex `v ≠ r` has its
parent `hT.isTree.treeParent r v` as a child-parent neighbor and ancestor. -/
theorem IsSteinerTreeSolution.isChild_treeParent {G : SimpleGraph V} {Q : Set V}
    {T : G.Subgraph} (hT : IsSteinerTreeSolution G Q T) {r v : T.verts} (hv : v ≠ r) :
    hT.isTree.IsChild r (hT.isTree.treeParent r v) v ∧
      hT.isTree.IsAncestor r (hT.isTree.treeParent r v) v :=
  ⟨hT.isTree.isChild_treeParent hv, hT.isTree.treeParent_isAncestor hv⟩

/-- In a Steiner tree solution `T` with at least two vertices rooted at `r : T.verts`, any vertex
`v : T.verts` having no children in `(T.coe, r)` is a non-cut vertex of `T.coe`. -/
theorem IsSteinerTreeSolution.isNonCutVertex_of_no_children
    {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph} [Nontrivial T.verts]
    (hT : IsSteinerTreeSolution G Q T) (r v : T.verts)
    (hleaf : ∀ w : T.verts, ¬ hT.isTree.IsChild r v w) :
    IsNonCutVertex T.coe v := by
  classical
  have hvr : v ≠ r := by
    rintro rfl
    obtain ⟨w, hw⟩ := exists_ne v
    have hne_nil : ¬ (hT.isTree.uniquePath v w).Nil := Walk.not_nil_of_ne hw.symm
    exact hleaf (hT.isTree.uniquePath v w).snd
      ⟨(hT.isTree.uniquePath v w).adj_snd hne_nil, hT.isTree.isAncestor_root v _⟩
  rw [isNonCutVertex_iff, connected_iff_exists_forall_reachable]
  refine ⟨⟨r, Ne.symm hvr⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  have hv_notMem : v ∉ (hT.isTree.uniquePath r x).support := by
    intro hv_mem
    obtain ⟨c, ⟨hvc, -⟩, -⟩ :=
      (hT.isTree.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := x)).mp
        ⟨hv_mem, hx⟩
    exact hleaf c hvc
  exact ⟨(hT.isTree.uniquePath r x).induce {u | u ≠ v}
    fun y hy hvy ↦ hv_notMem (hvy ▸ hy)⟩

end SteinerTrees

/-! ### 4. Finite Edge-List Graph and Subgraph Builders -/

section FiniteGraphBuilders

/-- Boolean adjacency test on `Fin n` induced by a list of directed edge pairs `edges`. -/
def adjOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  edges.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Simple graph on `Fin n` constructed from a loopless list of edge pairs `edges` with boolean
irreflexivity certificate `hirrefl`. -/
def graphOfEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true) : SimpleGraph (Fin n) where
  Adj u v := adjOfEdges edges u v = true
  symm := ⟨fun u v h ↦ by simpa [adjOfEdges, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    rw [List.all_eq_true] at hirrefl
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exact absurd (h1.trans h2.symm) (bne_iff_ne.mp (hirrefl e he))
    · exact absurd (h1.trans h2.symm) (bne_iff_ne.mp (hirrefl e he))⟩

private lemma graphOfEdges_adj_iff {n : ℕ} (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true) (u v : Fin n) :
    (graphOfEdges edges hirrefl).Adj u v ↔
      (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  simp only [graphOfEdges, adjOfEdges, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

/-- Scaled natural-number edge-weight lookup on undirected pairs `(u, v)` from a list of
`(a, b, scaledWeight)` triples, defaulting to `0` when absent. -/
def lookupScaledWeight : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (a, b, w) :: rest, u, v =>
    if (a == u && b == v) || (a == v && b == u) then w else lookupScaledWeight rest u v

private lemma lookupScaledWeight_symm (wedges : List (ℕ × ℕ × ℕ)) (u v : ℕ) :
    lookupScaledWeight wedges u v = lookupScaledWeight wedges v u := by
  induction wedges with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w⟩
    simp only [lookupScaledWeight, Bool.or_comm, ih]

/-- Symmetric real-valued edge weight on `Fin n` given by `lookupScaledWeight wedges u.val v.val`
divided by `denom`. -/
noncomputable def weightOfScaledEdges {n : ℕ} (denom : ℕ)
    (wedges : List (ℕ × ℕ × ℕ)) (u v : Fin n) : ℝ :=
  (lookupScaledWeight wedges u.val v.val : ℝ) / (denom : ℝ)

private lemma weightOfScaledEdges_symm {n : ℕ} (denom : ℕ)
    (wedges : List (ℕ × ℕ × ℕ)) (u v : Fin n) :
    weightOfScaledEdges denom wedges u v = weightOfScaledEdges denom wedges v u := by
  simp only [weightOfScaledEdges, lookupScaledWeight_symm]

private lemma lookupScaledWeight_bounds (denom : ℕ)
    (wedges : List (ℕ × ℕ × ℕ))
    (hbdd : (wedges.all fun e ↦ (0 < e.2.2) && (10 * e.2.2 ≤ denom)) = true)
    (u v : ℕ)
    (hany : wedges.any (fun e ↦ (e.1 == u && e.2.1 == v) ||
      (e.1 == v && e.2.1 == u)) = true) :
    0 < lookupScaledWeight wedges u v ∧
      10 * lookupScaledWeight wedges u v ≤ denom := by
  induction wedges with
  | nil => simp at hany
  | cons hd tl ih =>
    rcases hd with ⟨a, b, w⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbdd
    simp only [lookupScaledWeight]
    split_ifs with hab
    · exact hbdd.1
    · simp only [List.any_cons, hab, Bool.false_or] at hany
      exact ih hbdd.2 hany

private lemma hasBoundedPositiveWeights_of_scaled {n : ℕ} (denom : ℕ)
    (hdenom : 0 < denom) (wedges : List (ℕ × ℕ × ℕ))
    (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true)
    (hmatch : ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
      !(adjOfEdges edges u v) ||
        wedges.any (fun e ↦ (e.1 == u.val && e.2.1 == v.val) ||
          (e.1 == v.val && e.2.1 == u.val))) = true)
    (hbdd : (wedges.all fun e ↦ (0 < e.2.2) && (10 * e.2.2 ≤ denom)) = true) :
    HardwareGraph.HasBoundedPositiveWeights
      ⟨graphOfEdges edges hirrefl, weightOfScaledEdges denom wedges⟩ (1 / 10) := by
  intro u v hadj
  have hadj' : adjOfEdges edges u v = true := hadj
  have hany : wedges.any (fun e ↦ (e.1 == u.val && e.2.1 == v.val) ||
      (e.1 == v.val && e.2.1 == u.val)) = true := by
    rw [List.all_eq_true] at hmatch
    have hu := hmatch u (List.mem_finRange u)
    rw [List.all_eq_true] at hu
    have hv := hu v (List.mem_finRange v)
    simpa [hadj'] using hv
  obtain ⟨hw_pos, hw_le⟩ := lookupScaledWeight_bounds denom wedges hbdd u.val v.val hany
  have hd_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hdenom
  have hw_pos_r : (0 : ℝ) < (lookupScaledWeight wedges u.val v.val : ℝ) :=
    Nat.cast_pos.mpr hw_pos
  have hw_le_r : 10 * (lookupScaledWeight wedges u.val v.val : ℝ) ≤ (denom : ℝ) := by
    exact_mod_cast hw_le
  change 0 < (lookupScaledWeight wedges u.val v.val : ℝ) / (denom : ℝ) ∧
    (lookupScaledWeight wedges u.val v.val : ℝ) / (denom : ℝ) ≤ 1 / 10
  refine ⟨div_pos hw_pos_r hd_pos, ?_⟩
  rw [div_le_div_iff₀ hd_pos (by norm_num)]
  linarith

private def chainFromBool {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Fin n → List (Fin n) → Bool
  | _, [] => true
  | u, v :: vs => adj u v && chainFromBool adj v vs

private def walkOfChainFrom {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, adj u v = true → G.Adj u v) :
    (u : Fin n) → (vs : List (Fin n)) → chainFromBool adj u vs = true →
      G.Walk u (vs.getLastD u)
  | _, [], _ => .nil
  | u, v :: vs, h =>
    have h' : adj u v = true ∧ chainFromBool adj v vs = true := by
      simpa [chainFromBool] using h
    (Walk.cons (hadj u v h'.1) (walkOfChainFrom G adj hadj v vs h'.2)).copy
      rfl (List.getLastD_cons : (v :: vs).getLastD u = vs.getLastD v).symm

private lemma walkOfChainFrom_support {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, adj u v = true → G.Adj u v)
    (u : Fin n) (vs : List (Fin n)) (h : chainFromBool adj u vs = true) :
    (walkOfChainFrom G adj hadj u vs h).support = u :: vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    simp only [walkOfChainFrom, Walk.support_copy, Walk.support_cons, ih]

private def lastEqBool {n : ℕ} (r v : Fin n) : List (Fin n) → Bool
  | [] => r == v
  | [x] => x == v
  | _ :: y :: rest => lastEqBool r v (y :: rest)

private lemma getLastD_eq_of_lastEqBool {n : ℕ} (r v : Fin n) (vs : List (Fin n))
    (h : lastEqBool r v vs = true) : vs.getLastD r = v := by
  match vs with
  | [] => simpa [lastEqBool] using h
  | [x] => simpa [lastEqBool] using h
  | _ :: y :: rest =>
    simpa [List.getLastD_cons] using getLastD_eq_of_lastEqBool r v (y :: rest) h

private def checkPaths {n : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n)
    (paths : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun v ↦
    chainFromBool adj r (paths v) && lastEqBool r v (paths v)

private lemma connected_of_checkPaths {n : ℕ} (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true) (r : Fin n)
    (paths : Fin n → List (Fin n))
    (hcheck : checkPaths (adjOfEdges edges) r paths = true) :
    (graphOfEdges edges hirrefl).Connected := by
  let G := graphOfEdges edges hirrefl
  have hadj : ∀ u v, adjOfEdges edges u v = true → G.Adj u v := fun _ _ h ↦ h
  dsimp only [checkPaths] at hcheck
  rw [List.all_eq_true] at hcheck
  rw [connected_iff_exists_forall_reachable]
  refine ⟨r, fun v ↦ ?_⟩
  have hv := hcheck v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at hv
  have hlast := getLastD_eq_of_lastEqBool r v (paths v) hv.2
  simpa only [hlast] using (walkOfChainFrom G (adjOfEdges edges) hadj r (paths v) hv.1).reachable

private def nodupBool {n : ℕ} : List (Fin n) → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool {n : ℕ} (xs : List (Fin n)) (h : nodupBool xs = true) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def notEdgeInChainBool {n : ℕ} (a b : Fin n) : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
    !((x == a && y == b) || (x == b && y == a)) && notEdgeInChainBool a b (y :: rest)

private lemma not_mk_mem_walkOfChainFrom_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, adj u v = true → G.Adj u v)
    (a b u : Fin n) (vs : List (Fin n)) (h : chainFromBool adj u vs = true)
    (hnot : notEdgeInChainBool a b (u :: vs) = true) :
    s(a, b) ∉ (walkOfChainFrom G adj hadj u vs h).edges := by
  induction vs generalizing u with
  | nil =>
    have hnil : (walkOfChainFrom G adj hadj u [] h).edges = [] := rfl
    rw [hnil]
    simp
  | cons v vs ih =>
    simp only [walkOfChainFrom, Walk.edges_copy, Walk.edges_cons, List.mem_cons, not_or,
      Sym2.eq_iff]
    simp only [notEdgeInChainBool, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnot
    exact ⟨by tauto, ih v _ hnot.2⟩

private lemma not_isTree_of_cycle_cert {n : ℕ} (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true)
    (a b : Fin n) (vs : List (Fin n))
    (hclose : adjOfEdges edges a b = true)
    (hchain : chainFromBool (adjOfEdges edges) b vs = true)
    (hnodup : nodupBool (b :: vs) = true)
    (hnot : notEdgeInChainBool a b (b :: vs) = true)
    (hlast : vs.getLastD b = a) :
    ¬ (graphOfEdges edges hirrefl).IsTree := by
  intro htree
  let G := graphOfEdges edges hirrefl
  have hadj : ∀ u v, adjOfEdges edges u v = true → G.Adj u v := fun _ _ h ↦ h
  let p : G.Walk b a := (walkOfChainFrom G (adjOfEdges edges) hadj b vs hchain).copy rfl hlast
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    have hsupp : p.support = b :: vs := by
      simp only [p, Walk.support_copy, walkOfChainFrom_support]
    rw [hsupp]
    exact nodup_of_nodupBool (b :: vs) hnodup
  have hnot_edges : s(a, b) ∉ p.edges := by
    simpa [p] using not_mk_mem_walkOfChainFrom_edges G (adjOfEdges edges) hadj a b b vs hchain hnot
  have hc : (Walk.cons (hadj a b hclose) p).IsCycle :=
    (Walk.cons_isCycle_iff p _).mpr ⟨hp, hnot_edges⟩
  exact htree.isAcyclic _ hc

/-- Subgraph of `G : SimpleGraph (Fin n)` induced by an explicit vertex list `vertList` and edge
list `edges` satisfying subgraph inclusion `hsub` and boolean endpoint containment `hvert`. -/
def subgraphOfEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    (vertList : List (Fin n)) (edges : List (Fin n × Fin n))
    (hsub : ∀ e ∈ edges, G.Adj e.1 e.2)
    (hvert : (edges.all fun e ↦ vertList.contains e.1 && vertList.contains e.2) = true) :
    G.Subgraph where
  verts := {v | v ∈ vertList}
  Adj u v := adjOfEdges edges u v = true
  adj_sub {u v} h := by
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact hsub e he
    · exact (hsub e he).symm
  edge_vert {u v} h := by
    rw [List.all_eq_true] at hvert
    simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · have hmem := hvert e he
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmem
      exact hmem.1
    · have hmem := hvert e he
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmem
      exact hmem.2
  symm := ⟨fun u v h ↦ by simpa [adjOfEdges, Bool.or_comm] using h⟩

private def subgraphSpanning {V : Type*} {G : SimpleGraph V} (T : G.Subgraph) : SimpleGraph V where
  Adj := T.Adj
  symm := T.symm
  loopless := ⟨fun v h ↦ G.loopless.irrefl v (T.adj_sub h)⟩

private def walkCoeOfWalkSpanning {V : Type*} {G : SimpleGraph V} (T : G.Subgraph) :
    ∀ {u v : V}, (subgraphSpanning T).Walk u v → (hu : u ∈ T.verts) → (hv : v ∈ T.verts) →
      T.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | u, _, .cons hadj tail, hu, hv =>
    have hw : _ ∈ T.verts := T.edge_vert hadj.symm
    have hadj' : T.coe.Adj ⟨u, hu⟩ ⟨_, hw⟩ := hadj
    Walk.cons hadj' (walkCoeOfWalkSpanning T tail hw hv)

private lemma subgraphOfEdges_edgeFinset' {n : ℕ} {G : SimpleGraph (Fin n)}
    (vertList : List (Fin n)) (edges : List (Fin n × Fin n))
    (hsub : ∀ e ∈ edges, G.Adj e.1 e.2)
    (hvert : (edges.all fun e ↦ vertList.contains e.1 && vertList.contains e.2) = true) :
    (subgraphOfEdges vertList edges hsub hvert).edgeFinset' =
      (edges.map fun e ↦ s(e.1, e.2)).toFinset := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [Subgraph.mem_edgeFinset', Subgraph.mem_edgeSet]
  change adjOfEdges edges u v = true ↔
    s(u, v) ∈ (edges.map fun e ↦ s(e.1, e.2)).toFinset
  simp only [adjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff]

private lemma subgraph_coe_ncard_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T : G.Subgraph) : T.coe.edgeSet.ncard = T.edgeFinset'.card := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.verts → V)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simpa [Sym2.eq, Subtype.ext_iff] using h
  rw [← Set.ncard_image_of_injective _ hinj, T.image_coe_edgeSet_coe,
    ← T.coe_edgeFinset', Set.ncard_coe_finset]

private lemma subgraphOfEdges_isTree {n : ℕ} {G : SimpleGraph (Fin n)}
    (vertList : List (Fin n)) (edges : List (Fin n × Fin n))
    (hsub : ∀ e ∈ edges, G.Adj e.1 e.2)
    (hvert : (edges.all fun e ↦ vertList.contains e.1 && vertList.contains e.2) = true)
    (r : Fin n) (hr : vertList.contains r = true)
    (paths : Fin n → List (Fin n))
    (hpaths : ((List.finRange n).all fun v ↦
      !(vertList.contains v) ||
        (chainFromBool (adjOfEdges edges) r (paths v) &&
          lastEqBool r v (paths v))) = true)
    (hvnodup : nodupBool vertList = true)
    (henodup : (edges.map fun e ↦ s(e.1, e.2)).Nodup)
    (hlen : edges.length + 1 = vertList.length) :
    (subgraphOfEdges vertList edges hsub hvert).coe.IsTree := by
  let T := subgraphOfEdges vertList edges hsub hvert
  have hr' : r ∈ T.verts := by
    simpa [T, subgraphOfEdges] using hr
  have hconn : T.coe.Connected := by
    rw [List.all_eq_true] at hpaths
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨r, hr'⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have hv' := hpaths v (List.mem_finRange v)
    have hv_mem : vertList.contains v = true := by
      simpa [T, subgraphOfEdges] using hv
    simp only [hv_mem, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hv'
    have hadj : ∀ a b, adjOfEdges edges a b = true → (subgraphSpanning T).Adj a b :=
      fun _ _ h ↦ h
    have hlast := getLastD_eq_of_lastEqBool r v (paths v) hv'.2
    have hwalk : (subgraphSpanning T).Walk r v :=
      (walkOfChainFrom (subgraphSpanning T) (adjOfEdges edges) hadj r (paths v) hv'.1).copy
        rfl hlast
    exact ⟨walkCoeOfWalkSpanning T hwalk hr' hv⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hedge_card : Nat.card T.coe.edgeSet = edges.length := by
    rw [Nat.card_coe_set_eq, subgraph_coe_ncard_edgeSet, subgraphOfEdges_edgeFinset',
      List.toFinset_card_of_nodup henodup, List.length_map]
  have hvert_card : Nat.card T.verts = vertList.length := by
    have hset : T.verts = (vertList.toFinset : Set (Fin n)) := by
      ext x
      simp [T, subgraphOfEdges]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (nodup_of_nodupBool vertList hvnodup)]
  rw [hedge_card, hvert_card, hlen]

end FiniteGraphBuilders

/-! ### 5. Concrete 12-Vertex Grid Steiner Tree Example -/

section Grid12Example

/-- Edge list of the 12-vertex `3 × 4` planar grid graph on `Fin 12`. -/
def grid12Edges : List (Fin 12 × Fin 12) :=
  [ (0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8), (9, 10), (10, 11),
    (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (8, 11) ]

/-- The 12-vertex `3 × 4` planar grid graph on `Fin 12` (4 rows of 3 vertices). -/
def grid12Graph : SimpleGraph (Fin 12) :=
  graphOfEdges grid12Edges rfl

/-- Decidable adjacency instance for `grid12Graph`. -/
instance decidableRelGrid12 : DecidableRel grid12Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdges grid12Edges u v = true))

private def grid12Paths : Fin 12 → List (Fin 12)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [3]
  | 4 => [3, 4]
  | 5 => [3, 4, 5]
  | 6 => [3, 6]
  | 7 => [3, 6, 7]
  | 8 => [3, 6, 7, 8]
  | 9 => [3, 6, 9]
  | 10 => [3, 6, 9, 10]
  | 11 => [3, 6, 9, 10, 11]

/-- The 12-vertex `3 × 4` grid graph is connected. -/
theorem grid12Graph_connected : grid12Graph.Connected :=
  connected_of_checkPaths grid12Edges rfl 0 grid12Paths rfl

/-- The terminal vertex set `S = {2, 3, 7, 11}` on `grid12Graph`. -/
def grid12Terminals : Set (Fin 12) := {2, 3, 7, 11}

/-- Vertex list `[1, 2, 3, 4, 7, 10, 11]` of the first Steiner tree `grid12Tree0`. -/
def grid12Tree0Verts : List (Fin 12) := [1, 2, 3, 4, 7, 10, 11]

/-- Edge list of the first Steiner tree `grid12Tree0`. -/
def grid12Tree0Edges : List (Fin 12 × Fin 12) :=
  [(1, 2), (1, 4), (3, 4), (4, 7), (7, 10), (10, 11)]

/-- Every edge of `grid12Tree0Edges` is an edge of `grid12Graph`. -/
lemma grid12Tree0_sub :
    ∀ e ∈ grid12Tree0Edges, grid12Graph.Adj e.1 e.2 := by
  have hall : (grid12Tree0Edges.all fun e ↦ adjOfEdges grid12Edges e.1 e.2) = true := rfl
  rw [List.all_eq_true] at hall
  exact hall

/-- First Steiner tree `T₀` in `grid12Graph` for `grid12Terminals`, with edges
`{3,4}, {1,2}, {1,4}, {4,7}, {7,10}, {10,11}` and Steiner nodes `{1, 4, 10}`. -/
def grid12Tree0 : grid12Graph.Subgraph :=
  subgraphOfEdges grid12Tree0Verts grid12Tree0Edges grid12Tree0_sub rfl

private def grid12Tree0Paths : Fin 12 → List (Fin 12)
  | 3 => []
  | 4 => [4]
  | 1 => [4, 1]
  | 2 => [4, 1, 2]
  | 7 => [4, 7]
  | 10 => [4, 7, 10]
  | 11 => [4, 7, 10, 11]
  | _ => []

/-- `grid12Tree0` is a Steiner tree in `grid12Graph` for `grid12Terminals`. -/
theorem grid12Tree0_isSteinerTree :
    grid12Graph.IsSteinerTree grid12Terminals grid12Tree0 := by
  refine ⟨?_, ?_⟩
  · exact subgraphOfEdges_isTree grid12Tree0Verts grid12Tree0Edges grid12Tree0_sub rfl 3 rfl
      grid12Tree0Paths rfl rfl (by decide) rfl
  · intro v hv
    simp only [grid12Terminals, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    change v ∈ grid12Tree0Verts
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- The Steiner nodes of `grid12Tree0` with respect to `grid12Terminals` are `{1, 4, 10}`. -/
theorem grid12Tree0_steinerNodes :
    SteinerNodes grid12Terminals grid12Tree0 = {1, 4, 10} := by
  ext v
  simp only [SteinerNodes, Set.mem_sdiff, grid12Terminals, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  change v ∈ grid12Tree0Verts ∧ ¬(v = 2 ∨ v = 3 ∨ v = 7 ∨ v = 11) ↔
    v = 1 ∨ v = 4 ∨ v = 10
  fin_cases v <;> decide

/-- Under unit edge weights, `grid12Tree0` has total edge cost `6`. -/
theorem grid12Tree0_cost_eq_six :
    weightedSteinerCost (fun _ _ ↦ 1) grid12Tree0 = 6 := by
  rw [weightedSteinerCost_unit]
  have hedge : grid12Tree0.edgeFinset' =
      (grid12Tree0Edges.map fun e ↦ s(e.1, e.2)).toFinset :=
    subgraphOfEdges_edgeFinset' grid12Tree0Verts grid12Tree0Edges grid12Tree0_sub _
  have hcard : grid12Tree0.edgeFinset'.card = 6 := by
    rw [hedge, List.toFinset_card_of_nodup (by decide)]
    rfl
  rw [hcard]
  norm_num

/-- Vertex list `[2, 3, 4, 5, 7, 8, 11]` of the second Steiner tree `grid12Tree1`. -/
def grid12Tree1Verts : List (Fin 12) := [2, 3, 4, 5, 7, 8, 11]

/-- Edge list of the second Steiner tree `grid12Tree1`. -/
def grid12Tree1Edges : List (Fin 12 × Fin 12) :=
  [(2, 5), (3, 4), (4, 5), (5, 8), (7, 8), (8, 11)]

/-- Every edge of `grid12Tree1Edges` is an edge of `grid12Graph`. -/
lemma grid12Tree1_sub :
    ∀ e ∈ grid12Tree1Edges, grid12Graph.Adj e.1 e.2 := by
  have hall : (grid12Tree1Edges.all fun e ↦ adjOfEdges grid12Edges e.1 e.2) = true := rfl
  rw [List.all_eq_true] at hall
  exact hall

/-- Second Steiner tree `T₁` in `grid12Graph` for `grid12Terminals`, with edges
`{3,4}, {4,5}, {2,5}, {5,8}, {7,8}, {8,11}` and Steiner nodes `{4, 5, 8}`. -/
def grid12Tree1 : grid12Graph.Subgraph :=
  subgraphOfEdges grid12Tree1Verts grid12Tree1Edges grid12Tree1_sub rfl

private def grid12Tree1Paths : Fin 12 → List (Fin 12)
  | 3 => []
  | 4 => [4]
  | 5 => [4, 5]
  | 2 => [4, 5, 2]
  | 8 => [4, 5, 8]
  | 7 => [4, 5, 8, 7]
  | 11 => [4, 5, 8, 11]
  | _ => []

/-- `grid12Tree1` is a Steiner tree in `grid12Graph` for `grid12Terminals`. -/
theorem grid12Tree1_isSteinerTree :
    grid12Graph.IsSteinerTree grid12Terminals grid12Tree1 := by
  refine ⟨?_, ?_⟩
  · exact subgraphOfEdges_isTree grid12Tree1Verts grid12Tree1Edges grid12Tree1_sub rfl 3 rfl
      grid12Tree1Paths rfl rfl (by decide) rfl
  · intro v hv
    simp only [grid12Terminals, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    change v ∈ grid12Tree1Verts
    rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- The Steiner nodes of `grid12Tree1` with respect to `grid12Terminals` are `{4, 5, 8}`. -/
theorem grid12Tree1_steinerNodes :
    SteinerNodes grid12Terminals grid12Tree1 = {4, 5, 8} := by
  ext v
  simp only [SteinerNodes, Set.mem_sdiff, grid12Terminals, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  change v ∈ grid12Tree1Verts ∧ ¬(v = 2 ∨ v = 3 ∨ v = 7 ∨ v = 11) ↔
    v = 4 ∨ v = 5 ∨ v = 8
  fin_cases v <;> decide

/-- Under unit edge weights, `grid12Tree1` has total edge cost `6`. -/
theorem grid12Tree1_cost_eq_six :
    weightedSteinerCost (fun _ _ ↦ 1) grid12Tree1 = 6 := by
  rw [weightedSteinerCost_unit]
  have hedge : grid12Tree1.edgeFinset' =
      (grid12Tree1Edges.map fun e ↦ s(e.1, e.2)).toFinset :=
    subgraphOfEdges_edgeFinset' grid12Tree1Verts grid12Tree1Edges grid12Tree1_sub _
  have hcard : grid12Tree1.edgeFinset'.card = 6 := by
    rw [hedge, List.toFinset_card_of_nodup (by decide)]
    rfl
  rw [hcard]
  norm_num

/-- The two Steiner trees `grid12Tree0` and `grid12Tree1` are distinct subgraphs of `grid12Graph`,
witnessing non-uniqueness of Steiner tree solutions. -/
theorem grid12Tree0_ne_grid12Tree1 : grid12Tree0 ≠ grid12Tree1 := by
  intro h
  have hv : (1 : Fin 12) ∈ grid12Tree0.verts := by
    change (1 : Fin 12) ∈ grid12Tree0Verts
    decide
  rw [h] at hv
  change (1 : Fin 12) ∈ grid12Tree1Verts at hv
  exact absurd hv (by decide)

end Grid12Example

/-! ### 6. IBM Fake Backends: Nairobi, Guadalupe, and Cairo -/

section IBMBackends

/-- Scaled integer edge weights `(u, v, 10^5 * errorRate)` of IBM's fake Nairobi 7-qubit
backend. -/
def nairobiScaledEdges : List (ℕ × ℕ × ℕ) :=
  [ (0, 1, 777),
    (1, 2, 607),
    (1, 3, 792),
    (3, 5, 1016),
    (4, 5, 619),
    (5, 6, 918) ]

/-- Unweighted edge pairs of IBM's fake Nairobi 7-qubit backend. -/
def nairobiEdges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (1, 3), (3, 5), (4, 5), (5, 6)]

/-- IBM's fake Nairobi 7-qubit backend (`Fin 7`, 6 edges) with empirical CNOT error rates. -/
noncomputable def ibmNairobi : HardwareGraph (Fin 7) where
  graph := graphOfEdges nairobiEdges rfl
  weight := weightOfScaledEdges 100000 nairobiScaledEdges

/-- Decidable adjacency instance for `ibmNairobi.graph`. -/
instance decidableRelNairobi : DecidableRel ibmNairobi.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdges nairobiEdges u v = true))

private def nairobiPaths : Fin 7 → List (Fin 7)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 3]
  | 4 => [1, 3, 5, 4]
  | 5 => [1, 3, 5]
  | 6 => [1, 3, 5, 6]

/-- All CNOT coupling weights of `ibmNairobi` are strictly positive and at most `1 / 10`. -/
theorem ibmNairobi_weights_bounded :
    ibmNairobi.HasBoundedPositiveWeights (1 / 10) :=
  hasBoundedPositiveWeights_of_scaled 100000 (by decide) nairobiScaledEdges nairobiEdges
    rfl rfl rfl

/-- `ibmNairobi` is a valid hardware connectivity graph. -/
theorem ibmNairobi_isValid : ibmNairobi.IsValid :=
  HardwareGraph.isValid_of_hasBoundedPositiveWeights
    (connected_of_checkPaths nairobiEdges rfl 0 nairobiPaths rfl)
    (weightOfScaledEdges_symm 100000 nairobiScaledEdges)
    ibmNairobi_weights_bounded
    (by norm_num)

private lemma graphOfEdges_ncard_edgeSet {n : ℕ} (edges : List (Fin n × Fin n))
    (hirrefl : (edges.all fun e ↦ e.1 != e.2) = true)
    (hnodup : (edges.map fun e ↦ s(e.1, e.2)).Nodup) :
    (graphOfEdges edges hirrefl).edgeSet.ncard = edges.length := by
  classical
  have hset : (graphOfEdges edges hirrefl).edgeSet =
      ((edges.map fun e ↦ s(e.1, e.2)).toFinset : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, graphOfEdges_adj_iff]
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, Prod.exists, Sym2.eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨u, v, h, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, h, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl hab
      · exact Or.inr hab
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.length_map]

/-- The connectivity graph of `ibmNairobi` is a tree (7 vertices and 6 edges). -/
theorem isTree_ibmNairobi : ibmNairobi.graph.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedge : ibmNairobi.graph.edgeSet.ncard = nairobiEdges.length :=
    graphOfEdges_ncard_edgeSet nairobiEdges rfl (by decide)
  rw [hedge]
  exact ⟨ibmNairobi_isValid.connected, by decide⟩

/-- Scaled integer edge weights `(u, v, 10^6 * errorRate)` of IBM's fake Guadalupe 16-qubit
backend. -/
def guadalupeScaledEdges : List (ℕ × ℕ × ℕ) :=
  [ (0, 1, 9690),
    (1, 2, 15158),
    (1, 4, 7311),
    (2, 3, 13654),
    (3, 5, 12821),
    (4, 7, 11911),
    (5, 8, 8868),
    (6, 7, 6946),
    (7, 10, 6762),
    (8, 9, 12718),
    (8, 11, 9196),
    (10, 12, 19895),
    (11, 14, 10583),
    (12, 13, 7202),
    (12, 15, 7804),
    (13, 14, 12091) ]

/-- Unweighted edge pairs of IBM's fake Guadalupe 16-qubit backend. -/
def guadalupeEdges : List (Fin 16 × Fin 16) :=
  [ (0, 1), (1, 2), (1, 4), (2, 3), (3, 5), (4, 7), (5, 8), (6, 7),
    (7, 10), (8, 9), (8, 11), (10, 12), (11, 14), (12, 13), (12, 15), (13, 14) ]

/-- IBM's fake Guadalupe 16-qubit backend (`Fin 16`, 16 edges) with empirical CNOT error rates. -/
noncomputable def ibmGuadalupe : HardwareGraph (Fin 16) where
  graph := graphOfEdges guadalupeEdges rfl
  weight := weightOfScaledEdges 1000000 guadalupeScaledEdges

/-- Decidable adjacency instance for `ibmGuadalupe.graph`. -/
instance decidableRelGuadalupe : DecidableRel ibmGuadalupe.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdges guadalupeEdges u v = true))

private def guadalupePaths : ℕ → List (Fin 16)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 2, 3]
  | 4 => [1, 4]
  | 5 => [1, 2, 3, 5]
  | 6 => [1, 4, 7, 6]
  | 7 => [1, 4, 7]
  | 8 => [1, 2, 3, 5, 8]
  | 9 => [1, 2, 3, 5, 8, 9]
  | 10 => [1, 4, 7, 10]
  | 11 => [1, 2, 3, 5, 8, 11]
  | 12 => [1, 4, 7, 10, 12]
  | 13 => [1, 4, 7, 10, 12, 13]
  | 14 => [1, 2, 3, 5, 8, 11, 14]
  | 15 => [1, 4, 7, 10, 12, 15]
  | _ => []

/-- All CNOT coupling weights of `ibmGuadalupe` are strictly positive and at most `1 / 10`. -/
theorem ibmGuadalupe_weights_bounded :
    ibmGuadalupe.HasBoundedPositiveWeights (1 / 10) :=
  hasBoundedPositiveWeights_of_scaled 1000000 (by decide) guadalupeScaledEdges guadalupeEdges
    rfl rfl rfl

/-- `ibmGuadalupe` is a valid hardware connectivity graph. -/
theorem ibmGuadalupe_isValid : ibmGuadalupe.IsValid :=
  HardwareGraph.isValid_of_hasBoundedPositiveWeights
    (connected_of_checkPaths guadalupeEdges rfl 0 (fun v ↦ guadalupePaths v.val) rfl)
    (weightOfScaledEdges_symm 1000000 guadalupeScaledEdges)
    ibmGuadalupe_weights_bounded
    (by norm_num)

/-- The connectivity graph of `ibmGuadalupe` is not a tree, witnessed by the 12-cycle
`1 - 4 - 7 - 10 - 12 - 13 - 14 - 11 - 8 - 5 - 3 - 2 - 1`. -/
theorem not_isTree_ibmGuadalupe : ¬ ibmGuadalupe.graph.IsTree :=
  not_isTree_of_cycle_cert guadalupeEdges rfl 1 4 [7, 10, 12, 13, 14, 11, 8, 5, 3, 2, 1]
    rfl rfl rfl rfl rfl

/-- Scaled integer edge weights `(u, v, 10^6 * errorRate)` of IBM's fake Cairo 27-qubit backend. -/
def cairoScaledEdges : List (ℕ × ℕ × ℕ) :=
  [ (0, 1, 25728),
    (1, 2, 6662),
    (1, 4, 11427),
    (2, 3, 11890),
    (3, 5, 5375),
    (4, 7, 16432),
    (5, 8, 4620),
    (6, 7, 14319),
    (7, 10, 22012),
    (8, 9, 6167),
    (8, 11, 53568),
    (10, 12, 6628),
    (11, 14, 13671),
    (12, 13, 14007),
    (12, 15, 8980),
    (13, 14, 4904),
    (14, 16, 5036),
    (15, 18, 5864),
    (16, 19, 7042),
    (17, 18, 9230),
    (18, 21, 5924),
    (19, 20, 7014),
    (19, 22, 5040),
    (21, 23, 8903),
    (22, 25, 23629),
    (23, 24, 3967),
    (24, 25, 23295),
    (25, 26, 28715) ]

/-- Unweighted edge pairs of IBM's fake Cairo 27-qubit backend. -/
def cairoEdges : List (Fin 27 × Fin 27) :=
  [ (0, 1), (1, 2), (1, 4), (2, 3), (3, 5), (4, 7), (5, 8), (6, 7),
    (7, 10), (8, 9), (8, 11), (10, 12), (11, 14), (12, 13), (12, 15), (13, 14),
    (14, 16), (15, 18), (16, 19), (17, 18), (18, 21), (19, 20), (19, 22), (21, 23),
    (22, 25), (23, 24), (24, 25), (25, 26) ]

/-- IBM's fake Cairo 27-qubit backend (`Fin 27`, 28 edges) with empirical CNOT error rates.
Note that the connectivity figure caption in Appendix C contains a typographical `16`, whereas
the topology diagram, edge-weight table, and benchmark captions all use all 27 qubits. -/
noncomputable def ibmCairo : HardwareGraph (Fin 27) where
  graph := graphOfEdges cairoEdges rfl
  weight := weightOfScaledEdges 1000000 cairoScaledEdges

/-- Decidable adjacency instance for `ibmCairo.graph`. -/
instance decidableRelCairo : DecidableRel ibmCairo.graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdges cairoEdges u v = true))

private def cairoPaths : ℕ → List (Fin 27)
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [1, 2, 3]
  | 4 => [1, 4]
  | 5 => [1, 2, 3, 5]
  | 6 => [1, 4, 7, 6]
  | 7 => [1, 4, 7]
  | 8 => [1, 2, 3, 5, 8]
  | 9 => [1, 2, 3, 5, 8, 9]
  | 10 => [1, 4, 7, 10]
  | 11 => [1, 2, 3, 5, 8, 11]
  | 12 => [1, 4, 7, 10, 12]
  | 13 => [1, 4, 7, 10, 12, 13]
  | 14 => [1, 2, 3, 5, 8, 11, 14]
  | 15 => [1, 4, 7, 10, 12, 15]
  | 16 => [1, 2, 3, 5, 8, 11, 14, 16]
  | 17 => [1, 4, 7, 10, 12, 15, 18, 17]
  | 18 => [1, 4, 7, 10, 12, 15, 18]
  | 19 => [1, 2, 3, 5, 8, 11, 14, 16, 19]
  | 20 => [1, 2, 3, 5, 8, 11, 14, 16, 19, 20]
  | 21 => [1, 4, 7, 10, 12, 15, 18, 21]
  | 22 => [1, 2, 3, 5, 8, 11, 14, 16, 19, 22]
  | 23 => [1, 4, 7, 10, 12, 15, 18, 21, 23]
  | 24 => [1, 4, 7, 10, 12, 15, 18, 21, 23, 24]
  | 25 => [1, 2, 3, 5, 8, 11, 14, 16, 19, 22, 25]
  | 26 => [1, 2, 3, 5, 8, 11, 14, 16, 19, 22, 25, 26]
  | _ => []

/-- All CNOT coupling weights of `ibmCairo` are strictly positive and at most `1 / 10`. -/
theorem ibmCairo_weights_bounded :
    ibmCairo.HasBoundedPositiveWeights (1 / 10) :=
  hasBoundedPositiveWeights_of_scaled 1000000 (by decide) cairoScaledEdges cairoEdges
    rfl rfl rfl

/-- `ibmCairo` is a valid hardware connectivity graph. -/
theorem ibmCairo_isValid : ibmCairo.IsValid :=
  HardwareGraph.isValid_of_hasBoundedPositiveWeights
    (connected_of_checkPaths cairoEdges rfl 0 (fun v ↦ cairoPaths v.val) rfl)
    (weightOfScaledEdges_symm 1000000 cairoScaledEdges)
    ibmCairo_weights_bounded
    (by norm_num)

/-- The connectivity graph of `ibmCairo` is not a tree, witnessed by the 12-cycle
`1 - 4 - 7 - 10 - 12 - 13 - 14 - 11 - 8 - 5 - 3 - 2 - 1`. -/
theorem not_isTree_ibmCairo : ¬ ibmCairo.graph.IsTree :=
  not_isTree_of_cycle_cert cairoEdges rfl 1 4 [7, 10, 12, 13, 14, 11, 8, 5, 3, 2, 1]
    rfl rfl rfl rfl rfl

/-- Empirical CNOT error rate on coupling `(0, 1)` of `ibmNairobi` equals `0.00777`. -/
theorem ibmNairobi_weight_0_1 : ibmNairobi.weight 0 1 = 0.00777 := by
  have h : lookupScaledWeight nairobiScaledEdges 0 1 = 777 := rfl
  simp [ibmNairobi, weightOfScaledEdges, h]
  norm_num

/-- Empirical CNOT error rate on coupling `(10, 12)` of `ibmGuadalupe` equals `0.019895`. -/
theorem ibmGuadalupe_weight_10_12 : ibmGuadalupe.weight 10 12 = 0.019895 := by
  have h : lookupScaledWeight guadalupeScaledEdges 10 12 = 19895 := rfl
  simp [ibmGuadalupe, weightOfScaledEdges, h]
  norm_num

/-- Empirical CNOT error rate on coupling `(8, 11)` of `ibmCairo` equals `0.053568`. -/
theorem ibmCairo_weight_8_11 : ibmCairo.weight 8 11 = 0.053568 := by
  have h : lookupScaledWeight cairoScaledEdges 8 11 = 53568 := rfl
  simp [ibmCairo, weightOfScaledEdges, h]
  norm_num

/-- Counterexample refuting the `|V_G| = 16` typographical caption in `\label{fig:Cairo}`
(`scripts/8-5-comp_v3.tex:110`, `arXiv:2405.19891v1`): `ibmCairo` hosts `27` qubits (`Fin 27`),
not `16`, and has couplings involving qubits `≥ 16` such as `(25, 26)`. -/
theorem erratum_fig_cairo_vertex_count :
    Fintype.card (Fin 27) = 27 ∧ Fintype.card (Fin 27) ≠ 16 ∧
      ibmCairo.graph.Adj ⟨25, by decide⟩ ⟨26, by decide⟩ := by
  refine ⟨Fintype.card_fin 27, by simp, ?_⟩
  decide

end IBMBackends

end Papers.arxiv_2405_19891
