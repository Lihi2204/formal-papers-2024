module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2412_20591.SubdominantUltrametric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vietoris–Rips Graph Partitioning, Local Ultrametric Parisi Operators, and MST Minimization

This module formalizes locally ultrametric approximations of graph-distance Laplacians via
Vietoris–Rips threshold clusterings, the quotient inter-cluster graph, the hierarchical Parisi
operator, the dominant-augmentation objective function, and quotient Betti genera under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2412_20591.vietorisRipsGraph`, `Papers.arxiv_2412_20591.edgeThresholdGraph`,
  `Papers.arxiv_2412_20591.VrCluster`, `Papers.arxiv_2412_20591.vrClusterMk`:
  Vietoris–Rips threshold graphs, edge-threshold subgraphs, cluster components, and the three-way
  equivalence between Vietoris–Rips reachability, subdominant ultrametric balls, edge-threshold
  reachability in `G`, and edge-threshold reachability in any minimum spanning tree `T`.
- `Papers.arxiv_2412_20591.clusterDist`, `Papers.arxiv_2412_20591.quotientGraph`,
  `Papers.arxiv_2412_20591.quotientEdgeWeight`, `Papers.arxiv_2412_20591.quotientDist`:
  connectedness and metricity of the induced cluster graphs and the inter-cluster quotient graph.
- `Papers.arxiv_2412_20591.localUltrametric`, `Papers.arxiv_2412_20591.parisiOperator`,
  `Papers.arxiv_2412_20591.clusterAugmentationFactor`,
  `Papers.arxiv_2412_20591.quotientAugmentationFactor`,
  `Papers.arxiv_2412_20591.phiObjective`, `Papers.arxiv_2412_20591.firstBettiNumber`,
  `Papers.arxiv_2412_20591.quotientBettiGenus`,
  `Papers.arxiv_2412_20591.IsOptimalAugmentationGenus`,
  `Papers.arxiv_2412_20591.IsOptimalMumfordCurveGenus`:
  local ultrametric metricity, positive-semidefinite Parisi Laplacians, partition-invariance and
  endpoint comparisons for `Φ(ε)`, and quotient Betti genera.

## Source correspondence

Corresponds to `locUltraGraphs.tex`:
- Introduction (lines 214–238): vertex partition induced subgraphs `G_i` and inter-cluster
  quotient graph `H` with minimum-weight inter-cluster edges.
- Subsection 2.1 (lines 759–770) and Subsection 3.1 (lines 830–944): Vietoris–Rips clusters,
  hierarchical Parisi operator `H_ε`, augmentation objective `Φ(ε)`, ultrametric remark
  (lines 867–870), 6-vertex Figure 1 benchmark `\label{graph}` (lines 872–902), optimal
  augmentation and Mumford curve genera (lines 904–911), MST threshold algorithm
  `\label{algorithm}` and optimality theorem (lines 913–939), and non-singleton conjecture
  (lines 941–943).

## Formalization Notes

In Example 3.2 (lines 894–901), `Φ(1) = 9 / 4` matches Figure 1, whereas the printed values
`Φ(1.5) = 845` and `Φ(2) = 493.8` and the claim that `1.5` is not a minimizer are false
(`Φ(3 / 2) = 13 / 9 < 9 / 4 < 65 / 16 = Φ(2)`). In Algorithm 3.4 (`\label{algorithm}`, line 927),
each iteration compares `Φ(ε_{k+1})` against the immediately preceding threshold `Φ(ε_k)` rather
than against the running minimum (and omits an explicit termination guard once all MST edges are
removed). On `alg34CounterexampleGraph` (`[10, 2, 1]`, `Φ(10) = 2 < Φ(1) = 3 < Φ(2) = 13 / 4`),
the literal step rule outputs `{1}` instead of `{10}` (`literalAlg34Output_not_minimiser` in
`Alg34Counterexample.lean`), whereas tracking the running minimum (`mstMinimiserOutput` in
`ThresholdOptimization.lean`) guarantees global optimality over all `ε ≥ 0` in at most `|V| - 1`
steps (`phiObjective_le_of_mem_mstMinimiserOutput`).
-/

public section

namespace Papers.arxiv_2412_20591

open scoped Matrix

/-! ### Vietoris–Rips graphs, thresholded subgraphs, and MST forest equivalence -/

section VietorisRipsAndMstEquivalence

variable {V : Type*}

/-- Vietoris–Rips simple graph on `V` associated to a distance kernel `d : V → V → ℝ` at scale `ε`,
symmetrized as `u ≠ v ∧ d u v ≤ ε ∧ d v u ≤ ε` so it is a `SimpleGraph` without bundling symmetry
of `d` into the type. For symmetric `d`, adjacency reduces to `u ≠ v ∧ d u v ≤ ε`. -/
def vietorisRipsGraph (d : V → V → ℝ) (ε : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ d u v ≤ ε ∧ d v u ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma vietorisRipsGraph_adj (d : V → V → ℝ) (ε : ℝ) (u v : V) :
    (vietorisRipsGraph d ε).Adj u v ↔ u ≠ v ∧ d u v ≤ ε ∧ d v u ≤ ε := Iff.rfl

/-- For a symmetric kernel `d`, adjacency in `vietorisRipsGraph d ε` is `u ≠ v ∧ d u v ≤ ε`. -/
theorem vietorisRipsGraph_adj_of_symm {d : V → V → ℝ} (hd : ∀ u v, d u v = d v u) (ε : ℝ)
    (u v : V) : (vietorisRipsGraph d ε).Adj u v ↔ u ≠ v ∧ d u v ≤ ε := by
  rw [vietorisRipsGraph_adj, hd v u, and_self]

/-- Monotonicity of `vietorisRipsGraph d ε` in the threshold `ε`. -/
theorem vietorisRipsGraph_mono {d : V → V → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    vietorisRipsGraph d ε₁ ≤ vietorisRipsGraph d ε₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1.trans hε, h.2.2.trans hε⟩

/-- Classical decidability of adjacency in `vietorisRipsGraph`. -/
noncomputable instance instDecidableRelVietorisRipsGraphAdj (d : V → V → ℝ) (ε : ℝ) :
    DecidableRel (vietorisRipsGraph d ε).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Edge-thresholded subgraph of `G` retaining edges of weight at most `ε`, symmetrized so
`SimpleGraph` symmetry holds without bundling symmetry of `w`. -/
def edgeThresholdGraph (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ w u v ≤ ε ∧ w v u ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

@[simp, grind =]
lemma edgeThresholdGraph_adj (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (u v : V) :
    (edgeThresholdGraph G w ε).Adj u v ↔ G.Adj u v ∧ w u v ≤ ε ∧ w v u ≤ ε := Iff.rfl

/-- For symmetric edge weights `w`, adjacency in `edgeThresholdGraph G w ε` is
`G.Adj u v ∧ w u v ≤ ε`. -/
theorem edgeThresholdGraph_adj_of_symm {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ u v, w u v = w v u) (ε : ℝ) (u v : V) :
    (edgeThresholdGraph G w ε).Adj u v ↔ G.Adj u v ∧ w u v ≤ ε := by
  rw [edgeThresholdGraph_adj, hw v u, and_self]

/-- `edgeThresholdGraph G w ε` is always a spanning subgraph of `G`. -/
theorem edgeThresholdGraph_le (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    edgeThresholdGraph G w ε ≤ G :=
  fun _ _ h ↦ h.1

/-- Monotonicity of `edgeThresholdGraph` in the underlying graph. -/
theorem edgeThresholdGraph_mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (w : V → V → ℝ)
    (ε : ℝ) : edgeThresholdGraph G₁ w ε ≤ edgeThresholdGraph G₂ w ε :=
  fun _ _ h ↦ ⟨hle h.1, h.2⟩

/-- Monotonicity of `edgeThresholdGraph G w ε` in the threshold `ε`. -/
theorem edgeThresholdGraph_mono {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    edgeThresholdGraph G w ε₁ ≤ edgeThresholdGraph G w ε₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1.trans hε, h.2.2.trans hε⟩

/-- Classical decidability of adjacency in `edgeThresholdGraph`. -/
noncomputable instance instDecidableRelEdgeThresholdGraphAdj (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) : DecidableRel (edgeThresholdGraph G w ε).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Clusters (connected components) of the Vietoris–Rips graph of `(V, G.weightedDist w)` at
threshold `ε`. -/
abbrev VrCluster (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) : Type _ :=
  (vietorisRipsGraph (G.weightedDist w) ε).ConnectedComponent

/-- Canonical projection mapping each vertex of `G` to its Vietoris–Rips cluster at scale `ε`. -/
@[expose] noncomputable def vrClusterMk (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (v : V) :
    VrCluster G w ε :=
  (vietorisRipsGraph (G.weightedDist w) ε).connectedComponentMk v

lemma vrClusterMk_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (v : V) :
    vrClusterMk G w ε v = (vietorisRipsGraph (G.weightedDist w) ε).connectedComponentMk v := rfl

@[simp, grind =]
lemma vrClusterMk_eq_iff {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ} {u v : V} :
    vrClusterMk G w ε u = vrClusterMk G w ε v ↔
      (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v :=
  SimpleGraph.ConnectedComponent.eq

@[grind =]
lemma mem_vrCluster_supp_iff {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
    (C : VrCluster G w ε) (v : V) : v ∈ C.supp ↔ vrClusterMk G w ε v = C :=
  Iff.rfl

private lemma walkMaxEdge_le_of_vrWalk {d : V → V → ℝ} (hd_nn : ∀ x y, 0 ≤ d x y) {ε : ℝ}
    {u v : V} (p : (vietorisRipsGraph d ε).Walk u v) (hne : ¬ p.Nil) :
    walkMaxEdge d (p.mapLe le_top) ≤ ε := by
  induction p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hne
  | @cons a b c hadj q ih =>
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.map_nil,
        SimpleGraph.Hom.ofLE_apply, walkMaxEdge_cons, walkMaxEdge_nil]
      exact (max_eq_left (hd_nn a b)).trans_le hadj.2.1
    | cons hadj2 q' =>
      simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Hom.ofLE_apply,
        walkMaxEdge_cons]
      exact max_le hadj.2.1 (ih SimpleGraph.Walk.not_nil_cons)

private lemma vr_reachable_of_subdominantUltrametric_le [Finite V] {d : V → V → ℝ}
    (hd : IsFiniteMetricOn d) {ε : ℝ} {u v : V} (hle : subdominantUltrametric d u v ≤ ε) :
    (vietorisRipsGraph d ε).Reachable u v := by
  obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_subdominantUltrametric d u v
  have hp_le : walkMaxEdge d p ≤ ε := hp.trans_le hle
  have hrec : ∀ {a b : V} (q : (⊤ : SimpleGraph V).Walk a b),
      walkMaxEdge d q ≤ ε → (vietorisRipsGraph d ε).Reachable a b := by
    intro a b q hq
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons x y z hadj r ih =>
      rw [walkMaxEdge_cons] at hq
      have hxy_le : d x y ≤ ε := (le_max_left _ _).trans hq
      have hvr : (vietorisRipsGraph d ε).Adj x y :=
        ⟨(SimpleGraph.top_adj x y).mp hadj, hxy_le, (hd.symm y x).trans_le hxy_le⟩
      exact hvr.reachable.trans (ih ((le_max_right _ _).trans hq))
  exact hrec p hp_le

/-- Between distinct points of a finite metric space `(V, d)`, reachability in
`vietorisRipsGraph d ε` is equivalent to `subdominantUltrametric d u v ≤ ε` at arbitrary `ε`. -/
theorem vietorisRipsGraph_reachable_iff_of_ne [Finite V] {d : V → V → ℝ} (hd : IsFiniteMetricOn d)
    {ε : ℝ} {u v : V} (huv : u ≠ v) :
    (vietorisRipsGraph d ε).Reachable u v ↔ subdominantUltrametric d u v ≤ ε := by
  refine ⟨fun ⟨p⟩ ↦ ?_, vr_reachable_of_subdominantUltrametric_le hd⟩
  exact (subdominantUltrametric_le_walkMaxEdge d (p.mapLe le_top)).trans
    (walkMaxEdge_le_of_vrWalk hd.nonneg p (SimpleGraph.Walk.not_nil_of_ne huv))

/-- On a finite metric space `(V, d)` at any nonnegative scale `0 ≤ ε`, reachability in
`vietorisRipsGraph d ε` is equivalent to `subdominantUltrametric d u v ≤ ε`. -/
theorem vietorisRipsGraph_reachable_iff [Finite V] {d : V → V → ℝ} (hd : IsFiniteMetricOn d)
    {ε : ℝ} (hε : 0 ≤ ε) (u v : V) :
    (vietorisRipsGraph d ε).Reachable u v ↔ subdominantUltrametric d u v ≤ ε := by
  by_cases huv : u = v
  · subst huv; simp [hε]
  · exact vietorisRipsGraph_reachable_iff_of_ne hd huv

/-- Every edge of `edgeThresholdGraph G w ε` under nonnegative symmetric weights is also an edge of
`vietorisRipsGraph (G.weightedDist w) ε`. -/
theorem edgeThresholdGraph_le_vietorisRipsGraph {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε : ℝ) :
    edgeThresholdGraph G w ε ≤ vietorisRipsGraph (G.weightedDist w) ε := by
  intro u v hadj
  have hnn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hd_le : G.weightedDist w u v ≤ ε :=
    (SimpleGraph.weightedDist_adj_le hnn hadj.1).trans hadj.2.1
  exact ⟨hadj.1.ne, hd_le, (SimpleGraph.weightedDist_symm hw.symm v u).trans_le hd_le⟩

private lemma edgeThreshold_reachable_of_walkMaxEdge_le {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {ε : ℝ} {u v : V} (p : G.Walk u v)
    (hp : walkMaxEdge w p ≤ ε) : (edgeThresholdGraph G w ε).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hadj q ih =>
    rw [walkMaxEdge_cons] at hp
    have hxy : w x y ≤ ε := (le_max_left _ _).trans hp
    have hadj_thr : (edgeThresholdGraph G w ε).Adj x y :=
      ⟨hadj, hxy, (hw_symm y x).trans_le hxy⟩
    exact hadj_thr.reachable.trans (ih ((le_max_right _ _).trans hp))

/-- For distinct vertices on a finite connected positively weighted graph, reachability in the
Vietoris–Rips graph at arbitrary `ε` is equivalent to `subdominantUltrametric ≤ ε`. -/
theorem vr_reachable_iff_subdominantUltrametric_le_of_ne [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ε : ℝ} {u v : V}
    (huv : u ≠ v) :
    (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v ↔
      subdominantUltrametric (G.weightedDist w) u v ≤ ε :=
  vietorisRipsGraph_reachable_iff_of_ne (isFiniteMetricOn_weightedDist hconn hw) huv

/-- On a finite connected positively weighted graph and `0 ≤ ε`, reachability in the Vietoris–Rips
graph is equivalent to `subdominantUltrametric (G.weightedDist w) u v ≤ ε`. -/
theorem vr_reachable_iff_subdominantUltrametric_le [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 ≤ ε)
    (u v : V) :
    (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v ↔
      subdominantUltrametric (G.weightedDist w) u v ≤ ε :=
  vietorisRipsGraph_reachable_iff (isFiniteMetricOn_weightedDist hconn hw) hε u v

/-- On a finite connected positively weighted graph, Vietoris–Rips reachability coincides at every
threshold `ε` with reachability in the edge-thresholded subgraph `edgeThresholdGraph G w ε`. -/
theorem vr_reachable_iff_edgeThreshold_reachable [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε : ℝ) (u v : V) :
    (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v ↔
      (edgeThresholdGraph G w ε).Reachable u v := by
  refine ⟨fun hreach ↦ ?_, fun hreach ↦ hreach.mono (edgeThresholdGraph_le_vietorisRipsGraph hw ε)⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · have hδ : subdominantUltrametric (G.weightedDist w) u v ≤ ε :=
      (vr_reachable_iff_subdominantUltrametric_le_of_ne hconn hw huv).mp hreach
    obtain ⟨p, -, hp⟩ := exists_isPath_walkMaxEdge_eq_graphSubdominantUltrametric hconn w u v
    rw [graphSubdominantUltrametric_eq_subdominantUltrametric_weightedDist hconn hw] at hp
    exact edgeThreshold_reachable_of_walkMaxEdge_le hw.symm p (hp.trans_le hδ)

/-- **MST Forest Clustering Equivalence**: for any minimum spanning tree `T` of a finite connected
positively weighted graph `(G, w)`, Vietoris–Rips reachability at threshold `ε` coincides with
reachability in the MST forest `edgeThresholdGraph T w ε`. -/
theorem vr_reachable_iff_mst_edgeThreshold_reachable [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) (ε : ℝ) (u v : V) :
    (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v ↔
      (edgeThresholdGraph T w ε).Reachable u v := by
  refine ⟨fun hreach ↦ ?_, fun hreach ↦
    (vr_reachable_iff_edgeThreshold_reachable hconn hw ε u v).mpr
      (hreach.mono (edgeThresholdGraph_mono_graph (isSpanningTree_iff G T |>.mp
        (isMinSpanningTree_iff G w T |>.mp hMST).1).1 w ε))⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · have hδ : subdominantUltrametric (G.weightedDist w) u v ≤ ε :=
      (vr_reachable_iff_subdominantUltrametric_le_of_ne hconn hw huv).mp hreach
    have hT_tree : T.IsTree :=
      (isSpanningTree_iff G T |>.mp (isMinSpanningTree_iff G w T |>.mp hMST).1).2
    obtain ⟨p, hp⟩ := hT_tree.connected.exists_isPath u v
    have hp_max := mst_isPath_walkMaxEdge_eq hconn hw hMST hp
    rw [walkMaxEdge_mapLe] at hp_max
    exact edgeThreshold_reachable_of_walkMaxEdge_le hw.symm p (hp_max.trans_le hδ)

/-- Canonical bijection between `VrCluster G w ε₁` and `VrCluster G w ε₂` whenever the two
Vietoris–Rips graphs have identical reachability relations. -/
@[expose] noncomputable def vrClusterEquivOfReachableEq {G : SimpleGraph V} {w : V → V → ℝ}
    {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) :
    VrCluster G w ε₁ ≃ VrCluster G w ε₂ where
  toFun := Quot.lift (vrClusterMk G w ε₂) fun _ _ h ↦
    vrClusterMk_eq_iff.mpr (hreach ▸ h)
  invFun := Quot.lift (vrClusterMk G w ε₁) fun _ _ h ↦
    vrClusterMk_eq_iff.mpr (hreach.symm ▸ h)
  left_inv := SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl
  right_inv := SimpleGraph.ConnectedComponent.ind fun _ ↦ rfl

@[simp, grind =]
lemma vrClusterEquivOfReachableEq_mk {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) (v : V) :
    vrClusterEquivOfReachableEq hreach (vrClusterMk G w ε₁ v) = vrClusterMk G w ε₂ v := rfl

@[simp, grind =]
lemma vrClusterEquivOfReachableEq_symm {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) :
    (vrClusterEquivOfReachableEq hreach).symm = vrClusterEquivOfReachableEq hreach.symm := rfl

/-- `vrClusterEquivOfReachableEq` preserves the underlying vertex support `.supp` of every
cluster. -/
@[simp, grind =]
theorem vrClusterEquivOfReachableEq_supp {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) (C : VrCluster G w ε₁) :
    (vrClusterEquivOfReachableEq hreach C).supp = C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h u =>
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
    change vrClusterMk G w ε₂ v = vrClusterMk G w ε₂ u ↔
      vrClusterMk G w ε₁ v = vrClusterMk G w ε₁ u
    rw [vrClusterMk_eq_iff, vrClusterMk_eq_iff, hreach]

/-- Equality of MST threshold forests `edgeThresholdGraph T w ε₁ = edgeThresholdGraph T w ε₂`
implies equality of Vietoris–Rips reachability relations. -/
theorem vr_reachable_eq_of_mst_edgeThreshold_eq [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {ε₁ ε₂ : ℝ}
    (hT : edgeThresholdGraph T w ε₁ = edgeThresholdGraph T w ε₂) :
    (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable := by
  ext u v
  rw [vr_reachable_iff_mst_edgeThreshold_reachable hconn hw hMST ε₁ u v,
    vr_reachable_iff_mst_edgeThreshold_reachable hconn hw hMST ε₂ u v, hT]

/-- Canonical support-preserving bijection between `VrCluster G w ε₁` and `VrCluster G w ε₂`
whenever an MST `T` has identical thresholded forests at `ε₁` and `ε₂`. -/
@[expose] noncomputable def vrClusterEquivOfMstThresholdEq [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {ε₁ ε₂ : ℝ}
    (hT : edgeThresholdGraph T w ε₁ = edgeThresholdGraph T w ε₂) :
    VrCluster G w ε₁ ≃ VrCluster G w ε₂ :=
  vrClusterEquivOfReachableEq (vr_reachable_eq_of_mst_edgeThreshold_eq hconn hw hMST hT)

@[simp, grind =]
theorem vrClusterEquivOfMstThresholdEq_supp [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {ε₁ ε₂ : ℝ}
    (hT : edgeThresholdGraph T w ε₁ = edgeThresholdGraph T w ε₂) (C : VrCluster G w ε₁) :
    (vrClusterEquivOfMstThresholdEq hconn hw hMST hT C).supp = C.supp :=
  vrClusterEquivOfReachableEq_supp _ C

end VietorisRipsAndMstEquivalence

/-! ### Induced cluster subgraphs and the inter-cluster quotient graph -/

section ClusterAndQuotientGraphs

variable {V : Type*}

/-- Every Vietoris–Rips cluster `C : VrCluster G w ε` induces a connected subgraph `G.induce C.supp`
because vertices in `C` are joined by walks in `edgeThresholdGraph G w ε ≤ G` that remain inside
`C.supp`. -/
theorem connected_induce_vrCluster [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε : ℝ) (C : VrCluster G w ε) :
    (G.induce C.supp).Connected := by
  let _ : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hvr : (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v :=
    C.reachable_of_mem_supp hu hv
  obtain ⟨p⟩ := (vr_reachable_iff_edgeThreshold_reachable hconn hw ε u v).mp hvr
  have hp_supp : ∀ z ∈ p.support, z ∈ C.supp := fun z hz ↦ by
    have hreach_uz : (edgeThresholdGraph G w ε).Reachable u z :=
      p.reachable_of_mem_support p.start_mem_support hz
    have hvr_uz : (vietorisRipsGraph (G.weightedDist w) ε).Reachable u z :=
      hreach_uz.mono (edgeThresholdGraph_le_vietorisRipsGraph hw ε)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    exact (SimpleGraph.ConnectedComponent.sound hvr_uz).symm.trans hu
  exact ⟨(p.mapLe (edgeThresholdGraph_le G w ε)).induce C.supp fun z hz ↦
    hp_supp z (by simpa using hz)⟩

/-- Restriction of a positive symmetric edge weight `w` to any induced subgraph `G.induce s`
remains a positive symmetric edge weight. -/
theorem isPosEdgeWeight_induce {G : SimpleGraph V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (s : Set V) : (G.induce s).IsPosEdgeWeight (fun x y ↦ w x.1 y.1) :=
  SimpleGraph.isPosEdgeWeight_iff _ _ |>.mpr
    ⟨fun _ _ hadj ↦ hw.pos hadj, fun x y ↦ hw.symm x.1 y.1⟩

/-- Intrinsic graph distance on the subgraph `G.induce C.supp` induced by a Vietoris–Rips cluster
`C : VrCluster G w ε`. -/
@[expose] noncomputable def clusterDist (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C : VrCluster G w ε) : C.supp → C.supp → ℝ :=
  (G.induce C.supp).weightedDist (fun x y ↦ w x.1 y.1)

lemma clusterDist_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (C : VrCluster G w ε) :
    clusterDist G w ε C = (G.induce C.supp).weightedDist (fun x y ↦ w x.1 y.1) := rfl

/-- On a finite connected positively weighted graph, `clusterDist G w ε C` is a finite metric on
`C.supp`. -/
theorem isFiniteMetricOn_clusterDist [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε : ℝ) (C : VrCluster G w ε) :
    IsFiniteMetricOn (clusterDist G w ε C) :=
  isFiniteMetricOn_weightedDist (connected_induce_vrCluster hconn hw ε C)
    (isPosEdgeWeight_induce hw C.supp)

/-- Quotient inter-cluster simple graph `H_ε` on `VrCluster G w ε`, with an edge between distinct
clusters `C ≠ C'` whenever `G` has an edge between representatives in `C.supp` and `C'.supp`. -/
def quotientGraph (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    SimpleGraph (VrCluster G w ε) where
  Adj C C' := C ≠ C' ∧ ∃ u ∈ C.supp, ∃ v ∈ C'.supp, G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, hu, v, hv, hadj⟩ := h.2; ⟨v, hv, u, hu, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma quotientGraph_adj (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C C' : VrCluster G w ε) :
    (quotientGraph G w ε).Adj C C' ↔
      C ≠ C' ∧ ∃ u ∈ C.supp, ∃ v ∈ C'.supp, G.Adj u v := Iff.rfl

/-- Classical decidability of adjacency in `quotientGraph`. -/
noncomputable instance instDecidableRelQuotientGraphAdj (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) : DecidableRel (quotientGraph G w ε).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Whenever `G` is connected, the inter-cluster quotient graph `quotientGraph G w ε` is
connected. -/
theorem connected_quotientGraph {G : SimpleGraph V} (hconn : G.Connected) (w : V → V → ℝ)
    (ε : ℝ) : (quotientGraph G w ε).Connected := by
  let _ : Nonempty V := hconn.nonempty
  refine ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn u v
  have hwalk : ∀ {a b : V}, G.Walk a b →
      (quotientGraph G w ε).Reachable (vrClusterMk G w ε a) (vrClusterMk G w ε b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons x y z hadj r ih =>
      by_cases hC : vrClusterMk G w ε x = vrClusterMk G w ε y
      · exact hC ▸ ih
      · have hadj_q : (quotientGraph G w ε).Adj (vrClusterMk G w ε x) (vrClusterMk G w ε y) :=
          ⟨hC, x, rfl, y, rfl, hadj⟩
        exact hadj_q.reachable.trans ih
  exact hwalk p

/-- Minimum edge weight in `G` between representatives of two adjacent clusters in
`quotientGraph G w ε`, and `0` when the clusters are not adjacent. -/
@[expose] noncomputable def quotientEdgeWeight (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C C' : VrCluster G w ε) : ℝ := by
  classical
  exact if (quotientGraph G w ε).Adj C C' then
    sInf {r : ℝ | ∃ u ∈ C.supp, ∃ v ∈ C'.supp, G.Adj u v ∧ w u v = r}
  else 0

lemma quotientEdgeWeight_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C C' : VrCluster G w ε) :
    quotientEdgeWeight G w ε C C' = by
      classical
      exact if (quotientGraph G w ε).Adj C C' then
        sInf {r : ℝ | ∃ u ∈ C.supp, ∃ v ∈ C'.supp, G.Adj u v ∧ w u v = r}
      else 0 := rfl

@[grind =]
lemma quotientEdgeWeight_of_not_adj {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
    {C C' : VrCluster G w ε} (hnadj : ¬ (quotientGraph G w ε).Adj C C') :
    quotientEdgeWeight G w ε C C' = 0 := by
  simp only [quotientEdgeWeight, hnadj, ↓reduceIte]

@[simp, grind =]
lemma quotientEdgeWeight_self (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C : VrCluster G w ε) : quotientEdgeWeight G w ε C C = 0 :=
  quotientEdgeWeight_of_not_adj ((quotientGraph G w ε).loopless.irrefl C)

/-- On a finite graph, `quotientEdgeWeight G w ε C C'` is bounded above by the weight of every
inter-cluster edge between `C` and `C'`. -/
theorem quotientEdgeWeight_le_of_adj [Finite V] {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
    {C C' : VrCluster G w ε} (hne : C ≠ C') {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C'.supp)
    (hadj : G.Adj u v) : quotientEdgeWeight G w ε C C' ≤ w u v := by
  have hadj_q : (quotientGraph G w ε).Adj C C' := ⟨hne, u, hu, v, hv, hadj⟩
  simp only [quotientEdgeWeight, hadj_q, ↓reduceIte]
  have hfin : {r : ℝ | ∃ a ∈ C.supp, ∃ b ∈ C'.supp, G.Adj a b ∧ w a b = r}.Finite :=
    ((Set.finite_univ : (Set.univ : Set (V × V)).Finite).image fun p ↦ w p.1 p.2).subset
      fun _ ⟨a, _, b, _, _, hr⟩ ↦ ⟨(a, b), Set.mem_univ _, hr⟩
  exact csInf_le hfin.bddBelow ⟨u, hu, v, hv, hadj, rfl⟩

/-- On a finite graph, every edge of `quotientGraph G w ε` attains `quotientEdgeWeight` on a
concrete pair of adjacent vertices `u ∈ C.supp` and `v ∈ C'.supp`. -/
theorem exists_eq_quotientEdgeWeight_of_adj [Finite V] {G : SimpleGraph V} (w : V → V → ℝ)
    {ε : ℝ} {C C' : VrCluster G w ε} (hadj : (quotientGraph G w ε).Adj C C') :
    ∃ u ∈ C.supp, ∃ v ∈ C'.supp, G.Adj u v ∧ w u v = quotientEdgeWeight G w ε C C' := by
  simp only [quotientEdgeWeight, hadj, ↓reduceIte]
  let S : Set ℝ := {r : ℝ | ∃ a ∈ C.supp, ∃ b ∈ C'.supp, G.Adj a b ∧ w a b = r}
  have hS_fin : S.Finite :=
    ((Set.finite_univ : (Set.univ : Set (V × V)).Finite).image fun p ↦ w p.1 p.2).subset
      fun _ ⟨a, _, b, _, _, hr⟩ ↦ ⟨(a, b), Set.mem_univ _, hr⟩
  obtain ⟨u₀, hu₀, v₀, hv₀, hadj₀⟩ := hadj.2
  have hS_ne : S.Nonempty := ⟨w u₀ v₀, u₀, hu₀, v₀, hv₀, hadj₀, rfl⟩
  exact hS_fin.isCompact.sInf_mem hS_ne

/-- Explicit `Finset.inf'` characterization of `quotientEdgeWeight` over inter-cluster edges. -/
theorem quotientEdgeWeight_eq_inf' [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V → V → ℝ) {ε : ℝ} {C C' : VrCluster G w ε}
    (hadj : (quotientGraph G w ε).Adj C C') :
    let E := Finset.univ.filter fun p : V × V ↦ p.1 ∈ C.supp ∧ p.2 ∈ C'.supp ∧ G.Adj p.1 p.2
    have hE : E.Nonempty := by
      obtain ⟨u, hu, v, hv, huv⟩ := hadj.2
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, huv⟩⟩
    quotientEdgeWeight G w ε C C' = E.inf' hE (fun p ↦ w p.1 p.2) := by
  intro E hE
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hE _ fun p hp ↦ ?_
    dsimp [E] at hp
    obtain ⟨-, hu, hv, huv⟩ := Finset.mem_filter.mp hp
    exact quotientEdgeWeight_le_of_adj hadj.1 hu hv huv
  · obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_quotientEdgeWeight_of_adj w hadj
    rw [← heq]
    exact Finset.inf'_le (fun p : V × V ↦ w p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hu, hv, huv⟩)

/-- `quotientEdgeWeight G w ε` is a positive symmetric edge weight on `quotientGraph G w ε`. -/
theorem isPosEdgeWeight_quotientEdgeWeight [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε : ℝ) :
    (quotientGraph G w ε).IsPosEdgeWeight (quotientEdgeWeight G w ε) := by
  refine SimpleGraph.isPosEdgeWeight_iff _ _ |>.mpr ⟨fun C C' hadj ↦ ?_, fun C C' ↦ ?_⟩
  · obtain ⟨u, -, v, -, huv, heq⟩ := exists_eq_quotientEdgeWeight_of_adj w hadj
    exact heq ▸ hw.pos huv
  · by_cases hadj : (quotientGraph G w ε).Adj C C'
    · have hadj' : (quotientGraph G w ε).Adj C' C := hadj.symm
      simp only [quotientEdgeWeight, hadj, hadj', ↓reduceIte]
      congr 1; ext r
      exact ⟨fun ⟨u, hu, v, hv, huv, hr⟩ ↦ ⟨v, hv, u, hu, huv.symm, (hw.symm v u).trans hr⟩,
        fun ⟨v, hv, u, hu, hvu, hr⟩ ↦ ⟨u, hu, v, hv, hvu.symm, (hw.symm u v).trans hr⟩⟩
    · have hnadj' : ¬ (quotientGraph G w ε).Adj C' C := fun h ↦ hadj h.symm
      simp only [quotientEdgeWeight, hadj, hnadj', ↓reduceIte]

/-- Intrinsic inter-cluster distance on `VrCluster G w ε` induced by `quotientGraph G w ε` and
`quotientEdgeWeight G w ε`. -/
@[expose] noncomputable def quotientDist (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    VrCluster G w ε → VrCluster G w ε → ℝ :=
  (quotientGraph G w ε).weightedDist (quotientEdgeWeight G w ε)

lemma quotientDist_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    quotientDist G w ε = (quotientGraph G w ε).weightedDist (quotientEdgeWeight G w ε) := rfl

/-- On a finite connected positively weighted graph, `quotientDist G w ε` is a finite metric on
`VrCluster G w ε`. -/
theorem isFiniteMetricOn_quotientDist [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε : ℝ) :
    IsFiniteMetricOn (quotientDist G w ε) :=
  isFiniteMetricOn_weightedDist (connected_quotientGraph hconn w ε)
    (isPosEdgeWeight_quotientEdgeWeight hw ε)

/-- Every edge of `quotientGraph G w ε` has weight strictly greater than `ε` because its endpoints
belong to distinct Vietoris–Rips clusters. -/
theorem lt_quotientEdgeWeight_of_adj [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {ε : ℝ} {C C' : VrCluster G w ε}
    (hadj : (quotientGraph G w ε).Adj C C') : ε < quotientEdgeWeight G w ε C C' := by
  obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_quotientEdgeWeight_of_adj w hadj
  rw [← heq]
  by_contra! hle
  have hadj_thr : (edgeThresholdGraph G w ε).Adj u v := ⟨huv, hle, (hw.symm v u).trans_le hle⟩
  have hadj_vr : (vietorisRipsGraph (G.weightedDist w) ε).Adj u v :=
    edgeThresholdGraph_le_vietorisRipsGraph hw ε hadj_thr
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu hv
  exact hadj.1 (hu.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj_vr.reachable).trans hv))

end ClusterAndQuotientGraphs

/-! ### Local ultrametric, Parisi operator, objective `Φ(ε)`, and Betti genera -/

section LocalUltrametricParisiAndPhi

variable {V : Type*}

/-- Local ultrametric `δ_ε : V → V → ℝ`: equal to the subdominant ultrametric of the induced
cluster distance `clusterDist` for vertex pairs in the same Vietoris–Rips cluster, and to the
inter-cluster distance `quotientDist` on distinct clusters. -/
@[expose] noncomputable def localUltrametric (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (u v : V) : ℝ := by
  classical
  exact if h : vrClusterMk G w ε u = vrClusterMk G w ε v then
    subdominantUltrametric (clusterDist G w ε (vrClusterMk G w ε u)) ⟨u, rfl⟩ ⟨v, h.symm⟩
  else
    quotientDist G w ε (vrClusterMk G w ε u) (vrClusterMk G w ε v)

lemma localUltrametric_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (u v : V) :
    localUltrametric G w ε u v = by
      classical
      exact if h : vrClusterMk G w ε u = vrClusterMk G w ε v then
        subdominantUltrametric (clusterDist G w ε (vrClusterMk G w ε u)) ⟨u, rfl⟩ ⟨v, h.symm⟩
      else
        quotientDist G w ε (vrClusterMk G w ε u) (vrClusterMk G w ε v) := rfl

@[simp, grind =]
theorem localUltrametric_self (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) (u : V) :
    localUltrametric G w ε u u = 0 := by
  simp [localUltrametric]

/-- On vertices belonging to a common cluster `C`, `localUltrametric G w ε` coincides with
`subdominantUltrametric (clusterDist G w ε C)`. -/
theorem localUltrametric_of_mem_supp {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
    {C : VrCluster G w ε} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    localUltrametric G w ε u v =
      subdominantUltrametric (clusterDist G w ε C) ⟨u, hu⟩ ⟨v, hv⟩ := by
  change vrClusterMk G w ε u = C at hu
  subst hu
  have h : vrClusterMk G w ε u = vrClusterMk G w ε v := hv.symm
  simp [localUltrametric, h]

/-- On vertices in distinct clusters, `localUltrametric G w ε` coincides with `quotientDist`. -/
@[simp, grind =]
theorem localUltrametric_of_ne_cluster {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ} {u v : V}
    (h : vrClusterMk G w ε u ≠ vrClusterMk G w ε v) :
    localUltrametric G w ε u v =
      quotientDist G w ε (vrClusterMk G w ε u) (vrClusterMk G w ε v) := by
  simp [localUltrametric, h]

/-- `localUltrametric G w ε` is symmetric whenever `hw : G.IsPosEdgeWeight w` (on finite `V`). -/
theorem localUltrametric_symm [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε : ℝ) (u v : V) :
    localUltrametric G w ε u v = localUltrametric G w ε v u := by
  by_cases h : vrClusterMk G w ε u = vrClusterMk G w ε v
  · let C := vrClusterMk G w ε u
    have hu : u ∈ C.supp := rfl
    have hv : v ∈ C.supp := h.symm
    rw [localUltrametric_of_mem_supp hu hv, localUltrametric_of_mem_supp hv hu]
    exact subdominantUltrametric_symm
      (SimpleGraph.weightedDist_symm (isPosEdgeWeight_induce hw C.supp).symm) ⟨u, hu⟩ ⟨v, hv⟩
  · rw [localUltrametric_of_ne_cluster h, localUltrametric_of_ne_cluster (Ne.symm h)]
    exact SimpleGraph.weightedDist_symm (isPosEdgeWeight_quotientEdgeWeight hw ε).symm _ _

/-- `localUltrametric G w ε` is everywhere nonnegative on a finite graph with positive symmetric
edge weights. -/
theorem localUltrametric_nonneg [Finite V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε : ℝ) (u v : V) :
    0 ≤ localUltrametric G w ε u v := by
  by_cases h : vrClusterMk G w ε u = vrClusterMk G w ε v
  · simp only [localUltrametric, h, ↓reduceDIte]
    exact subdominantUltrametric_nonneg _ _ _
  · rw [localUltrametric_of_ne_cluster h]
    exact SimpleGraph.weightedDist_nonneg
      (fun _ _ hadj ↦ (isPosEdgeWeight_quotientEdgeWeight hw ε).nonneg hadj) _ _

/-- On a finite connected positively weighted graph and `0 ≤ ε`, `localUltrametric G w ε` satisfies
`IsFiniteMetricOn`. -/
theorem isFiniteMetricOn_localUltrametric [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {ε : ℝ} (hε : 0 ≤ ε) :
    IsFiniteMetricOn (localUltrametric G w ε) := by
  have hdQ := isFiniteMetricOn_quotientDist hconn hw ε
  refine isFiniteMetricOn_iff _ |>.mpr
    ⟨localUltrametric_self G w ε, fun x y hxy ↦ ?_, localUltrametric_symm hw ε, fun x y z ↦ ?_⟩
  · by_cases hC : vrClusterMk G w ε x = vrClusterMk G w ε y
    · let C := vrClusterMk G w ε x
      have hx : x ∈ C.supp := rfl
      have hy : y ∈ C.supp := hC.symm
      rw [localUltrametric_of_mem_supp hx hy]
      exact subdominantUltrametric_pos_of_ne (isFiniteMetricOn_clusterDist hconn hw ε C)
        fun heq ↦ hxy (congrArg Subtype.val heq)
    · rw [localUltrametric_of_ne_cluster hC]
      exact hdQ.pos_of_ne hC
  · by_cases hxz_C : vrClusterMk G w ε x = vrClusterMk G w ε z
    · let C := vrClusterMk G w ε x
      have hx : x ∈ C.supp := rfl
      have hz : z ∈ C.supp := hxz_C.symm
      by_cases hxy_C : vrClusterMk G w ε x = vrClusterMk G w ε y
      · have hy : y ∈ C.supp := hxy_C.symm
        rw [localUltrametric_of_mem_supp hx hz, localUltrametric_of_mem_supp hx hy,
          localUltrametric_of_mem_supp hy hz]
        exact (isUltrametricOn_subdominantUltrametric
          (isFiniteMetricOn_clusterDist hconn hw ε C)).isFiniteMetricOn.triangle _ _ _
      · -- `x, z ∈ C` have intra-cluster ultrametric distance `≤ ε`, whereas `quotientDist > ε`
        have hintra_le : localUltrametric G w ε x z ≤ ε := by
          rw [localUltrametric_of_mem_supp hx hz]
          obtain ⟨p⟩ := (vr_reachable_iff_edgeThreshold_reachable hconn hw ε x z).mp
            (C.reachable_of_mem_supp hx hz)
          have hp_supp : ∀ a ∈ p.support, a ∈ C.supp := fun a ha ↦ by
            have hvr := (p.reachable_of_mem_support p.start_mem_support ha).mono
              (edgeThresholdGraph_le_vietorisRipsGraph hw ε)
            exact (SimpleGraph.ConnectedComponent.sound hvr).symm
          let pC : (G.induce C.supp).Walk ⟨x, hx⟩ ⟨z, hz⟩ :=
            (p.mapLe (edgeThresholdGraph_le G w ε)).induce C.supp fun a ha ↦
              hp_supp a (by simpa using ha)
          have hwalk_le : ∀ {a b : V} (q : (edgeThresholdGraph G w ε).Walk a b)
              (ha : a ∈ C.supp) (hb : b ∈ C.supp)
              (hq : ∀ u ∈ q.support, u ∈ C.supp),
              walkMaxEdge (clusterDist G w ε C)
                ((q.mapLe (edgeThresholdGraph_le G w ε)).induce C.supp
                  fun u hu ↦ hq u (by simpa using hu)) ≤ ε := by
            intro a b q ha hb hq
            induction q with
            | nil => exact hε
            | @cons u₁ u₂ u₃ hadj r ih =>
              have hu₂ : u₂ ∈ C.supp := hq u₂ (List.mem_cons_of_mem _ r.start_mem_support)
              have hq' : ∀ u ∈ r.support, u ∈ C.supp :=
                fun u hu ↦ hq u (List.mem_cons_of_mem _ hu)
              have hadjC : (G.induce C.supp).Adj ⟨u₁, ha⟩ ⟨u₂, hu₂⟩ := hadj.1
              have hd_le : clusterDist G w ε C ⟨u₁, ha⟩ ⟨u₂, hu₂⟩ ≤ ε :=
                (SimpleGraph.weightedDist_adj_le
                  (fun _ _ h ↦ (isPosEdgeWeight_induce hw C.supp).nonneg h) hadjC).trans hadj.2.1
              exact max_le hd_le (ih hu₂ hb hq')
          exact (subdominantUltrametric_le_walkMaxEdge (clusterDist G w ε C)
            (pC.mapLe le_top)).trans (by rw [walkMaxEdge_mapLe]; exact hwalk_le p hx hz hp_supp)
        have hinter_gt : ε < localUltrametric G w ε x y := by
          rw [localUltrametric_of_ne_cluster hxy_C]
          let H := quotientGraph G w ε
          let _ : H.LocallyFinite := fun _ ↦ Fintype.ofFinite _
          have hH_conn := connected_quotientGraph hconn w ε
          have hH_w := isPosEdgeWeight_quotientEdgeWeight hw ε
          have hcomp : CompleteSpace (H.WeightedMetric _ hH_conn hH_w) := by
            rw [SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite]
            exact fun _ _ ↦ Set.toFinite _
          obtain ⟨q, -, hq_wt⟩ := SimpleGraph.exists_isPath_weight_eq_weightedDist_of_complete
            hH_conn hH_w hcomp (vrClusterMk G w ε x) (vrClusterMk G w ε y)
          rw [quotientDist_def, ← hq_wt]
          generalize hCx : vrClusterMk G w ε x = Cx at q
          generalize hCy : vrClusterMk G w ε y = Cy at q
          cases q with
          | nil => exact absurd (hCx.trans hCy.symm) hxy_C
          | cons hadj_q r =>
            rw [SimpleGraph.Walk.weight_cons]
            linarith [lt_quotientEdgeWeight_of_adj hw hadj_q,
              r.weight_nonneg fun _ _ h ↦ hH_w.nonneg h]
        linarith [localUltrametric_nonneg hw ε y z]
    · rw [localUltrametric_of_ne_cluster hxz_C]
      by_cases hxy_C : vrClusterMk G w ε x = vrClusterMk G w ε y
      · have hyz_C : vrClusterMk G w ε y ≠ vrClusterMk G w ε z := fun h ↦ hxz_C (hxy_C.trans h)
        rw [localUltrametric_of_ne_cluster hyz_C, ← hxy_C]
        linarith [localUltrametric_nonneg hw ε x y]
      · by_cases hyz_C : vrClusterMk G w ε y = vrClusterMk G w ε z
        · rw [localUltrametric_of_ne_cluster hxy_C, hyz_C]
          linarith [localUltrametric_nonneg hw ε y z]
        · rw [localUltrametric_of_ne_cluster hxy_C, localUltrametric_of_ne_cluster hyz_C]
          exact hdQ.triangle _ _ _

/-- Hierarchical Parisi Laplacian operator `H_ε` associated to `localUltrametric G w ε` at
exponent `α`. -/
@[expose] noncomputable def parisiOperator [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) : Matrix V V ℝ :=
  distPowerLaplacian (localUltrametric G w ε) α

lemma parisiOperator_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) : parisiOperator G w ε α = distPowerLaplacian (localUltrametric G w ε) α := rfl

/-- Pointwise action `(parisiOperator G w ε α *ᵥ f) v = ∑ u, δ_ε(v, u)^{-α} (f v - f u)`. -/
@[simp, grind =]
theorem parisiOperator_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (f : V → ℝ) (v : V) :
    (parisiOperator G w ε α *ᵥ f) v =
      ∑ u : V, distPowerKernel (localUltrametric G w ε) α v u * (f v - f u) :=
  kernelLaplacian_mulVec (distPowerKernel (localUltrametric G w ε) α) f v

/-- `parisiOperator G w ε α` is symmetric whenever `hw : G.IsPosEdgeWeight w`. -/
theorem isSymm_parisiOperator [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε α : ℝ) : (parisiOperator G w ε α).IsSymm :=
  isSymm_kernelLaplacian (distPowerKernel_symm (localUltrametric_symm hw ε) α)

/-- `parisiOperator G w ε α` is Hermitian whenever `hw : G.IsPosEdgeWeight w`. -/
theorem isHermitian_parisiOperator [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε α : ℝ) : (parisiOperator G w ε α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_parisiOperator hw ε α)

/-- `parisiOperator G w ε α` is positive semidefinite whenever `hw : G.IsPosEdgeWeight w`. -/
theorem posSemidef_parisiOperator [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (ε α : ℝ) : (parisiOperator G w ε α).PosSemidef :=
  posSemidef_kernelLaplacian (distPowerKernel_symm (localUltrametric_symm hw ε) α) fun u v huv ↦ by
    rw [distPowerKernel_of_ne _ α huv]
    exact Real.rpow_nonneg (localUltrametric_nonneg hw ε u v) (-α)

/-- Dominant augmentation factor `τ_C` of a Vietoris–Rips cluster `C`, equal to `0` when `C` is a
singleton. -/
@[expose] noncomputable def clusterAugmentationFactor [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) (C : VrCluster G w ε) : ℝ := by
  classical
  exact dominantAugmentationFactor (clusterDist G w ε C)

lemma clusterAugmentationFactor_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (C : VrCluster G w ε) :
    clusterAugmentationFactor G w ε C = by
      classical
      exact dominantAugmentationFactor (clusterDist G w ε C) := rfl

@[simp]
theorem clusterAugmentationFactor_of_subsingleton [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) (C : VrCluster G w ε) [Subsingleton C.supp] :
    clusterAugmentationFactor G w ε C = 0 := by
  classical
  rw [clusterAugmentationFactor_def]
  exact dominantAugmentationFactor_of_subsingleton (clusterDist G w ε C)

/-- Dominant augmentation factor `τ_{H_ε}` of the inter-cluster quotient distance, equal to `0`
when there is at most one cluster. -/
@[expose] noncomputable def quotientAugmentationFactor [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact dominantAugmentationFactor (quotientDist G w ε)

lemma quotientAugmentationFactor_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    quotientAugmentationFactor G w ε = by
      classical
      exact dominantAugmentationFactor (quotientDist G w ε) := rfl

@[simp]
theorem quotientAugmentationFactor_of_subsingleton [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) [Subsingleton (VrCluster G w ε)] :
    quotientAugmentationFactor G w ε = 0 := by
  classical
  rw [quotientAugmentationFactor_def]
  exact dominantAugmentationFactor_of_subsingleton (quotientDist G w ε)

/-- Augmentation objective `Φ(ε) = |τ_{H_ε} - 1|^2 + ∑_C |τ_C - 1|^2`, defined without leaking
decidability assumptions into public signatures. -/
@[expose] noncomputable def phiObjective [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) : ℝ := by
  classical
  exact |quotientAugmentationFactor G w ε - 1| ^ 2 +
    ∑ C : VrCluster G w ε, |clusterAugmentationFactor G w ε C - 1| ^ 2

lemma phiObjective_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    phiObjective G w ε = by
      classical
      exact |quotientAugmentationFactor G w ε - 1| ^ 2 +
        ∑ C : VrCluster G w ε, |clusterAugmentationFactor G w ε C - 1| ^ 2 := rfl

/-- Formula for `phiObjective` under any `Fintype (VrCluster G w ε)` instance. -/
theorem phiObjective_eq [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] :
    phiObjective G w ε = |quotientAugmentationFactor G w ε - 1| ^ 2 +
      ∑ C : VrCluster G w ε, |clusterAugmentationFactor G w ε C - 1| ^ 2 := by
  rw [phiObjective_def]
  congr 1
  exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ ↦ rfl

/-- `phiObjective G w ε` is nonnegative for all `ε : ℝ`. -/
theorem phiObjective_nonneg [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    0 ≤ phiObjective G w ε := by
  classical
  rw [phiObjective_eq]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma subdominantUltrametric_congr_equiv {X₁ X₂ : Type*} (f : X₁ ≃ X₂)
    {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ} (hd : ∀ x y, d₁ x y = d₂ (f x) (f y))
    (x y : X₁) : subdominantUltrametric d₁ x y = subdominantUltrametric d₂ (f x) (f y) := by
  let iso : (⊤ : SimpleGraph X₁) ≃g (⊤ : SimpleGraph X₂) :=
    ⟨f, by simp [SimpleGraph.top_adj, f.injective.eq_iff]⟩
  have hwalk : ∀ {a b : X₁} (p : (⊤ : SimpleGraph X₁).Walk a b),
      walkMaxEdge d₂ (p.map iso.toHom) = walkMaxEdge d₁ p := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v _ _ _ ih =>
      simp only [SimpleGraph.Walk.map_cons, walkMaxEdge_cons, hd, ih]
      rfl
  have hwalk_symm : ∀ {a b : X₂} (p : (⊤ : SimpleGraph X₂).Walk a b),
      walkMaxEdge d₁ (p.map iso.symm.toHom) = walkMaxEdge d₂ p := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v _ _ _ ih =>
      have hfu : f (iso.symm.toHom u) = u := f.apply_symm_apply u
      have hfv : f (iso.symm.toHom v) = v := f.apply_symm_apply v
      simp only [SimpleGraph.Walk.map_cons, walkMaxEdge_cons, hd, hfu, hfv]
      rw [ih]
  rw [subdominantUltrametric_def, subdominantUltrametric_def]
  congr 1; ext r
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.map iso.toHom, (hwalk p).trans hp⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  have hx : iso.symm.toHom (f x) = x := f.left_inv x
  have hy : iso.symm.toHom (f y) = y := f.left_inv y
  refine ⟨(q.map iso.symm.toHom).copy hx hy, ?_⟩
  rw [walkMaxEdge_copy]
  exact (hwalk_symm q).trans hq

private lemma dominantAugmentationFactor_congr_equiv {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (f : X₁ ≃ X₂) {d₁ : X₁ → X₁ → ℝ} {d₂ : X₂ → X₂ → ℝ}
    (hd : ∀ x y, d₁ x y = d₂ (f x) (f y)) :
    dominantAugmentationFactor d₁ = dominantAugmentationFactor d₂ := by
  by_cases hnt : Nontrivial X₁
  · have : Nontrivial X₂ := f.injective.nontrivial
    refine le_antisymm (dominantAugmentationFactor_le d₁ fun x y hxy ↦ ?_)
      (dominantAugmentationFactor_le d₂ fun x y hxy ↦ ?_)
    · rw [hd x y, subdominantUltrametric_congr_equiv f hd x y]
      exact le_dominantAugmentationFactor_of_ne d₂ (f.injective.ne hxy)
    · rw [← f.apply_symm_apply x, ← f.apply_symm_apply y, ← hd (f.symm x) (f.symm y),
        ← subdominantUltrametric_congr_equiv f hd (f.symm x) (f.symm y)]
      exact le_dominantAugmentationFactor_of_ne d₁ (f.symm.injective.ne hxy)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let _ : Subsingleton X₂ := f.symm.subsingleton
    rw [dominantAugmentationFactor_of_subsingleton, dominantAugmentationFactor_of_subsingleton]

private lemma weightedDist_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (φ : H₁ ≃g H₂) {w₁ : W₁ → W₁ → ℝ} {w₂ : W₂ → W₂ → ℝ}
    (hw : ∀ ⦃x y⦄, H₁.Adj x y → w₁ x y = w₂ (φ x) (φ y)) (x y : W₁) :
    H₁.weightedDist w₁ x y = H₂.weightedDist w₂ (φ x) (φ y) := by
  have hwalk : ∀ {a b : W₁} (p : H₁.Walk a b), (p.map φ.toHom).weight w₂ = p.weight w₁ := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj _ ih => simp [ih, hw hadj]
  have hwalk_symm : ∀ {a b : W₂} (p : H₂.Walk a b),
      (p.map φ.symm.toHom).weight w₁ = p.weight w₂ := by
    intro a b p
    induction p with
    | nil => simp
    | @cons u v _ hadj _ ih =>
      have hadj₁ : H₁.Adj (φ.symm u) (φ.symm v) := φ.symm.map_rel_iff.mpr hadj
      have hweq := hw hadj₁
      rw [φ.apply_symm_apply u, φ.apply_symm_apply v] at hweq
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.weight_cons, ih]
      exact congrArg (· + _) hweq
  rw [SimpleGraph.weightedDist_def, SimpleGraph.weightedDist_def]
  congr 1; ext r
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.map φ.toHom, (hwalk p).trans hp⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  have hx : φ.symm.toHom (φ x) = x := φ.left_inv x
  have hy : φ.symm.toHom (φ y) = y := φ.left_inv y
  have hcopy : ∀ {u' v' : W₁} (r : H₁.Walk u' v') (hu : u' = x) (hv : v' = y),
      (r.copy hu hv).weight w₁ = r.weight w₁ := by
    rintro _ _ r rfl rfl; rfl
  exact ⟨(q.map φ.symm.toHom).copy hx hy, (hcopy _ hx hy).trans ((hwalk_symm q).trans hq)⟩

/-- Graph isomorphism between `quotientGraph G w ε₁` and `quotientGraph G w ε₂` induced by
identical Vietoris–Rips reachability relations. -/
noncomputable def quotientGraphIsoOfReachableEq {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) :
    quotientGraph G w ε₁ ≃g quotientGraph G w ε₂ where
  toEquiv := vrClusterEquivOfReachableEq hreach
  map_rel_iff' {C C'} := by
    simp [quotientGraph_adj, (vrClusterEquivOfReachableEq hreach).injective.eq_iff,
      vrClusterEquivOfReachableEq_supp]

/-- Invariance of `phiObjective G w ε` whenever `ε₁` and `ε₂` induce the same Vietoris–Rips vertex
reachability relation. -/
theorem phiObjective_congr_of_reachable_eq [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    {ε₁ ε₂ : ℝ} (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) :
    phiObjective G w ε₁ = phiObjective G w ε₂ := by
  classical
  let e := vrClusterEquivOfReachableEq hreach
  have hQ_wt : ∀ ⦃C C' : VrCluster G w ε₁⦄, (quotientGraph G w ε₁).Adj C C' →
      quotientEdgeWeight G w ε₁ C C' = quotientEdgeWeight G w ε₂ (e C) (e C') := by
    intro C C' hadj
    have hadj₂ : (quotientGraph G w ε₂).Adj (e C) (e C') :=
      (quotientGraphIsoOfReachableEq hreach).map_rel_iff.mpr hadj
    simp only [quotientEdgeWeight, hadj, hadj₂, ↓reduceIte, e, vrClusterEquivOfReachableEq_supp]
  have hQ_dist : ∀ C C' : VrCluster G w ε₁,
      quotientDist G w ε₁ C C' = quotientDist G w ε₂ (e C) (e C') :=
    weightedDist_congr_iso (quotientGraphIsoOfReachableEq hreach) hQ_wt
  have hQ_tau : quotientAugmentationFactor G w ε₁ = quotientAugmentationFactor G w ε₂ := by
    rw [quotientAugmentationFactor_def, quotientAugmentationFactor_def]
    exact dominantAugmentationFactor_congr_equiv e hQ_dist
  have hC_tau : ∀ C : VrCluster G w ε₁,
      clusterAugmentationFactor G w ε₁ C = clusterAugmentationFactor G w ε₂ (e C) := by
    intro C
    have hsupp : (e C).supp = C.supp := vrClusterEquivOfReachableEq_supp hreach C
    let fC : C.supp ≃ (e C).supp := Equiv.subtypeEquivRight fun x ↦ by simp [hsupp]
    let isoC : G.induce C.supp ≃g G.induce (e C).supp :=
      { toEquiv := fC, map_rel_iff' := Iff.rfl }
    have hdistC : ∀ x y : C.supp,
        clusterDist G w ε₁ C x y = clusterDist G w ε₂ (e C) (fC x) (fC y) :=
      weightedDist_congr_iso isoC fun _ _ _ ↦ rfl
    rw [clusterAugmentationFactor_def, clusterAugmentationFactor_def]
    exact dominantAugmentationFactor_congr_equiv fC hdistC
  rw [phiObjective_eq, phiObjective_eq, hQ_tau, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by rw [hC_tau C]

/-- Invariance of `phiObjective G w ε` whenever an MST `T` has identical thresholded forests at
`ε₁` and `ε₂`. -/
theorem phiObjective_congr_of_mst_edgeThreshold_eq [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {ε₁ ε₂ : ℝ}
    (hT : edgeThresholdGraph T w ε₁ = edgeThresholdGraph T w ε₂) :
    phiObjective G w ε₁ = phiObjective G w ε₂ :=
  phiObjective_congr_of_reachable_eq (vr_reachable_eq_of_mst_edgeThreshold_eq hconn hw hMST hT)

/-- Invariance of `localUltrametric G w ε` under identical Vietoris–Rips reachability relations. -/
theorem localUltrametric_congr_of_reachable_eq {G : SimpleGraph V} {w : V → V → ℝ} {ε₁ ε₂ : ℝ}
    (hreach : (vietorisRipsGraph (G.weightedDist w) ε₁).Reachable =
      (vietorisRipsGraph (G.weightedDist w) ε₂).Reachable) (u v : V) :
    localUltrametric G w ε₁ u v = localUltrametric G w ε₂ u v := by
  let e := vrClusterEquivOfReachableEq hreach
  have hQ_wt : ∀ ⦃C C' : VrCluster G w ε₁⦄, (quotientGraph G w ε₁).Adj C C' →
      quotientEdgeWeight G w ε₁ C C' = quotientEdgeWeight G w ε₂ (e C) (e C') := by
    intro C C' hadj
    have hadj₂ : (quotientGraph G w ε₂).Adj (e C) (e C') :=
      (quotientGraphIsoOfReachableEq hreach).map_rel_iff.mpr hadj
    simp only [quotientEdgeWeight, hadj, hadj₂, ↓reduceIte, e, vrClusterEquivOfReachableEq_supp]
  have hQ_dist : ∀ C C' : VrCluster G w ε₁,
      quotientDist G w ε₁ C C' = quotientDist G w ε₂ (e C) (e C') :=
    weightedDist_congr_iso (quotientGraphIsoOfReachableEq hreach) hQ_wt
  by_cases hC₁ : vrClusterMk G w ε₁ u = vrClusterMk G w ε₁ v
  · have hC₂ : vrClusterMk G w ε₂ u = vrClusterMk G w ε₂ v := by
      rw [vrClusterMk_eq_iff, ← hreach, ← vrClusterMk_eq_iff]; exact hC₁
    let C₁ := vrClusterMk G w ε₁ u
    let C₂ := vrClusterMk G w ε₂ u
    have heC : e C₁ = C₂ := rfl
    have hsupp : C₁.supp = C₂.supp := (heC ▸ vrClusterEquivOfReachableEq_supp hreach C₁).symm
    let fC : C₁.supp ≃ C₂.supp := Equiv.subtypeEquivRight fun x ↦ by simp [hsupp]
    let isoC : G.induce C₁.supp ≃g G.induce C₂.supp :=
      { toEquiv := fC, map_rel_iff' := Iff.rfl }
    have hdistC : ∀ x y : C₁.supp,
        clusterDist G w ε₁ C₁ x y = clusterDist G w ε₂ C₂ (fC x) (fC y) :=
      weightedDist_congr_iso isoC fun _ _ _ ↦ rfl
    rw [localUltrametric_of_mem_supp (C := C₁) rfl hC₁.symm,
      localUltrametric_of_mem_supp (C := C₂) rfl hC₂.symm]
    exact subdominantUltrametric_congr_equiv fC hdistC ⟨u, rfl⟩ ⟨v, hC₁.symm⟩
  · have hC₂ : vrClusterMk G w ε₂ u ≠ vrClusterMk G w ε₂ v := by
      rw [ne_eq, vrClusterMk_eq_iff, ← hreach, ← vrClusterMk_eq_iff]; exact hC₁
    rw [localUltrametric_of_ne_cluster hC₁, localUltrametric_of_ne_cluster hC₂]
    exact hQ_dist (vrClusterMk G w ε₁ u) (vrClusterMk G w ε₁ v)

/-- Diameter `max_{u, v} G.weightedDist w u v` of a finite weighted graph (`0` if `V` is empty). -/
@[expose] noncomputable def graphDiameter [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset (V × V)).Nonempty then
    Finset.univ.sup' h (fun p ↦ G.weightedDist w p.1 p.2)
  else 0

lemma graphDiameter_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) :
    graphDiameter G w = by
      classical
      exact if h : (Finset.univ : Finset (V × V)).Nonempty then
        Finset.univ.sup' h (fun p ↦ G.weightedDist w p.1 p.2)
      else 0 := rfl

/-- Every pairwise weighted distance is bounded above by `graphDiameter G w`. -/
theorem weightedDist_le_graphDiameter [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (u v : V) : G.weightedDist w u v ≤ graphDiameter G w := by
  classical
  rw [graphDiameter_def]
  split_ifs with h
  · exact Finset.le_sup' (f := fun p : V × V ↦ G.weightedDist w p.1 p.2) (Finset.mem_univ (u, v))
  · exact absurd ⟨(u, v), Finset.mem_univ _⟩ h

/-- `graphDiameter G w` is nonnegative under nonnegative edge weights. -/
theorem graphDiameter_nonneg [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : 0 ≤ graphDiameter G w := by
  classical
  rw [graphDiameter_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (SimpleGraph.weightedDist_nonneg (fun _ _ hadj ↦ hw.nonneg hadj) p.1 p.2).trans
      (Finset.le_sup' (f := fun q : V × V ↦ G.weightedDist w q.1 q.2) hp)
  · exact le_rfl

/-- At `ε = 0` on a finite connected positively weighted graph, every cluster is a singleton and
`phiObjective G w 0 = |V| + |τ(d_G) - 1|^2`. -/
theorem phiObjective_zero [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    phiObjective G w 0 =
      (Fintype.card V : ℝ) + |dominantAugmentationFactor (G.weightedDist w) - 1| ^ 2 := by
  classical
  have hd := isFiniteMetricOn_weightedDist hconn hw
  have hvr_bot : vietorisRipsGraph (G.weightedDist w) 0 = ⊥ := by
    ext u v
    simp only [vietorisRipsGraph_adj_of_symm hd.symm, SimpleGraph.bot_adj, iff_false, not_and,
      not_le]
    exact fun huv ↦ hd.pos_of_ne huv
  have hbij : Function.Bijective (vrClusterMk G w 0) := by
    refine ⟨fun u v h ↦ ?_, SimpleGraph.ConnectedComponent.ind fun u ↦ ⟨u, rfl⟩⟩
    rw [vrClusterMk_eq_iff, hvr_bot, SimpleGraph.reachable_bot] at h
    exact h
  let eqv : V ≃ VrCluster G w 0 := Equiv.ofBijective (vrClusterMk G w 0) hbij
  have heqv_apply : ∀ u : V, eqv u = vrClusterMk G w 0 u := fun _ ↦ rfl
  have hsupp_eq : ∀ u : V, (eqv u).supp = {u} := fun u ↦ by
    ext v
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    change vrClusterMk G w 0 v = eqv u ↔ v = u
    rw [← heqv_apply v, eqv.injective.eq_iff]
  let isoG : G ≃g quotientGraph G w 0 :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        simp only [quotientGraph_adj, hsupp_eq, Set.mem_singleton_iff, exists_eq_left]
        exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨fun heq ↦ hadj.ne (eqv.injective heq), hadj⟩⟩ }
  have hQ_wt : ∀ ⦃u v : V⦄, G.Adj u v → w u v = quotientEdgeWeight G w 0 (eqv u) (eqv v) := by
    intro u v hadj
    have hadjQ : (quotientGraph G w 0).Adj (eqv u) (eqv v) := isoG.map_rel_iff.mpr hadj
    simp only [quotientEdgeWeight, hadjQ, ↓reduceIte, hsupp_eq, Set.mem_singleton_iff,
      exists_eq_left, hadj, true_and]
    have hset : {r : ℝ | w u v = r} = {w u v} := by ext r; simp [eq_comm]
    rw [hset, csInf_singleton]
  have hQ_dist : ∀ u v : V, G.weightedDist w u v = quotientDist G w 0 (eqv u) (eqv v) :=
    weightedDist_congr_iso isoG hQ_wt
  have hQ_tau :
      quotientAugmentationFactor G w 0 = dominantAugmentationFactor (G.weightedDist w) := by
    rw [quotientAugmentationFactor_def]
    exact (dominantAugmentationFactor_congr_equiv eqv hQ_dist).symm
  have hC_zero : ∀ C : VrCluster G w 0, clusterAugmentationFactor G w 0 C = 0 := fun C ↦ by
    obtain ⟨u, rfl⟩ := eqv.surjective C
    let _ : Subsingleton (eqv u).supp := by
      rw [hsupp_eq u]; infer_instance
    exact clusterAugmentationFactor_of_subsingleton G w 0 (eqv u)
  rw [phiObjective_eq, hQ_tau, ← eqv.sum_comp]
  simp only [hC_zero, zero_sub, abs_neg, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, add_comm]

/-- Whenever `vietorisRipsGraph (G.weightedDist w) ε` is connected (a single cluster `V`),
`phiObjective G w ε = 1 + |τ(d_G) - 1|^2`. -/
theorem phiObjective_of_vr_connected [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
    (hvr_conn : (vietorisRipsGraph (G.weightedDist w) ε).Connected) :
    phiObjective G w ε = 1 + |dominantAugmentationFactor (G.weightedDist w) - 1| ^ 2 := by
  classical
  let _ : Nonempty V := hvr_conn.nonempty
  let _ : Subsingleton (VrCluster G w ε) :=
    SimpleGraph.subsingleton_connectedComponent_iff.mpr hvr_conn.preconnected
  obtain ⟨v₀⟩ := hvr_conn.nonempty
  let C₀ : VrCluster G w ε := vrClusterMk G w ε v₀
  have huniq : ∀ C : VrCluster G w ε, C = C₀ := fun C ↦ Subsingleton.elim C C₀
  have huniv_C : (Finset.univ : Finset (VrCluster G w ε)) = {C₀} := by
    ext C; simp [huniq C]
  have hsupp_univ : C₀.supp = Set.univ := by
    ext u
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact vrClusterMk_eq_iff.mpr (hvr_conn u v₀)
  let eqvV : C₀.supp ≃ V :=
    (Equiv.subtypeEquivRight fun x ↦ by simp [hsupp_univ]).trans (Equiv.Set.univ V)
  let isoV : G.induce C₀.supp ≃g G := { toEquiv := eqvV, map_rel_iff' := Iff.rfl }
  have hdistV : ∀ x y : C₀.supp,
      clusterDist G w ε C₀ x y = G.weightedDist w (eqvV x) (eqvV y) :=
    weightedDist_congr_iso isoV fun _ _ _ ↦ rfl
  have hC₀_tau :
      clusterAugmentationFactor G w ε C₀ = dominantAugmentationFactor (G.weightedDist w) := by
    rw [clusterAugmentationFactor_def]
    exact dominantAugmentationFactor_congr_equiv eqvV hdistV
  rw [phiObjective_eq, quotientAugmentationFactor_of_subsingleton, huniv_C, Finset.sum_singleton,
    hC₀_tau]
  norm_num

/-- At `ε = graphDiameter G w` on a finite connected graph, `phiObjective` evaluates to
`1 + |τ(d_G) - 1|^2`. -/
theorem phiObjective_graphDiameter [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    phiObjective G w (graphDiameter G w) =
      1 + |dominantAugmentationFactor (G.weightedDist w) - 1| ^ 2 := by
  let _ : Nonempty V := hconn.nonempty
  have hd := isFiniteMetricOn_weightedDist hconn hw
  have hvr_conn : (vietorisRipsGraph (G.weightedDist w) (graphDiameter G w)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ((vietorisRipsGraph_adj_of_symm hd.symm _ u v).mpr
        ⟨huv, weightedDist_le_graphDiameter G w u v⟩)
  exact phiObjective_of_vr_connected hvr_conn

/-- On any nontrivial finite connected positively weighted graph, collapsing to a single cluster at
`graphDiameter G w` strictly improves `phiObjective` over the all-singleton threshold `ε = 0`:
`Φ(diam) = 1 + |τ - 1|^2 < |V| + |τ - 1|^2 = Φ(0)`. -/
theorem phiObjective_graphDiameter_lt_zero [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    phiObjective G w (graphDiameter G w) < phiObjective G w 0 := by
  rw [phiObjective_graphDiameter hconn hw, phiObjective_zero hconn hw]
  have hcard : (1 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  linarith

/-- First Betti number (cyclomatic number) `|E(H)| + |π₀(H)| - |W|` of a finite simple graph `H`. -/
@[expose] noncomputable def firstBettiNumber {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ := by
  classical
  exact H.edgeFinset.card + Fintype.card H.ConnectedComponent - Fintype.card W

lemma firstBettiNumber_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    firstBettiNumber H = by
      classical
      exact H.edgeFinset.card + Fintype.card H.ConnectedComponent - Fintype.card W := rfl

/-- Exact Euler identity guarding natural-number subtraction in `firstBettiNumber`:
`firstBettiNumber H + |W| = |E(H)| + |π₀(H)|`. -/
theorem firstBettiNumber_add_card_eq {W : Type*} [Fintype W] (H : SimpleGraph W) :
    firstBettiNumber H + Fintype.card W = by
      classical
      exact H.edgeFinset.card + Fintype.card H.ConnectedComponent := by
  classical
  rw [firstBettiNumber_def]
  have hle : Fintype.card W ≤ H.edgeFinset.card + Fintype.card H.ConnectedComponent := by
    have hv : ∑ c : H.ConnectedComponent, c.supp.ncard = Fintype.card W := by
      simpa [Nat.card_eq_fintype_card] using H.sum_connectedComponent_ncard_supp
    have he : ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = H.edgeFinset.card := by
      rw [H.sum_connectedComponent_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset]
    have hcomp_le : ∀ c : H.ConnectedComponent,
        c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 := fun c ↦ by
      obtain ⟨Tc, hTc_le, hTc_tree⟩ := c.connected_toSimpleGraph.exists_isTree_le
      have htree_eq : Tc.edgeSet.ncard + 1 = c.supp.ncard := by
        simpa [SimpleGraph.ConnectedComponent.ncard_supp] using hTc_tree.ncard_edgeSet_add_one
      have hmono : Tc.edgeSet.ncard ≤ c.toSimpleGraph.edgeSet.ncard :=
        Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTc_le) (Set.toFinite _)
      omega
    calc Fintype.card W = ∑ c : H.ConnectedComponent, c.supp.ncard := hv.symm
      _ ≤ ∑ c : H.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) :=
          Finset.sum_le_sum fun c _ ↦ hcomp_le c
      _ = H.edgeFinset.card + Fintype.card H.ConnectedComponent := by
          rw [Finset.sum_add_distrib, he, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- Every tree has first Betti number `0`. -/
@[simp]
theorem firstBettiNumber_eq_zero_of_isTree {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.IsTree) : firstBettiNumber H = 0 := by
  classical
  have hadd := firstBettiNumber_add_card_eq H
  have hc : Fintype.card H.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr hH.connected
  have he : H.edgeFinset.card + 1 = Fintype.card W := by
    rw [← Set.ncard_coe_finset H.edgeFinset, SimpleGraph.coe_edgeFinset,
      ← Nat.card_eq_fintype_card]
    exact hH.ncard_edgeSet_add_one
  omega

/-- First Betti number (skeleton genus) of the inter-cluster quotient graph
`quotientGraph G w ε`. -/
@[expose] noncomputable def quotientBettiGenus [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε : ℝ) : ℕ :=
  firstBettiNumber (quotientGraph G w ε)

lemma quotientBettiGenus_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ) :
    quotientBettiGenus G w ε = firstBettiNumber (quotientGraph G w ε) := rfl

/-- Ordered-eigenvalue spectral distance `max_k |λ_k(A) - λ_k(B)|` between two real Hermitian
matrices (`0` on an empty index type). -/
@[expose] noncomputable def hermitianSpectralDist {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Fintype.card n))).Nonempty then
    Finset.univ.sup' h fun k ↦ |ascEigenvalues hA k - ascEigenvalues hB k|
  else 0

lemma hermitianSpectralDist_def {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hermitianSpectralDist hA hB =
      if h : (Finset.univ : Finset (Fin (Fintype.card n))).Nonempty then
        Finset.univ.sup' h fun k ↦ |ascEigenvalues hA k - ascEigenvalues hB k|
      else 0 := rfl

/-- Spectral distance between the Parisi operator `H_ε` and the graph-distance Laplacian `L₀` at
exponent `α`. -/
@[expose] noncomputable def parisiSpectralDist [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ) : ℝ :=
  hermitianSpectralDist (isHermitian_parisiOperator hw ε α)
    (isHermitian_distPowerLaplacian (isFiniteMetricOn_weightedDist hconn hw) α)

lemma parisiSpectralDist_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ) :
    parisiSpectralDist hconn hw ε α =
      hermitianSpectralDist (isHermitian_parisiOperator hw ε α)
        (isHermitian_distPowerLaplacian (isFiniteMetricOn_weightedDist hconn hw) α) := rfl

/-- `g : ℕ` is an optimal augmentation genus for `(G, w)` if `g = quotientBettiGenus G w ε` at some
threshold `0 ≤ ε` globally minimizing `phiObjective G w` over `[0, ∞)`. -/
@[expose] def IsOptimalAugmentationGenus [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (g : ℕ) : Prop :=
  ∃ ε : ℝ, 0 ≤ ε ∧ (∀ ε' : ℝ, 0 ≤ ε' → phiObjective G w ε ≤ phiObjective G w ε') ∧
    quotientBettiGenus G w ε = g

lemma isOptimalAugmentationGenus_def [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (g : ℕ) :
    IsOptimalAugmentationGenus G w g =
      (∃ ε : ℝ, 0 ≤ ε ∧ (∀ ε' : ℝ, 0 ≤ ε' → phiObjective G w ε ≤ phiObjective G w ε') ∧
        quotientBettiGenus G w ε = g) := rfl

lemma isOptimalAugmentationGenus_iff [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (g : ℕ) :
    IsOptimalAugmentationGenus G w g ↔
      ∃ ε : ℝ, 0 ≤ ε ∧ (∀ ε' : ℝ, 0 ≤ ε' → phiObjective G w ε ≤ phiObjective G w ε') ∧
        quotientBettiGenus G w ε = g := Iff.rfl

/-- `g : ℕ` is an optimal Mumford curve genus for `(G, w)` at exponent `α` if
`g = quotientBettiGenus G w ε` at some threshold `0 ≤ ε` globally minimizing `parisiSpectralDist`
over `[0, ∞)`. -/
@[expose] def IsOptimalMumfordCurveGenus [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (α : ℝ) (g : ℕ) : Prop :=
  ∃ ε : ℝ, 0 ≤ ε ∧
    (∀ ε' : ℝ, 0 ≤ ε' → parisiSpectralDist hconn hw ε α ≤ parisiSpectralDist hconn hw ε' α) ∧
    quotientBettiGenus G w ε = g

lemma isOptimalMumfordCurveGenus_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (α : ℝ) (g : ℕ) :
    IsOptimalMumfordCurveGenus hconn hw α g =
      (∃ ε : ℝ, 0 ≤ ε ∧
        (∀ ε' : ℝ, 0 ≤ ε' → parisiSpectralDist hconn hw ε α ≤ parisiSpectralDist hconn hw ε' α) ∧
        quotientBettiGenus G w ε = g) := rfl

lemma isOptimalMumfordCurveGenus_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (α : ℝ) (g : ℕ) :
    IsOptimalMumfordCurveGenus hconn hw α g ↔
      ∃ ε : ℝ, 0 ≤ ε ∧
        (∀ ε' : ℝ, 0 ≤ ε' → parisiSpectralDist hconn hw ε α ≤ parisiSpectralDist hconn hw ε' α) ∧
        quotientBettiGenus G w ε = g := Iff.rfl

end LocalUltrametricParisiAndPhi

end Papers.arxiv_2412_20591
