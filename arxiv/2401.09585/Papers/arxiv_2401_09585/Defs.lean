module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $0$-Extension with Steiner Nodes

This module formalizes the core definitions of the $0$-Extension with Steiner Nodes problem
(`0EwSN`), its semi-metric linear programming relaxation (`LP-Metric`), the integrality gap
$\textsf{IG}_f(k)$, and weighted graph girth and diameter from Yu Chen and Zihan Tan, *Lower Bounds
on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`, Sections 1–3).

## Main definitions

* `Papers.arxiv_2401_09585.SemiMetric`: a real-valued semi-metric (pseudometric) on a type.
* `Papers.arxiv_2401_09585.ZeroExtInstance`: an edge-weighted graph `(G, c)` with a terminal set
  `T` and a metric `D` on `T`.
* `Papers.arxiv_2401_09585.LpMetricSolution`, `Papers.arxiv_2401_09585.lpOpt`: feasible
  solutions and optimum of `LP-Metric`.
* `Papers.arxiv_2401_09585.SteinerSolution`, `Papers.arxiv_2401_09585.steinerOpt`: feasible
  `0EwSN` solutions `(ℱ, δ)` and optimum subject to cluster-count bound `m`.
* `Papers.arxiv_2401_09585.integralityGap`: the worst-case integrality gap `IG_f(k)` over
  instances with at most `k` terminals.
* `Papers.arxiv_2401_09585.weightedGirth`, `Papers.arxiv_2401_09585.weightedDiam`: weighted
  girth and diameter of a `SimpleGraph.WeightedGraph`.

## Main results

* `Papers.arxiv_2401_09585.SteinerSolution.lpOpt_le_cost`: `LP-Metric` relaxes `0EwSN`.
* `Papers.arxiv_2401_09585.steinerOpt_le_mul_lpOpt`: finite upper bound `steinerOpt I m ≤
  (24 * |T| + 1) * lpOpt I`, ensuring `integralityGap` is bounded above.
* `Papers.arxiv_2401_09585.le_integralityGap_of_instance`: lower-bound introduction principle for
  `integralityGap`.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph

/-! ### Semi-metrics -/

/-- A real-valued semi-metric (pseudometric) on a type `α`. -/
@[ext]
structure SemiMetric (α : Type*) where
  /-- The distance function. -/
  dist : α → α → ℝ
  /-- Distances are nonnegative. -/
  dist_nonneg : ∀ x y, 0 ≤ dist x y
  /-- Self-distances vanish. -/
  dist_self : ∀ x, dist x x = 0
  /-- Distances are symmetric. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace SemiMetric

variable {α β : Type*}

/-- A semi-metric is a genuine metric if distinct points have nonzero distance. -/
def IsMetric (δ : SemiMetric α) : Prop :=
  ∀ ⦃x y : α⦄, δ.dist x y = 0 → x = y

theorem isMetric_iff (δ : SemiMetric α) :
    δ.IsMetric ↔ ∀ ⦃x y : α⦄, δ.dist x y = 0 → x = y :=
  Iff.rfl

/-- Pull back a semi-metric along a map `f : β → α`. -/
@[expose, simps]
def pullback (f : β → α) (δ : SemiMetric α) : SemiMetric β where
  dist x y := δ.dist (f x) (f y)
  dist_nonneg x y := δ.dist_nonneg (f x) (f y)
  dist_self x := δ.dist_self (f x)
  dist_comm x y := δ.dist_comm (f x) (f y)
  dist_triangle x y z := δ.dist_triangle (f x) (f y) (f z)

/-- The constant-zero semi-metric. -/
@[expose, simps]
def zero (α : Type*) : SemiMetric α where
  dist _ _ := 0
  dist_nonneg _ _ := le_rfl
  dist_self _ := rfl
  dist_comm _ _ := rfl
  dist_triangle _ _ _ := by norm_num

/-- Reverse triangle inequality for a semi-metric. -/
theorem abs_dist_sub_dist_le (δ : SemiMetric α) (x y z : α) :
    |δ.dist x z - δ.dist y z| ≤ δ.dist x y := by
  rw [abs_le]
  constructor
  · have h := δ.dist_triangle y x z
    rw [δ.dist_comm y x] at h
    linarith
  · linarith [δ.dist_triangle x y z]

/-- The shortest-path semi-metric on the vertices of a connected weighted graph. -/
@[expose] noncomputable def ofVertexDist {V : Type*} (W : WeightedGraph V) : SemiMetric V where
  dist := vertexDist W.graph W.weight
  dist_nonneg := vertexDist_nonneg W.weight_nonneg
  dist_self := vertexDist_self W.weight_nonneg
  dist_comm := vertexDist_comm
  dist_triangle u v x := vertexDist_triangle W.weight_nonneg (W.connected u v) (W.connected v x)

@[simp]
theorem ofVertexDist_dist {V : Type*} (W : WeightedGraph V) (u v : V) :
    (ofVertexDist W).dist u v = vertexDist W.graph W.weight u v :=
  rfl

/-- On a finite connected weighted graph with strictly positive edge weights, shortest-path
distance is a genuine metric. -/
theorem ofVertexDist_isMetric {V : Type*} [Finite V] (W : WeightedGraph V) :
    (ofVertexDist W).IsMetric := fun u v h ↦
  (vertexDist_eq_zero_iff W.weight_pos (W.connected u v)).mp h

/-- Restricting a metric along an injective map yields a metric. -/
theorem pullback_isMetric {f : β → α} {δ : SemiMetric α} (hf : Function.Injective f)
    (hδ : δ.IsMetric) : (δ.pullback f).IsMetric := fun _ _ h ↦ hf (hδ h)

end SemiMetric

/-! ### Edge cost and unweighted/weighted graph helpers -/

/-- The cost `∑_{(u, v) ∈ E} c(u, v) · δ(u, v)` of a semi-metric `δ` on an edge-weighted graph. -/
noncomputable def edgeCost {V : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (δ : SemiMetric V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, c e * Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e

theorem edgeCost_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (c : Sym2 V → ℝ) (δ : SemiMetric V) :
    edgeCost G c δ = ∑ e ∈ G.edgeFinset, c e * Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e := by
  classical
  simp only [edgeCost]
  congr 1
  ext e
  simp only [mem_edgeFinset]

theorem edgeCost_nonneg {V : Type*} [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) (δ : SemiMetric V) : 0 ≤ edgeCost G c δ := by
  classical
  rw [edgeCost_eq_sum]
  refine sum_nonneg fun e _ ↦ mul_nonneg (hc e) ?_
  induction e using Sym2.ind with
  | _ u v => exact δ.dist_nonneg u v

theorem edgeCost_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {δ₁ δ₂ : SemiMetric V}
    (h : ∀ u v, G.Adj u v → δ₁.dist u v ≤ δ₂.dist u v) :
    edgeCost G c δ₁ ≤ edgeCost G c δ₂ := by
  classical
  rw [edgeCost_eq_sum, edgeCost_eq_sum]
  refine sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left ?_ (hc e)
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    exact h u v he

theorem edgeCost_eq_zero_of_dist_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {δ : SemiMetric V} (h : ∀ u v, G.Adj u v → δ.dist u v = 0) :
    edgeCost G c δ = 0 := by
  classical
  rw [edgeCost_eq_sum]
  refine sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    simp [h u v he]

/-- Unit-weight `WeightedGraph` built from a connected `SimpleGraph`. -/
@[expose] def unitWeightedGraph {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    WeightedGraph V where
  graph := G
  weight := fun _ ↦ 1
  weight_pos := fun _ _ _ ↦ zero_lt_one
  connected := hconn

@[simp]
theorem unitWeightedGraph_graph {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    (unitWeightedGraph G hconn).graph = G :=
  rfl

@[simp]
theorem unitWeightedGraph_weight {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    (unitWeightedGraph G hconn).weight = fun _ ↦ 1 :=
  rfl

/-- In a unit-weight graph, the walk length equals the combinatorial walk length. -/
theorem walkLength_unit {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLength (fun _ : Sym2 V ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with
  | nil => simp [walkLength_nil]
  | cons h p ih =>
    simp only [walkLength_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

/-- In a connected unit-weight graph, `vertexDist` agrees with `SimpleGraph.dist`. -/
theorem vertexDist_unit_eq_dist {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    vertexDist G (fun _ ↦ 1) u v = (G.dist u v : ℝ) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    calc vertexDist G (fun _ ↦ 1) u v
        ≤ walkLength (fun _ ↦ 1) p := vertexDist_le (fun _ _ _ ↦ zero_le_one) p
      _ = (p.length : ℝ) := walkLength_unit p
      _ = (G.dist u v : ℝ) := by rw [hp]
  · obtain ⟨p, _, hp⟩ := exists_isPath_walkLength_eq_vertexDist
      (G := G) (w := fun _ ↦ 1) (fun _ _ _ ↦ zero_le_one) (hconn u v)
    rw [← hp, walkLength_unit]
    exact_mod_cast G.dist_le p

/-! ### `0`-Extension with Steiner Nodes (`0EwSN`) and `LP-Metric` -/

/-- An instance `(G, T, c, D)` of the `0`-Extension with Steiner Nodes problem (`0EwSN`). -/
@[ext]
structure ZeroExtInstance (V : Type*) [Fintype V] where
  /-- The underlying undirected graph `G`. -/
  graph : SimpleGraph V
  /-- Edge weights (capacities) `c(u, v) ≥ 0`. -/
  edgeWeight : Sym2 V → ℝ
  /-- Edge weights are nonnegative. -/
  edgeWeight_nonneg : ∀ e, 0 ≤ edgeWeight e
  /-- The set of terminal vertices `T ⊆ V`. -/
  terminals : Finset V
  /-- The prescribed metric `D` on the terminals `T`. -/
  termMetric : SemiMetric terminals
  /-- `D` is a genuine metric on `T`. -/
  termMetric_isMetric : termMetric.IsMetric

/-- Construct a `ZeroExtInstance` from a connected weighted graph `W`, edge capacities `c`, and a
terminal set `T`, with `D` the shortest-path metric restricted to `T`. -/
@[expose] noncomputable def ZeroExtInstance.ofWeightedGraph {V : Type*} [Fintype V]
    (W : WeightedGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e) (T : Finset V) :
    ZeroExtInstance V where
  graph := W.graph
  edgeWeight := c
  edgeWeight_nonneg := hc
  terminals := T
  termMetric := (SemiMetric.ofVertexDist W).pullback Subtype.val
  termMetric_isMetric := SemiMetric.pullback_isMetric Subtype.val_injective
    (SemiMetric.ofVertexDist_isMetric W)

/-- Construct an unweighted `ZeroExtInstance` (`c ≡ 1`, `ℓ ≡ 1`) from a connected simple graph `G`
and terminal set `T`. -/
@[expose] noncomputable def ZeroExtInstance.ofUnweightedGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V) : ZeroExtInstance V :=
  ZeroExtInstance.ofWeightedGraph (unitWeightedGraph G hconn) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) T

/-- The underlying graph of an unweighted `0EwSN` instance is `G`. -/
theorem ZeroExtInstance.ofUnweightedGraph_graph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V) :
    (ZeroExtInstance.ofUnweightedGraph G hconn T).graph = G := by rfl

/-- The edge weight of an unweighted `0EwSN` instance is identically `1`. -/
theorem ZeroExtInstance.ofUnweightedGraph_edgeWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V) :
    (ZeroExtInstance.ofUnweightedGraph G hconn T).edgeWeight = fun _ ↦ 1 := by rfl

/-- The terminal set of an unweighted `0EwSN` instance is `T`. -/
theorem ZeroExtInstance.ofUnweightedGraph_terminals {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (T : Finset V) :
    (ZeroExtInstance.ofUnweightedGraph G hconn T).terminals = T := by rfl

/-- A feasible solution to the semi-metric LP relaxation (`LP-Metric`) of an instance `I`. -/
@[ext]
structure LpMetricSolution {V : Type*} [Fintype V] (I : ZeroExtInstance V) where
  /-- The semi-metric `δ` on `V`. -/
  metric : SemiMetric V
  /-- `δ` agrees with `D` on all pairs of terminals. -/
  agree_terminals : ∀ t₁ t₂ : I.terminals, metric.dist t₁.1 t₂.1 = I.termMetric.dist t₁ t₂

/-- The objective value of an `LP-Metric` solution. -/
noncomputable def LpMetricSolution.cost {V : Type*} [Fintype V] {I : ZeroExtInstance V}
    (s : LpMetricSolution I) : ℝ :=
  edgeCost I.graph I.edgeWeight s.metric

theorem LpMetricSolution.cost_nonneg {V : Type*} [Fintype V] {I : ZeroExtInstance V}
    (s : LpMetricSolution I) : 0 ≤ s.cost :=
  edgeCost_nonneg I.edgeWeight_nonneg s.metric

/-- The optimal value of the semi-metric LP relaxation (`LP-Metric`). -/
noncomputable def lpOpt {V : Type*} [Fintype V] (I : ZeroExtInstance V) : ℝ :=
  sInf { r : ℝ | ∃ s : LpMetricSolution I, s.cost = r }

theorem lpOpt_bddBelow {V : Type*} [Fintype V] (I : ZeroExtInstance V) :
    BddBelow { r : ℝ | ∃ s : LpMetricSolution I, s.cost = r } :=
  ⟨0, fun _ ⟨s, hs⟩ ↦ hs ▸ s.cost_nonneg⟩

theorem lpOpt_le {V : Type*} [Fintype V] {I : ZeroExtInstance V} (s : LpMetricSolution I) :
    lpOpt I ≤ s.cost :=
  csInf_le (lpOpt_bddBelow I) ⟨s, rfl⟩

theorem lpOpt_nonneg {V : Type*} [Fintype V] (I : ZeroExtInstance V) : 0 ≤ lpOpt I := by
  by_cases hne : ({ r : ℝ | ∃ s : LpMetricSolution I, s.cost = r }).Nonempty
  · exact le_csInf hne fun _ ⟨s, hs⟩ ↦ hs ▸ s.cost_nonneg
  · rw [lpOpt, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- For an instance induced by a weighted graph `W`, shortest-path distance on `V` is a feasible
`LP-Metric` solution. -/
noncomputable def lpMetricSolutionOfWeightedGraph {V : Type*} [Fintype V]
    (W : WeightedGraph V) (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e) (T : Finset V) :
    LpMetricSolution (ZeroExtInstance.ofWeightedGraph W c hc T) where
  metric := SemiMetric.ofVertexDist W
  agree_terminals _ _ := rfl

theorem lpOpt_ofWeightedGraph_le {V : Type*} [Fintype V] (W : WeightedGraph V)
    [Fintype W.graph.edgeSet] (c : Sym2 V → ℝ) (hc : ∀ e, 0 ≤ c e) (T : Finset V) :
    lpOpt (ZeroExtInstance.ofWeightedGraph W c hc T) ≤
      ∑ e ∈ W.graph.edgeFinset, c e * W.weight e := by
  calc lpOpt (ZeroExtInstance.ofWeightedGraph W c hc T)
      ≤ (lpMetricSolutionOfWeightedGraph W c hc T).cost := lpOpt_le _
    _ = ∑ e ∈ W.graph.edgeFinset,
          c e * Sym2.lift ⟨vertexDist W.graph W.weight, vertexDist_comm⟩ e :=
        edgeCost_eq_sum W.graph c (SemiMetric.ofVertexDist W)
    _ ≤ ∑ e ∈ W.graph.edgeFinset, c e * W.weight e := by
        refine sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left ?_ (hc e)
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          exact vertexDist_adj_le W.weight_nonneg he

theorem lpOpt_ofUnweightedGraph_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hconn : G.Connected) (T : Finset V) :
    lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ≤ (G.edgeFinset.card : ℝ) := by
  have h := @lpOpt_ofWeightedGraph_le V _ (unitWeightedGraph G hconn) ‹Fintype G.edgeSet›
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) T
  simpa only [ZeroExtInstance.ofUnweightedGraph, unitWeightedGraph_graph, unitWeightedGraph_weight,
    mul_one, sum_const, nsmul_eq_mul, mul_one] using h

/-- For an unweighted connected graph with at least two terminals, `lpOpt ≥ 1`. -/
theorem one_le_lpOpt_ofUnweightedGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {T : Finset V} (hT : 2 ≤ T.card) :
    1 ≤ lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) := by
  classical
  set I := ZeroExtInstance.ofUnweightedGraph G hconn T
  have hne : ({ r : ℝ | ∃ s : LpMetricSolution I, s.cost = r }).Nonempty :=
    ⟨_, lpMetricSolutionOfWeightedGraph (unitWeightedGraph G hconn) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) T, rfl⟩
  refine le_csInf hne fun r ⟨s, hs⟩ ↦ ?_
  rw [← hs]
  obtain ⟨t₁, ht₁, t₂, ht₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist t₁ t₂
  have hpath_isPath : p.bypass.IsPath := p.bypass_isPath
  have hdist_ge : (1 : ℝ) ≤ s.metric.dist t₁ t₂ := by
    have hagree := s.agree_terminals ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    rw [hagree]
    change (1 : ℝ) ≤ vertexDist G (fun _ ↦ 1) t₁ t₂
    rw [vertexDist_unit_eq_dist hconn]
    have hne0 : G.dist t₁ t₂ ≠ 0 := by
      intro h0
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · exact hne12 rfl
      · exact hnr (hconn t₁ t₂)
    have hpos : 0 < G.dist t₁ t₂ := Nat.pos_of_ne_zero hne0
    exact_mod_cast hpos
  have hwalk_le : ∀ {u v : V} (q : G.Walk u v), q.IsPath →
      s.metric.dist u v ≤ edgeCost G (fun _ ↦ 1) s.metric := by
    intro u v q hq
    have hsum : s.metric.dist u v ≤
        ∑ e ∈ q.edges.toFinset, Sym2.lift ⟨s.metric.dist, s.metric.dist_comm⟩ e := by
      rw [List.sum_toFinset _ hq.edges_nodup]
      clear hq
      induction q with
      | nil => simp [s.metric.dist_self]
      | @cons a b c _ q' ih =>
        rw [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
        linarith [s.metric.dist_triangle a b c]
    refine hsum.trans ?_
    rw [edgeCost_eq_sum]
    have hsub : q.edges.toFinset ⊆ G.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      rw [mem_edgeFinset]
      exact q.edges_subset_edgeSet he
    refine (sum_le_sum fun e _ ↦ by simp).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ ?_)
    refine mul_nonneg zero_le_one ?_
    induction e using Sym2.ind with
    | _ a b => exact s.metric.dist_nonneg a b
  exact hdist_ge.trans (hwalk_le p.bypass hpath_isPath)

/-! ### `0EwSN` solutions -/

/-- A feasible solution `(ℱ, δ)` to an instance `I` of `0`-Extension with Steiner Nodes. -/
@[ext]
structure SteinerSolution {V : Type*} [Fintype V] (I : ZeroExtInstance V) where
  /-- The partition `ℱ` of `V` into clusters. -/
  clusters : Finset (Finset V)
  /-- Every cluster in `ℱ` is nonempty. -/
  nonempty_clusters : ∀ F ∈ clusters, F.Nonempty
  /-- Distinct clusters are pairwise disjoint. -/
  disjoint_clusters : (clusters : Set (Finset V)).PairwiseDisjoint id
  /-- The clusters cover the entire vertex set `V`. -/
  cover : ∀ v : V, ∃ F ∈ clusters, v ∈ F
  /-- Distinct terminals belong to distinct clusters. -/
  sep_terminals : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → t₁ ≠ t₂ →
    ∀ F ∈ clusters, t₁ ∈ F → t₂ ∉ F
  /-- The semi-metric `δ` on the cluster set `ℱ`. -/
  clusterMetric : SemiMetric clusters
  /-- `δ` matches `D` on clusters containing terminals. -/
  agree_terminals : ∀ (t₁ t₂ : I.terminals) (F₁ F₂ : clusters),
    t₁.1 ∈ F₁.1 → t₂.1 ∈ F₂.1 →
    clusterMetric.dist F₁ F₂ = I.termMetric.dist t₁ t₂

namespace SteinerSolution

variable {V : Type*} [Fintype V] {I : ZeroExtInstance V}

/-- The size `|ℱ|` of a Steiner solution. -/
def size (s : SteinerSolution I) : ℕ :=
  s.clusters.card

theorem size_eq_card (s : SteinerSolution I) : s.size = s.clusters.card := by rfl

/-- The unique cluster `F(v) ∈ ℱ` containing vertex `v`. -/
noncomputable def clusterOf (s : SteinerSolution I) (v : V) : s.clusters :=
  ⟨Classical.choose (s.cover v), (Classical.choose_spec (s.cover v)).1⟩

theorem mem_clusterOf (s : SteinerSolution I) (v : V) : v ∈ (s.clusterOf v).1 :=
  (Classical.choose_spec (s.cover v)).2

theorem clusterOf_eq_of_mem (s : SteinerSolution I) {v : V} {F : s.clusters} (hv : v ∈ F.1) :
    s.clusterOf v = F := by
  apply Subtype.ext
  by_contra hne
  have hdisj := s.disjoint_clusters (s.clusterOf v).2 F.2 hne
  exact Finset.disjoint_left.mp hdisj (s.mem_clusterOf v) hv

theorem clusterOf_eq_iff (s : SteinerSolution I) {v : V} {F : s.clusters} :
    s.clusterOf v = F ↔ v ∈ F.1 :=
  ⟨fun h ↦ h ▸ s.mem_clusterOf v, s.clusterOf_eq_of_mem⟩

theorem clusterOf_surjective (s : SteinerSolution I) : Function.Surjective s.clusterOf := by
  intro F
  obtain ⟨v, hv⟩ := s.nonempty_clusters F.1 F.2
  exact ⟨v, s.clusterOf_eq_of_mem hv⟩

theorem clusterOf_injective_on_terminals (s : SteinerSolution I) :
    Function.Injective (fun t : I.terminals ↦ s.clusterOf t.1) := by
  intro t₁ t₂ h
  dsimp only at h
  by_contra hne
  have hval : t₁.1 ≠ t₂.1 := fun heq ↦ hne (Subtype.ext heq)
  have ht₂ : t₂.1 ∈ (s.clusterOf t₁.1).1 := by rw [h]; exact s.mem_clusterOf t₂.1
  exact s.sep_terminals t₁.2 t₂.2 hval (s.clusterOf t₁.1).1 (s.clusterOf t₁.1).2
    (s.mem_clusterOf t₁.1) ht₂

theorem card_terminals_le_size (s : SteinerSolution I) : I.terminals.card ≤ s.size := by
  have hcard := Fintype.card_le_of_injective _ s.clusterOf_injective_on_terminals
  simpa only [Fintype.card_coe, size] using hcard

theorem sum_card_clusters (s : SteinerSolution I) :
    ∑ F ∈ s.clusters, F.card = Fintype.card V := by
  classical
  have hbi : (s.clusters.biUnion id).card = ∑ F ∈ s.clusters, (id F).card :=
    card_biUnion (fun F hF G hG hne ↦ s.disjoint_clusters hF hG hne)
  have hcov : s.clusters.biUnion id = Finset.univ := by
    ext v
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact s.cover v
  rw [hcov, card_univ] at hbi
  simpa only [id_eq] using hbi.symm

/-- Every `SteinerSolution` induces a feasible `LP-Metric` solution by pulling back `δ` along
`v ↦ F(v)`. -/
noncomputable def toLpMetricSolution (s : SteinerSolution I) : LpMetricSolution I where
  metric := s.clusterMetric.pullback s.clusterOf
  agree_terminals t₁ t₂ :=
    s.agree_terminals t₁ t₂ (s.clusterOf t₁.1) (s.clusterOf t₂.1)
      (s.mem_clusterOf t₁.1) (s.mem_clusterOf t₂.1)

theorem toLpMetricSolution_dist (s : SteinerSolution I) (u v : V) :
    s.toLpMetricSolution.metric.dist u v =
      s.clusterMetric.dist (s.clusterOf u) (s.clusterOf v) := by
  rfl

/-- The cost `cost(ℱ, δ) = ∑_{(u,v) ∈ E} c(u, v) · δ(F(u), F(v))` of a Steiner solution. -/
noncomputable def cost (s : SteinerSolution I) : ℝ :=
  s.toLpMetricSolution.cost

theorem cost_eq_edgeCost (s : SteinerSolution I) :
    s.cost = edgeCost I.graph I.edgeWeight s.toLpMetricSolution.metric := by
  rfl

theorem cost_nonneg (s : SteinerSolution I) : 0 ≤ s.cost :=
  s.toLpMetricSolution.cost_nonneg

theorem lpOpt_le_cost (s : SteinerSolution I) : lpOpt I ≤ s.cost :=
  lpOpt_le s.toLpMetricSolution

/-- Construct a `SteinerSolution` from a map `assign : V → W` injective on terminals and a
semi-metric `δW` on `W` matching `D` on terminal images. -/
noncomputable def ofAssignment {W : Type*} [DecidableEq V] [DecidableEq W] (assign : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → assign t₁ = assign t₂ → t₁ = t₂)
    (δW : SemiMetric W)
    (hagree : ∀ t₁ t₂ : I.terminals,
      δW.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂) :
    SteinerSolution I :=
  let img : Finset W := Finset.univ.image assign
  let fiber : W → Finset V := fun w ↦ Finset.univ.filter (fun v ↦ assign v = w)
  let clusters : Finset (Finset V) := img.image fiber
  have hfiber_ne : ∀ F ∈ clusters, F.Nonempty := fun F hF ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hF
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  let labelOf : clusters → W := fun F ↦ assign (hfiber_ne F.1 F.2).choose
  have hlabel_eq : ∀ (F : clusters) (v : V), v ∈ F.1 → assign v = labelOf F := by
    intro F v hv
    obtain ⟨w, _, hEq⟩ := mem_image.mp F.2
    set c := (hfiber_ne F.1 F.2).choose
    have hch : c ∈ F.1 := (hfiber_ne F.1 F.2).choose_spec
    rw [← hEq] at hv hch
    exact (mem_filter.mp hv).2.trans (mem_filter.mp hch).2.symm
  { clusters := clusters
    nonempty_clusters := hfiber_ne
    disjoint_clusters := fun F₁ hF₁ F₂ hF₂ hne ↦ by
      obtain ⟨w₁, _, rfl⟩ := mem_image.mp hF₁
      obtain ⟨w₂, _, rfl⟩ := mem_image.mp hF₂
      have hwne : w₁ ≠ w₂ := fun h ↦ hne (congrArg fiber h)
      exact disjoint_left.mpr fun v hv₁ hv₂ ↦
        hwne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
    cover := fun v ↦
      ⟨fiber (assign v), mem_image.mpr ⟨assign v, mem_image.mpr ⟨v, mem_univ v, rfl⟩, rfl⟩,
        mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
    sep_terminals := fun t₁ t₂ ht₁ ht₂ hne F hF h₁ h₂ ↦ by
      obtain ⟨w, _, rfl⟩ := mem_image.mp hF
      exact hne (hinj ht₁ ht₂ ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
    clusterMetric := δW.pullback labelOf
    agree_terminals := fun t₁ t₂ F₁ F₂ h₁ h₂ ↦ by
      change δW.dist (labelOf F₁) (labelOf F₂) = I.termMetric.dist t₁ t₂
      rw [← hlabel_eq F₁ t₁.1 h₁, ← hlabel_eq F₂ t₂.1 h₂]
      exact hagree t₁ t₂ }

theorem size_ofAssignment_le {W : Type*} [DecidableEq V] [DecidableEq W] (assign : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → assign t₁ = assign t₂ → t₁ = t₂)
    (δW : SemiMetric W)
    (hagree : ∀ t₁ t₂ : I.terminals,
      δW.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂) :
    (ofAssignment assign hinj δW hagree).size ≤ (Finset.univ.image assign).card :=
  Finset.card_image_le

theorem ofAssignment_clusters {W : Type*} [DecidableEq V] [DecidableEq W] (assign : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → assign t₁ = assign t₂ → t₁ = t₂)
    (δW : SemiMetric W)
    (hagree : ∀ t₁ t₂ : I.terminals,
      δW.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂) :
    (ofAssignment assign hinj δW hagree).clusters =
      (Finset.univ.image assign).image (fun w ↦ Finset.univ.filter (fun v ↦ assign v = w)) := by
  rfl

theorem ofAssignment_clusterMetric_dist {W : Type*} [DecidableEq V] [DecidableEq W]
    (assign : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → assign t₁ = assign t₂ → t₁ = t₂)
    (δW : SemiMetric W)
    (hagree : ∀ t₁ t₂ : I.terminals,
      δW.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂)
    (F₁ F₂ : (ofAssignment assign hinj δW hagree).clusters) :
    (ofAssignment assign hinj δW hagree).clusterMetric.dist F₁ F₂ =
      δW.dist (assign ((ofAssignment assign hinj δW hagree).nonempty_clusters F₁.1 F₁.2).choose)
        (assign ((ofAssignment assign hinj δW hagree).nonempty_clusters F₂.1 F₂.2).choose) := by
  rfl

theorem cost_ofAssignment {W : Type*} [DecidableEq V] [DecidableEq W] (assign : V → W)
    (hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals → assign t₁ = assign t₂ → t₁ = t₂)
    (δW : SemiMetric W)
    (hagree : ∀ t₁ t₂ : I.terminals,
      δW.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂) :
    (ofAssignment assign hinj δW hagree).cost =
      edgeCost I.graph I.edgeWeight (δW.pullback assign) := by
  set s := ofAssignment assign hinj δW hagree
  have hmetric : s.toLpMetricSolution.metric = δW.pullback assign := by
    ext u v
    have hconst : ∀ (x : V) (z : V), z ∈ (s.clusterOf x).1 → assign z = assign x := by
      intro x z hz
      obtain ⟨w, _, hEq⟩ := mem_image.mp (s.clusterOf x).2
      have hx := s.mem_clusterOf x
      rw [← hEq] at hz hx
      exact (mem_filter.mp hz).2.trans (mem_filter.mp hx).2.symm
    have hdu : assign (s.nonempty_clusters (s.clusterOf u).1 (s.clusterOf u).2).choose = assign u :=
      hconst u _ (s.nonempty_clusters (s.clusterOf u).1 (s.clusterOf u).2).choose_spec
    have hdv : assign (s.nonempty_clusters (s.clusterOf v).1 (s.clusterOf v).2).choose = assign v :=
      hconst v _ (s.nonempty_clusters (s.clusterOf v).1 (s.clusterOf v).2).choose_spec
    change δW.dist (assign _) (assign _) = δW.dist (assign u) (assign v)
    rw [hdu, hdv]
  change edgeCost I.graph I.edgeWeight s.toLpMetricSolution.metric = _
  rw [hmetric]

end SteinerSolution

/-- The optimal cost of a `0EwSN` solution of size at most `m`. -/
noncomputable def steinerOpt {V : Type*} [Fintype V] (I : ZeroExtInstance V) (m : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ s : SteinerSolution I, s.size ≤ m ∧ s.cost = r }

theorem steinerOpt_bddBelow {V : Type*} [Fintype V] (I : ZeroExtInstance V) (m : ℕ) :
    BddBelow { r : ℝ | ∃ s : SteinerSolution I, s.size ≤ m ∧ s.cost = r } :=
  ⟨0, fun _ ⟨s, _, hs⟩ ↦ hs ▸ s.cost_nonneg⟩

theorem steinerOpt_le {V : Type*} [Fintype V] {I : ZeroExtInstance V} {m : ℕ}
    (s : SteinerSolution I) (hsize : s.size ≤ m) : steinerOpt I m ≤ s.cost :=
  csInf_le (steinerOpt_bddBelow I m) ⟨s, hsize, rfl⟩

theorem le_steinerOpt {V : Type*} [Fintype V] {I : ZeroExtInstance V} {m : ℕ} {B : ℝ}
    (hne : ∃ s : SteinerSolution I, s.size ≤ m)
    (h : ∀ s : SteinerSolution I, s.size ≤ m → B ≤ s.cost) :
    B ≤ steinerOpt I m := by
  obtain ⟨s₀, hs₀⟩ := hne
  exact le_csInf ⟨s₀.cost, s₀, hs₀, rfl⟩ fun _ ⟨s, hsize, hr⟩ ↦ hr ▸ h s hsize

/-- Every instance with nonempty terminals admits a `0`-Extension solution of size at most `|T|`. -/
theorem exists_steinerSolution_size_le_card_terminals {V : Type*} [Fintype V]
    (I : ZeroExtInstance V) (hT : I.terminals.Nonempty) :
    ∃ s : SteinerSolution I, s.size ≤ I.terminals.card := by
  classical
  obtain ⟨t₀, ht₀⟩ := hT
  let assign : V → I.terminals := fun v ↦ if hv : v ∈ I.terminals then ⟨v, hv⟩ else ⟨t₀, ht₀⟩
  have hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals →
      assign t₁ = assign t₂ → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    simp only [assign, h₁, h₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq
  have hagree : ∀ t₁ t₂ : I.terminals,
      I.termMetric.dist (assign t₁.1) (assign t₂.1) = I.termMetric.dist t₁ t₂ := by
    intro t₁ t₂
    simp only [assign, t₁.2, t₂.2, ↓reduceDIte]
  refine ⟨SteinerSolution.ofAssignment assign hinj I.termMetric hagree, ?_⟩
  calc (SteinerSolution.ofAssignment assign hinj I.termMetric hagree).size
      ≤ (Finset.univ.image assign).card :=
        SteinerSolution.size_ofAssignment_le assign hinj I.termMetric hagree
    _ ≤ Fintype.card I.terminals := Finset.card_le_univ _
    _ = I.terminals.card := Fintype.card_coe _

/-! ### Finite-breakpoint CKR rounding upper bound and `integralityGap` -/

private theorem list_map_sum_le {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hfg a (List.mem_cons_self ..), ih (fun x hx ↦ hfg x (List.mem_cons_of_mem _ hx))]

private theorem clamp_sub_le (x y : ℝ) :
    min 2 (max 1 x) - min 2 (max 1 y) ≤ max 0 (x - y) := by
  rcases le_total x y with h | h
  · have : min 2 (max 1 x) ≤ min 2 (max 1 y) := min_le_min_left 2 (max_le_max_left 1 h)
    linarith [le_max_left (0 : ℝ) (x - y)]
  · have ha : max 1 x - max 1 y ≤ x - y := by
      rcases le_total 1 y with h1y | hy1
      · rw [max_eq_right (le_trans h1y h), max_eq_right h1y]
      · rw [max_eq_left hy1]
        rcases le_total 1 x with h1x | hx1
        · rw [max_eq_right h1x]; linarith
        · rw [max_eq_left hx1]; linarith
    have hb : min 2 (max 1 x) - min 2 (max 1 y) ≤ max 1 x - max 1 y := by
      have hmax_le : max 1 y ≤ max 1 x := max_le_max_left 1 h
      rcases le_total (max 1 x) 2 with hx2 | h2x
      · rw [min_eq_right hx2, min_eq_right (le_trans hmax_le hx2)]
      · rw [min_eq_left h2x]
        rcases le_total (max 1 y) 2 with hy2 | h2y
        · rw [min_eq_right hy2]; linarith
        · rw [min_eq_left h2y]; linarith
    exact le_trans (le_trans hb ha) (le_max_right 0 (x - y))

/-- For a strictly increasing list `b` containing `lo ≤ hi`, the sum of interval lengths whose
midpoints fall in `[lo, hi]` is at most `hi - lo`. -/
private theorem sum_interval_weights_le (b : List ℝ) (hchain : b.IsChain (· < ·))
    (lo hi : ℝ) (hlo : lo ≤ hi) (hlo_mem : lo ∈ b) (hhi_mem : hi ∈ b) :
    (((b.zip b.tail).filter (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 ≤ hi)).map
      (fun p ↦ p.2 - p.1)).sum ≤ hi - lo := by
  induction b generalizing lo hi with
  | nil => simp at hlo_mem
  | cons x xs ih =>
    cases xs with
    | nil => simp; linarith
    | cons y ys =>
      have hxy : x < y := (List.isChain_cons_cons.mp hchain).1
      have htail : (y :: ys).IsChain (· < ·) := (List.isChain_cons_cons.mp hchain).2
      have htail_ge : ∀ z ∈ y :: ys, y ≤ z := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hys
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp htail)).1 z hys)
      simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
      by_cases hcond : lo ≤ (x + y) / 2 ∧ (x + y) / 2 ≤ hi
      · have hlo_eq : lo = x := by
          rcases List.mem_cons.mp hlo_mem with rfl | hmem
          · rfl
          · linarith [htail_ge lo hmem]
        have hhi_in : hi ∈ y :: ys := by
          rcases List.mem_cons.mp hhi_mem with rfl | hmem
          · linarith
          · exact hmem
        have hih := ih htail y hi (htail_ge hi hhi_in) (List.mem_cons_self ..) hhi_in
        simp only [List.tail_cons] at hih
        have hfeq : ((y :: ys).zip ys).filter
            (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 ≤ hi) =
            ((y :: ys).zip ys).filter (fun p ↦ y ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 ≤ hi) := by
          refine List.filter_congr fun p hp ↦ ?_
          have hp1 := htail_ge p.1 (List.of_mem_zip hp).1
          have hp2 := htail_ge p.2 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
          simp only [decide_eq_decide]
          constructor <;> intro h <;> constructor <;> linarith
        simp only [decide_eq_true_eq.mpr hcond, ↓reduceIte, List.map_cons, List.sum_cons, hfeq]
        linarith
      · simp only [decide_eq_false_iff_not.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases hlo_eq : lo = x
        · have hhi_eq : hi = x := by
            rcases List.mem_cons.mp hhi_mem with rfl | hmem
            · rfl
            · exfalso; exact hcond ⟨by linarith, by linarith [htail_ge hi hmem]⟩
          have hempty : ((y :: ys).zip ys).filter
              (fun p ↦ lo ≤ (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 ≤ hi) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            have hp1 := htail_ge p.1 (List.of_mem_zip hp).1
            have hp2 := htail_ge p.2 (List.mem_cons_of_mem _ (List.of_mem_zip hp).2)
            simp only [decide_eq_true_eq, not_and, not_le]
            intro _; linarith
          rw [hempty]
          simp [hlo_eq, hhi_eq]
        · have hlo_in : lo ∈ y :: ys := (List.mem_cons.mp hlo_mem).resolve_left hlo_eq
          have hhi_in : hi ∈ y :: ys := by
            rcases List.mem_cons.mp hhi_mem with rfl | hmem
            · linarith [htail_ge lo hlo_in]
            · exact hmem
          exact ih htail lo hi hlo hlo_in hhi_in

/-- Telescoping sum of consecutive differences in a nonempty list. -/
private theorem sum_zip_tail_sub (x : ℝ) (xs : List ℝ) :
    (((x :: xs).zip xs).map (fun p ↦ p.2 - p.1)).sum =
      (x :: xs).getLast (List.cons_ne_nil x xs) - x := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getLast_cons_cons]
    linarith [ih y]

private theorem zip_tail_lt_of_isChain : ∀ {b : List ℝ}, b.IsChain (· < ·) →
    ∀ p ∈ b.zip b.tail, p.1 < p.2
  | [], _, _, hp => by simp at hp
  | [_], _, _, hp => by simp at hp
  | x :: y :: ys, hchain, p, hp => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact (List.isChain_cons_cons.mp hchain).1
    · exact zip_tail_lt_of_isChain (List.isChain_cons_cons.mp hchain).2 p hmem

private theorem list_map_filter_swap {k : ℕ} (L : List (ℝ × ℝ)) (c d : ℝ)
    (pred : Fin k → ℝ × ℝ → Prop) [∀ i, DecidablePred (pred i)] :
    (L.map (fun p ↦ (p.2 - p.1) *
      (c * (∑ i : Fin k, if pred i p then (1 : ℝ) else 0) + d))).sum =
    c * (∑ i : Fin k, ((L.filter (fun p ↦ decide (pred i p))).map (fun p ↦ p.2 - p.1)).sum) +
      (L.map (fun p ↦ p.2 - p.1)).sum * d := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hterm : (p.2 - p.1) * (c * (∑ i : Fin k, if pred i p then (1 : ℝ) else 0)) =
        c * (∑ i : Fin k, if pred i p then p.2 - p.1 else 0) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hsplit : ∑ i : Fin k,
        (((p :: ps).filter (fun q ↦ decide (pred i q))).map (fun q ↦ q.2 - q.1)).sum =
        (∑ i : Fin k, if pred i p then p.2 - p.1 else 0) +
        ∑ i : Fin k,
          ((ps.filter (fun q ↦ decide (pred i q))).map (fun q ↦ q.2 - q.1)).sum := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [List.filter_cons]
      by_cases hc : pred i p
      · simp [hc]
      · simp [hc]
    rw [hsplit]
    linarith [hterm]

private theorem clamp_ratio_gap_le {au av du dv d : ℝ} (hau : 0 < au) (hav : 0 < av)
    (hle : au ≤ av) (hhalf : av / 2 ≤ au) (hdu0 : 0 ≤ du) (hd0 : 0 ≤ d)
    (htri1 : dv ≤ d + du) (htri2 : du ≤ dv + d) (hAdiff : av - au ≤ d) :
    max (min 2 (max 1 (du / au))) (min 2 (max 1 (dv / av))) -
      min (min 2 (max 1 (du / au))) (min 2 (max 1 (dv / av))) ≤ 6 * d / av := by
  set xu := du / au
  set xv := dv / av
  have h1 : xv - xu ≤ d / av := by
    have hdiv : du / av ≤ du / au := div_le_div_of_nonneg_left hdu0 hau hle
    have hxv_le : xv ≤ (d + du) / av := by
      dsimp only [xv]; exact div_le_div_of_nonneg_right htri1 hav.le
    calc xv - xu ≤ (d + du) / av - du / au := by linarith
      _ = d / av + (du / av - du / au) := by ring
      _ ≤ d / av := by linarith
  have hnn6 : 0 ≤ 6 * d / av := div_nonneg (by linarith) hav.le
  have h6 : d / av ≤ 6 * d / av := by
    have h0 : 0 ≤ d / av := div_nonneg hd0 hav.le
    have heq : 6 * d / av = 6 * (d / av) := by ring
    linarith
  by_cases hxv2 : 2 ≤ xv
  · have hcv : min 2 (max 1 xv) = 2 := by
      rw [max_eq_right (by linarith), min_eq_left hxv2]
    rw [hcv, max_eq_right (min_le_left _ _), min_eq_left (min_le_left _ _)]
    by_cases hxu2 : 2 ≤ xu
    · have hcu : min 2 (max 1 xu) = 2 := by
        rw [max_eq_right (by linarith), min_eq_left hxu2]
      rw [hcu, sub_self]
      exact hnn6
    · push Not at hxu2
      have hcu_ge : xu ≤ min 2 (max 1 xu) := le_min (le_of_lt hxu2) (le_max_right 1 xu)
      linarith
  · push Not at hxv2
    have h2 : xu - xv ≤ 6 * d / av := by
      have hdv2 : dv ≤ 2 * av := le_of_lt ((div_lt_iff₀ hav).mp hxv2)
      have hnum : du * av - dv * au ≤ 3 * d * av := by nlinarith
      have hprod : (xu - xv) * (au * av) = du * av - dv * au := by
        dsimp only [xu, xv]; field_simp
      have hgoal : (xu - xv) * av ≤ 6 * d := by
        have hmul : (xu - xv) * av * au ≤ 3 * d * av := by nlinarith
        nlinarith
      exact (le_div_iff₀ hav).mpr hgoal
    rcases le_total (min 2 (max 1 xu)) (min 2 (max 1 xv)) with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact (clamp_sub_le xv xu).trans (max_le hnn6 (h1.trans h6))
    · rw [max_eq_left h, min_eq_right h]
      exact (clamp_sub_le xu xv).trans (max_le hnn6 h2)

private theorem ckr_weighted_edge_bound {V : Type*} [Fintype V] (I : ZeroExtInstance V)
    (s_lp : LpMetricSolution I) {k : ℕ} (hk : 1 ≤ k) (enumT : Fin k ≃ I.terminals)
    (A : V → ℝ) (hA_nonneg : ∀ v, 0 ≤ A v) (hA_diff : ∀ u v, |A u - A v| ≤ s_lp.metric.dist u v)
    (hA_term : ∀ t : I.terminals, A t.1 = 0)
    (assign : ∀ α : ℝ, 1 ≤ α → V → I.terminals)
    (hassign_dist : ∀ α (hα : 1 ≤ α) (v : V), s_lp.metric.dist v (assign α hα v).1 ≤ α * A v)
    (hassign_min : ∀ α (hα : 1 ≤ α) (v : V), v ∉ I.terminals → ∀ i : Fin k,
      s_lp.metric.dist v (enumT i).1 ≤ α * A v → enumT.symm (assign α hα v) ≤ i)
    (ratio : V → Fin k → ℝ)
    (hratio_pos : ∀ v i, A v ≠ 0 → ratio v i = min 2 (max 1 (s_lp.metric.dist v (enumT i).1 / A v)))
    (b : List ℝ) (hchain : b.IsChain (· < ·)) (hratio_mem : ∀ v i, ratio v i ∈ b)
    (hsum_w : ((b.zip b.tail).map (fun p ↦ p.2 - p.1)).sum = 1)
    (hinterv_bounds : ∀ p ∈ b.zip b.tail, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2)
    (u v : V) :
    ((b.zip b.tail).map (fun p ↦ (p.2 - p.1) *
      if h : 1 ≤ (p.1 + p.2) / 2 then
        I.termMetric.dist (assign ((p.1 + p.2) / 2) h u) (assign ((p.1 + p.2) / 2) h v)
      else 0)).sum ≤ (24 * (k : ℝ) + 1) * s_lp.metric.dist u v := by
  classical
  set δ := s_lp.metric
  set intervals := b.zip b.tail
  have hpair_wlog : ∀ x y : V, A x ≤ A y →
      (intervals.map (fun p ↦ (p.2 - p.1) *
        if h : 1 ≤ (p.1 + p.2) / 2 then
          I.termMetric.dist (assign ((p.1 + p.2) / 2) h x) (assign ((p.1 + p.2) / 2) h y)
        else 0)).sum ≤ (24 * (k : ℝ) + 1) * δ.dist x y := by
    intro x y hAxy
    have hdist_le_4 : ∀ (α : ℝ) (hα1 : 1 ≤ α) (_hα2 : α ≤ 2),
        I.termMetric.dist (assign α hα1 x) (assign α hα1 y) ≤ 4 * A y + δ.dist x y := by
      intro α hα1 _hα2
      rw [← s_lp.agree_terminals]
      have ht1 := δ.dist_triangle (assign α hα1 x).1 x (assign α hα1 y).1
      have ht2 := δ.dist_triangle x y (assign α hα1 y).1
      rw [δ.dist_comm (assign α hα1 x).1 x] at ht1
      nlinarith [hassign_dist α hα1 x, hassign_dist α hα1 y, hA_nonneg x, hA_nonneg y]
    by_cases hsmall : A x < A y / 2 ∨ A y = 0
    · have h1 := list_map_sum_le intervals
        (fun p ↦ (p.2 - p.1) * if h : 1 ≤ (p.1 + p.2) / 2 then
          I.termMetric.dist (assign ((p.1 + p.2) / 2) h x) (assign ((p.1 + p.2) / 2) h y)
        else 0)
        (fun p ↦ (p.2 - p.1) * ((24 * (k : ℝ) + 1) * δ.dist x y)) fun p hp ↦ by
        have hb := hinterv_bounds p hp
        have hmid1 : 1 ≤ (p.1 + p.2) / 2 := by linarith
        simp only [hmid1, ↓reduceDIte]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h4 := hdist_le_4 _ hmid1 (by linarith)
        have hd0 := δ.dist_nonneg x y
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        rcases hsmall with hlt | hz
        · have hdiff := (abs_le.mp (hA_diff x y)).1
          nlinarith
        · rw [hz] at h4; nlinarith
      have hmul_sum :
          (intervals.map (fun p ↦ (p.2 - p.1) * ((24 * (k : ℝ) + 1) * δ.dist x y))).sum =
          (intervals.map (fun p ↦ p.2 - p.1)).sum * ((24 * (k : ℝ) + 1) * δ.dist x y) := by
        clear h1
        induction intervals with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmul_sum, hsum_w, one_mul] at h1
      exact h1
    · push Not at hsmall
      obtain ⟨hAx_half, hAy_ne⟩ := hsmall
      have hAy_pos : 0 < A y := lt_of_le_of_ne (hA_nonneg y) (Ne.symm hAy_ne)
      have hAx_pos : 0 < A x := by linarith
      have hx_nmem : x ∉ I.terminals := fun h ↦ by linarith [hA_term ⟨x, h⟩]
      have hy_nmem : y ∉ I.terminals := fun h ↦ by linarith [hA_term ⟨y, h⟩]
      have hsep : ∀ p ∈ intervals,
          (if h : 1 ≤ (p.1 + p.2) / 2 then
            I.termMetric.dist (assign ((p.1 + p.2) / 2) h x) (assign ((p.1 + p.2) / 2) h y)
          else 0) ≤
            (4 * A y) * (∑ i : Fin k,
              if min (ratio x i) (ratio y i) ≤ (p.1 + p.2) / 2 ∧
                 (p.1 + p.2) / 2 ≤ max (ratio x i) (ratio y i) then (1 : ℝ) else 0) +
            δ.dist x y := by
        intro p hp
        have hb := hinterv_bounds p hp
        have hmid1 : 1 ≤ (p.1 + p.2) / 2 := by linarith
        have hmid2 : (p.1 + p.2) / 2 ≤ 2 := by linarith
        simp only [hmid1, ↓reduceDIte]
        set α := (p.1 + p.2) / 2
        by_cases heq : assign α hmid1 x = assign α hmid1 y
        · rw [heq, I.termMetric.dist_self]
          have hsum_nn : (0 : ℝ) ≤ ∑ i : Fin k,
              if min (ratio x i) (ratio y i) ≤ α ∧ α ≤ max (ratio x i) (ratio y i)
              then (1 : ℝ) else 0 := sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          nlinarith [δ.dist_nonneg x y]
        · set ix := enumT.symm (assign α hmid1 x)
          set iy := enumT.symm (assign α hmid1 y)
          have hi_ne : ix ≠ iy := fun h ↦ heq (enumT.symm.injective h)
          have hex_i : ∃ i : Fin k, min (ratio x i) (ratio y i) ≤ α ∧
              α ≤ max (ratio x i) (ratio y i) := by
            rcases lt_or_gt_of_ne hi_ne with hlt | hgt
            · refine ⟨ix, ?_⟩
              have hdx : δ.dist x (enumT ix).1 ≤ α * A x := by
                simpa [ix] using hassign_dist α hmid1 x
              have hdy : α * A y < δ.dist y (enumT ix).1 := not_le.mp fun hle ↦
                not_le.mpr hlt (hassign_min α hmid1 y hy_nmem ix hle)
              have hrx : ratio x ix ≤ α := by
                rw [hratio_pos x ix hAx_pos.ne']
                exact (min_le_right _ _).trans (max_le hmid1 ((div_le_iff₀ hAx_pos).mpr hdx))
              have hry : α ≤ ratio y ix := by
                rw [hratio_pos y ix hAy_pos.ne']
                exact le_min hmid2 ((le_of_lt ((lt_div_iff₀ hAy_pos).mpr hdy)).trans
                  (le_max_right _ _))
              exact ⟨(min_le_left _ _).trans hrx, hry.trans (le_max_right _ _)⟩
            · refine ⟨iy, ?_⟩
              have hdy : δ.dist y (enumT iy).1 ≤ α * A y := by
                simpa [iy] using hassign_dist α hmid1 y
              have hdx : α * A x < δ.dist x (enumT iy).1 := not_le.mp fun hle ↦
                not_le.mpr hgt (hassign_min α hmid1 x hx_nmem iy hle)
              have hry : ratio y iy ≤ α := by
                rw [hratio_pos y iy hAy_pos.ne']
                exact (min_le_right _ _).trans (max_le hmid1 ((div_le_iff₀ hAy_pos).mpr hdy))
              have hrx : α ≤ ratio x iy := by
                rw [hratio_pos x iy hAx_pos.ne']
                exact le_min hmid2 ((le_of_lt ((lt_div_iff₀ hAx_pos).mpr hdx)).trans
                  (le_max_right _ _))
              exact ⟨(min_le_right _ _).trans hry, hrx.trans (le_max_left _ _)⟩
          obtain ⟨i₀, hi₀⟩ := hex_i
          have h1_le : (1 : ℝ) ≤ ∑ i : Fin k,
              if min (ratio x i) (ratio y i) ≤ α ∧ α ≤ max (ratio x i) (ratio y i)
              then (1 : ℝ) else 0 := by
            have hmem := single_le_sum (f := fun i : Fin k ↦
                if min (ratio x i) (ratio y i) ≤ α ∧ α ≤ max (ratio x i) (ratio y i)
                then (1 : ℝ) else 0)
              (fun _ _ ↦ by split_ifs <;> norm_num) (mem_univ i₀)
            simpa [hi₀] using hmem
          nlinarith [hdist_le_4 α hmid1 hmid2]
      have hgap_i : ∀ i : Fin k,
          max (ratio x i) (ratio y i) - min (ratio x i) (ratio y i) ≤
            6 * δ.dist x y / A y := fun i ↦ by
        rw [hratio_pos x i hAx_pos.ne', hratio_pos y i hAy_pos.ne']
        refine clamp_ratio_gap_le hAx_pos hAy_pos hAxy hAx_half (δ.dist_nonneg _ _)
          (δ.dist_nonneg _ _) ?_ ?_ ?_
        · have htri := δ.dist_triangle y x (enumT i).1
          rw [δ.dist_comm y x] at htri; linarith
        · linarith [δ.dist_triangle x y (enumT i).1]
        · linarith [(abs_le.mp (hA_diff x y)).1]
      have hstep1 := list_map_sum_le intervals
        (fun p ↦ (p.2 - p.1) * if h : 1 ≤ (p.1 + p.2) / 2 then
          I.termMetric.dist (assign ((p.1 + p.2) / 2) h x) (assign ((p.1 + p.2) / 2) h y)
        else 0)
        (fun p ↦ (p.2 - p.1) * ((4 * A y) * (∑ i : Fin k,
          if min (ratio x i) (ratio y i) ≤ (p.1 + p.2) / 2 ∧
             (p.1 + p.2) / 2 ≤ max (ratio x i) (ratio y i) then (1 : ℝ) else 0) +
          δ.dist x y))
        fun p hp ↦
          mul_le_mul_of_nonneg_left (hsep p hp) (by have hb := hinterv_bounds p hp; linarith)
      have hstep2 := list_map_filter_swap intervals (4 * A y) (δ.dist x y)
        (fun i p ↦ min (ratio x i) (ratio y i) ≤ (p.1 + p.2) / 2 ∧
          (p.1 + p.2) / 2 ≤ max (ratio x i) (ratio y i))
      have hsum_i : ∑ i : Fin k,
          ((intervals.filter (fun p ↦ min (ratio x i) (ratio y i) ≤ (p.1 + p.2) / 2 ∧
            (p.1 + p.2) / 2 ≤ max (ratio x i) (ratio y i))).map (fun p ↦ p.2 - p.1)).sum ≤
          (k : ℝ) * (6 * δ.dist x y / A y) := by
        calc _ ≤ ∑ i : Fin k, (max (ratio x i) (ratio y i) - min (ratio x i) (ratio y i)) := by
              refine sum_le_sum fun i _ ↦ ?_
              have hlo_mem : min (ratio x i) (ratio y i) ∈ b := by
                rcases le_total (ratio x i) (ratio y i) with h | h
                · rw [min_eq_left h]; exact hratio_mem x i
                · rw [min_eq_right h]; exact hratio_mem y i
              have hhi_mem : max (ratio x i) (ratio y i) ∈ b := by
                rcases le_total (ratio x i) (ratio y i) with h | h
                · rw [max_eq_right h]; exact hratio_mem y i
                · rw [max_eq_left h]; exact hratio_mem x i
              exact sum_interval_weights_le b hchain _ _ min_le_max hlo_mem hhi_mem
          _ ≤ ∑ _i : Fin k, (6 * δ.dist x y / A y) := sum_le_sum fun i _ ↦ hgap_i i
          _ = (k : ℝ) * (6 * δ.dist x y / A y) := by simp
      calc _ ≤ _ := hstep1
        _ = _ := hstep2
        _ ≤ (4 * A y) * ((k : ℝ) * (6 * δ.dist x y / A y)) + 1 * δ.dist x y := by
            rw [hsum_w]; gcongr
        _ = (24 * (k : ℝ) + 1) * δ.dist x y := by field_simp [hAy_pos.ne']; ring
  rcases le_total (A u) (A v) with h | h
  · exact hpair_wlog u v h
  · have h' := hpair_wlog v u h
    rw [δ.dist_comm v u] at h'
    refine (le_of_eq ?_).trans h'
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    split_ifs with h1
    · rw [I.termMetric.dist_comm]
    · rfl

private theorem ckr_combine_edges {V : Type*} [Fintype V] (I : ZeroExtInstance V)
    (s_lp : LpMetricSolution I) {m : ℕ} (hm : I.terminals.card ≤ m)
    (assign : ∀ α : ℝ, 1 ≤ α → V → I.terminals)
    (hassign_term : ∀ α (hα : 1 ≤ α) (t : I.terminals), assign α hα t.1 = t)
    (intervals : List (ℝ × ℝ))
    (hsum_w : (intervals.map (fun p ↦ p.2 - p.1)).sum = 1)
    (hinterv_bounds : ∀ p ∈ intervals, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2)
    (hpair_bound : ∀ u v : V,
      (intervals.map (fun p ↦ (p.2 - p.1) *
        if h : 1 ≤ (p.1 + p.2) / 2 then
          I.termMetric.dist (assign ((p.1 + p.2) / 2) h u) (assign ((p.1 + p.2) / 2) h v)
        else 0)).sum ≤ (24 * (I.terminals.card : ℝ) + 1) * s_lp.metric.dist u v) :
    steinerOpt I m ≤ (24 * (I.terminals.card : ℝ) + 1) * s_lp.cost := by
  classical
  set δ := s_lp.metric
  set k := I.terminals.card
  have hweighted_opt : steinerOpt I m ≤
      (intervals.map (fun p ↦ (p.2 - p.1) *
        if h : 1 ≤ (p.1 + p.2) / 2 then
          edgeCost I.graph I.edgeWeight (I.termMetric.pullback (assign ((p.1 + p.2) / 2) h))
        else 0)).sum := by
    have h1 : steinerOpt I m = (intervals.map (fun p ↦ (p.2 - p.1) * steinerOpt I m)).sum := by
      have hmul : ∀ L : List (ℝ × ℝ), (L.map (fun p ↦ (p.2 - p.1) * steinerOpt I m)).sum =
          (L.map (fun p ↦ p.2 - p.1)).sum * steinerOpt I m := by
        intro L; induction L with
        | nil => simp
        | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmul intervals, hsum_w, one_mul]
    rw [h1]
    refine list_map_sum_le intervals
      (fun p ↦ (p.2 - p.1) * steinerOpt I m)
      (fun p ↦ (p.2 - p.1) * if h : 1 ≤ (p.1 + p.2) / 2 then
        edgeCost I.graph I.edgeWeight (I.termMetric.pullback (assign ((p.1 + p.2) / 2) h))
      else 0) fun p hp ↦ ?_
    have hb := hinterv_bounds p hp
    have hmid1 : 1 ≤ (p.1 + p.2) / 2 := by linarith
    simp only [hmid1, ↓reduceDIte]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hinj : ∀ ⦃t₁ t₂ : V⦄, t₁ ∈ I.terminals → t₂ ∈ I.terminals →
        assign ((p.1 + p.2) / 2) hmid1 t₁ = assign ((p.1 + p.2) / 2) hmid1 t₂ → t₁ = t₂ := by
      intro t₁ t₂ ht₁ ht₂ heq
      rw [hassign_term _ hmid1 ⟨t₁, ht₁⟩, hassign_term _ hmid1 ⟨t₂, ht₂⟩] at heq
      exact congrArg Subtype.val heq
    have hagree : ∀ t₁ t₂ : I.terminals,
        I.termMetric.dist (assign ((p.1 + p.2) / 2) hmid1 t₁.1)
          (assign ((p.1 + p.2) / 2) hmid1 t₂.1) = I.termMetric.dist t₁ t₂ := fun t₁ t₂ ↦ by
      rw [hassign_term _ hmid1 t₁, hassign_term _ hmid1 t₂]
    let sol := SteinerSolution.ofAssignment (assign ((p.1 + p.2) / 2) hmid1) hinj
      I.termMetric hagree
    have hsize : sol.size ≤ m := by
      calc sol.size
          ≤ (Finset.univ.image (assign ((p.1 + p.2) / 2) hmid1)).card :=
            SteinerSolution.size_ofAssignment_le _ hinj I.termMetric hagree
        _ ≤ Fintype.card I.terminals := Finset.card_le_univ _
        _ = k := Fintype.card_coe _
        _ ≤ m := hm
    have hopt := steinerOpt_le sol hsize
    rwa [SteinerSolution.cost_ofAssignment] at hopt
  refine hweighted_opt.trans ?_
  have hswap : ∀ L : List (ℝ × ℝ),
      (L.map (fun p ↦ (p.2 - p.1) *
        if h : 1 ≤ (p.1 + p.2) / 2 then
          edgeCost I.graph I.edgeWeight (I.termMetric.pullback (assign ((p.1 + p.2) / 2) h))
        else 0)).sum =
      ∑ e ∈ I.graph.edgeFinset, I.edgeWeight e *
        (L.map (fun p ↦ (p.2 - p.1) *
          if h : 1 ≤ (p.1 + p.2) / 2 then
            Sym2.lift ⟨(I.termMetric.pullback (assign ((p.1 + p.2) / 2) h)).dist,
              (I.termMetric.pullback (assign ((p.1 + p.2) / 2) h)).dist_comm⟩ e
          else 0)).sum := by
    intro L; induction L with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs with h1
      · rw [edgeCost_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun e _ ↦ by ring
      · rw [mul_zero, zero_add]
        refine sum_congr rfl fun e _ ↦ by ring
  rw [hswap intervals, LpMetricSolution.cost, edgeCost_eq_sum, Finset.mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  have hmul : (24 * (k : ℝ) + 1) * (I.edgeWeight e * Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e) =
      I.edgeWeight e * ((24 * (k : ℝ) + 1) * Sym2.lift ⟨δ.dist, δ.dist_comm⟩ e) := by ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ (I.edgeWeight_nonneg e)
  induction e using Sym2.ind with
  | _ u v => exact hpair_bound u v

/-- Every `0EwSN` instance with `k` terminals and `m ≥ k` satisfies
`steinerOpt I m ≤ (24 * k + 1) * lpOpt I`. This CKR-style bound ensures `integralityGap f k` is
bounded above. -/
theorem steinerOpt_le_mul_lpOpt {V : Type*} [Fintype V] (I : ZeroExtInstance V)
    {m : ℕ} (hT : I.terminals.Nonempty) (hm : I.terminals.card ≤ m) :
    steinerOpt I m ≤ (24 * (I.terminals.card : ℝ) + 1) * lpOpt I := by
  classical
  have hne_lp : ({ r : ℝ | ∃ s : LpMetricSolution I, s.cost = r }).Nonempty := by
    obtain ⟨s₀, _⟩ := exists_steinerSolution_size_le_card_terminals I hT
    exact ⟨s₀.cost, s₀.toLpMetricSolution, rfl⟩
  have hk_pos : (0 : ℝ) < 24 * (I.terminals.card : ℝ) + 1 := by positivity
  rw [← div_le_iff₀' hk_pos]
  refine le_csInf hne_lp fun r ⟨s_lp, hr⟩ ↦ ?_
  rw [← hr, div_le_iff₀' hk_pos]
  set δ := s_lp.metric
  set k := I.terminals.card
  let enumT : Fin k ≃ I.terminals :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I.terminals)).symm
  have hT_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, Finset.card_pos.mpr hT⟩, mem_univ _⟩
  let A : V → ℝ := fun v ↦ Finset.univ.inf' hT_fin (fun i : Fin k ↦ δ.dist v (enumT i).1)
  have hA_le : ∀ v (i : Fin k), A v ≤ δ.dist v (enumT i).1 := fun v i ↦
    Finset.inf'_le _ (mem_univ i)
  have hA_exists : ∀ v, ∃ i : Fin k, δ.dist v (enumT i).1 = A v := fun v ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hT_fin (fun i : Fin k ↦ δ.dist v (enumT i).1)
    exact ⟨i, hi.symm⟩
  have hA_nonneg : ∀ v, 0 ≤ A v := fun v ↦ by
    obtain ⟨i, hi⟩ := hA_exists v; rw [← hi]; exact δ.dist_nonneg v (enumT i).1
  have hA_diff : ∀ u v, |A u - A v| ≤ δ.dist u v := fun u v ↦ by
    rw [abs_le]; constructor
    · obtain ⟨i, hi⟩ := hA_exists u
      linarith [hA_le v i, δ.dist_triangle v u (enumT i).1, δ.dist_comm v u]
    · obtain ⟨i, hi⟩ := hA_exists v
      linarith [hA_le u i, δ.dist_triangle u v (enumT i).1]
  have hA_term : ∀ t : I.terminals, A t.1 = 0 := fun t ↦ le_antisymm
    ((hA_le t.1 (enumT.symm t)).trans (by simp [δ.dist_self])) (hA_nonneg t.1)
  let cands (α : ℝ) (v : V) : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k ↦ δ.dist v (enumT i).1 ≤ α * A v)
  have hcands_ne : ∀ (α : ℝ), 1 ≤ α → ∀ v : V, (cands α v).Nonempty := fun α hα v ↦ by
    obtain ⟨i, hi⟩ := hA_exists v
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, by rw [hi]; nlinarith [hA_nonneg v]⟩⟩
  let assign (α : ℝ) (hα : 1 ≤ α) : V → I.terminals := fun v ↦
    if hv : v ∈ I.terminals then ⟨v, hv⟩ else enumT ((cands α v).min' (hcands_ne α hα v))
  have hassign_term : ∀ (α : ℝ) (hα : 1 ≤ α) (t : I.terminals), assign α hα t.1 = t :=
    fun α hα t ↦ by simp only [assign, t.2, ↓reduceDIte]
  have hassign_dist : ∀ (α : ℝ) (hα : 1 ≤ α) (v : V), δ.dist v (assign α hα v).1 ≤ α * A v := by
    intro α hα v
    by_cases hv : v ∈ I.terminals
    · simp only [assign, hv, ↓reduceDIte, δ.dist_self, hA_term ⟨v, hv⟩, mul_zero, le_refl]
    · simp only [assign, hv, ↓reduceDIte]
      exact (mem_filter.mp (Finset.min'_mem (cands α v) (hcands_ne α hα v))).2
  have hassign_min : ∀ (α : ℝ) (hα : 1 ≤ α) (v : V), v ∉ I.terminals → ∀ i : Fin k,
      δ.dist v (enumT i).1 ≤ α * A v → enumT.symm (assign α hα v) ≤ i := by
    intro α hα v hv i hi
    simp only [assign, hv, ↓reduceDIte, Equiv.symm_apply_apply]
    exact Finset.min'_le _ i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  let clamp : ℝ → ℝ := fun x ↦ min 2 (max 1 x)
  let ratio : V → Fin k → ℝ := fun v i ↦ if A v = 0 then 1 else clamp (δ.dist v (enumT i).1 / A v)
  let pts : Finset ℝ := ({1, 2} : Finset ℝ) ∪
    (Finset.univ.product Finset.univ).image (fun p : V × Fin k ↦ ratio p.1 p.2)
  let b : List ℝ := pts.sort (· ≤ ·)
  have h1_mem : (1 : ℝ) ∈ b := (Finset.mem_sort _).mpr (mem_union_left _ (by simp))
  have h2_mem : (2 : ℝ) ∈ b := (Finset.mem_sort _).mpr (mem_union_left _ (by simp))
  have hpts_bounds : ∀ x ∈ pts, 1 ≤ x ∧ x ≤ 2 := by
    intro x hx
    rcases mem_union.mp hx with h12 | himg
    · simp only [mem_insert, mem_singleton] at h12
      rcases h12 with rfl | rfl <;> norm_num
    · obtain ⟨⟨v, i⟩, _, rfl⟩ := mem_image.mp himg
      dsimp only [ratio, clamp]
      split_ifs
      · norm_num
      · exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hpw_le : b.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hchain : b.IsChain (· < ·) := by
    rw [List.isChain_iff_pairwise]
    have hnd : b.Pairwise (· ≠ ·) := Finset.sort_nodup pts (· ≤ ·)
    exact (hpw_le.and hnd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have hb_ne : b ≠ [] := List.ne_nil_of_mem h1_mem
  have hb_head : b.head hb_ne = 1 := by
    apply le_antisymm
    · rcases b with _ | ⟨x, xs⟩
      · exact absurd rfl hb_ne
      · rcases List.mem_cons.mp h1_mem with rfl | hxs
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_le).1 1 hxs
    · exact (hpts_bounds _ ((Finset.mem_sort _).mp (List.head_mem hb_ne))).1
  have hb_last : b.getLast hb_ne = 2 := by
    apply le_antisymm
    · exact (hpts_bounds _ ((Finset.mem_sort _).mp (List.getLast_mem hb_ne))).2
    · have hmem_last : ∀ L : List ℝ, L.Pairwise (· ≤ ·) → (hL : L ≠ []) →
          ∀ z ∈ L, z ≤ L.getLast hL := by
        intro L; induction L with
        | nil => intro _ hL; exact absurd rfl hL
        | cons x xs ih =>
          intro hpw' _ z hz
          cases xs with
          | nil => simp only [List.mem_singleton] at hz; simp [hz]
          | cons y ys =>
            have hpw'' := List.pairwise_cons.mp hpw'
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact le_trans (hpw''.1 y (List.mem_cons_self ..))
                (ih hpw''.2 (List.cons_ne_nil y ys) y (List.mem_cons_self ..))
            · exact ih hpw''.2 (List.cons_ne_nil y ys) z hmem
      exact hmem_last b hpw_le hb_ne 2 h2_mem
  let intervals : List (ℝ × ℝ) := b.zip b.tail
  have hsum_w : (intervals.map (fun p ↦ p.2 - p.1)).sum = 1 := by
    cases hb : b with
    | nil => exact absurd hb hb_ne
    | cons x xs =>
      have hhead_eq : x = 1 := by simpa [hb] using hb_head
      have hlast_eq : (x :: xs).getLast (List.cons_ne_nil x xs) = 2 := by simpa [hb] using hb_last
      have htel := sum_zip_tail_sub x xs
      simp only [intervals, hb, List.tail_cons]
      linarith
  have hinterv_bounds : ∀ p ∈ intervals, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 := by
    intro p hp
    have hlt : p.1 < p.2 := zip_tail_lt_of_isChain hchain p hp
    have h1 : p.1 ∈ pts := (Finset.mem_sort _).mp (List.of_mem_zip hp).1
    have h2 : p.2 ∈ pts := (Finset.mem_sort _).mp (List.mem_of_mem_tail (List.of_mem_zip hp).2)
    exact ⟨(hpts_bounds _ h1).1, hlt, (hpts_bounds _ h2).2⟩
  refine ckr_combine_edges I s_lp hm assign hassign_term intervals hsum_w hinterv_bounds fun u v ↦
    ckr_weighted_edge_bound I s_lp (Finset.card_pos.mpr hT) enumT A hA_nonneg hA_diff hA_term
      assign hassign_dist hassign_min ratio
      (fun w i hw ↦ by simp only [ratio, hw, ↓reduceIte, clamp]; rfl)
      b hchain
      (fun w i ↦ (Finset.mem_sort _).mpr
        (mem_union_right _ (mem_image.mpr ⟨(w, i), mem_univ _, rfl⟩)))
      hsum_w hinterv_bounds u v

/-! ### Integrality gap -/

/-- The worst-case integrality gap `IG_f(k)` of `LP-Metric` for `0EwSN(f)` over finite instances
with at most `k` terminals and positive LP optimum. -/
noncomputable def integralityGap (f : ℕ → ℕ) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (I : ZeroExtInstance (Fin n)),
    I.terminals.card ≤ k ∧ 0 < lpOpt I ∧ r = steinerOpt I (f I.terminals.card) / lpOpt I }

/-- If `f(j) ≥ j` for all `j ≤ k`, then the integrality gap set defining `integralityGap f k` is
bounded above by `24 * k + 1`. -/
theorem integralityGap_bddAbove {f : ℕ → ℕ} {k : ℕ} (hf : ∀ j ≤ k, j ≤ f j) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (I : ZeroExtInstance (Fin n)),
      I.terminals.card ≤ k ∧ 0 < lpOpt I ∧ r = steinerOpt I (f I.terminals.card) / lpOpt I } := by
  refine ⟨24 * (k : ℝ) + 1, ?_⟩
  rintro r ⟨n, I, hcard, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  have hT : I.terminals.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let s0 : LpMetricSolution I :=
      { metric := SemiMetric.zero (Fin n)
        agree_terminals := fun t₁ _ ↦
          absurd (show t₁.1 ∈ (∅ : Finset (Fin n)) from hempty ▸ t₁.2) (Finset.notMem_empty _) }
    have h0 : s0.cost = 0 := edgeCost_eq_zero_of_dist_eq_zero fun _ _ _ ↦ rfl
    linarith [lpOpt_le s0]
  have hbound := steinerOpt_le_mul_lpOpt I hT (hf I.terminals.card hcard)
  have hk : (I.terminals.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hcard
  nlinarith [hpos]

/-- Lower bound on `integralityGap f k` from a single hard instance `I` on `Fin n`. -/
theorem le_integralityGap_of_instance {f : ℕ → ℕ} {k n : ℕ} {R : ℝ}
    (hf : ∀ j ≤ k, j ≤ f j)
    (I : ZeroExtInstance (Fin n)) (hcard : I.terminals.card ≤ k) (hT : I.terminals.Nonempty)
    (hpos : 0 < lpOpt I)
    (hlower : ∀ s : SteinerSolution I, s.size ≤ f I.terminals.card → R * lpOpt I ≤ s.cost) :
    R ≤ integralityGap f k := by
  have hne : ∃ s : SteinerSolution I, s.size ≤ f I.terminals.card := by
    obtain ⟨s, hs⟩ := exists_steinerSolution_size_le_card_terminals I hT
    exact ⟨s, hs.trans (hf I.terminals.card hcard)⟩
  have hopt : R * lpOpt I ≤ steinerOpt I (f I.terminals.card) := le_steinerOpt hne hlower
  have hdiv : R ≤ steinerOpt I (f I.terminals.card) / lpOpt I := (le_div_iff₀ hpos).mpr hopt
  exact hdiv.trans (le_csSup (integralityGap_bddAbove hf) ⟨n, I, hcard, hpos, rfl⟩)

/-! ### Weighted girth and weighted diameter -/

/-- The weighted girth of a connected weighted graph `W`: the minimum total edge weight of a
simple cycle in `W.graph`. -/
noncomputable def weightedGirth {V : Type*} (W : WeightedGraph V) : ℝ :=
  sInf { r : ℝ | ∃ (v : V) (c : W.graph.Walk v v), c.IsCycle ∧ walkLength W.weight c = r }

/-- The set of cycle lengths in a finite weighted graph is finite. -/
private theorem finite_cycle_walkLengths {V : Type*} [Finite V] (W : WeightedGraph V) :
    Set.Finite
      { r : ℝ | ∃ (v : V) (c : W.graph.Walk v v), c.IsCycle ∧ walkLength W.weight c = r } := by
  classical
  have := Fintype.ofFinite V
  let listLen : List V → ℝ := fun l ↦
    ((l.zip l.tail).map fun p ↦ W.weight s(p.1, p.2)).sum
  have hwalk_eq : ∀ {u v : V} (p : W.graph.Walk u v),
      walkLength W.weight p = listLen p.support := by
    intro u v p
    induction p with
    | nil => simp [walkLength_nil, listLen]
    | cons _ q ih =>
      cases q with
      | nil => simp [walkLength_cons, walkLength_nil, listLen]
      | cons _ q' =>
        simp only [walkLength_cons, Walk.support_cons, listLen, List.tail_cons,
          List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
        linarith
  let bound : Finset (List V) :=
    (Finset.range (Fintype.card V + 2)).biUnion fun m ↦
      (Finset.univ : Finset (Fin m → V)).image List.ofFn
  refine (bound.image listLen).finite_toSet.subset ?_
  rintro r ⟨v, c, hc, rfl⟩
  rw [hwalk_eq c]
  refine Finset.mem_coe.mpr (mem_image.mpr ⟨c.support, ?_, rfl⟩)
  have hlen : c.support.length ≤ Fintype.card V + 1 := by
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have htail : c.support.tail.length ≤ Fintype.card V := hnd.length_le_card
    have hne : c.support ≠ [] := c.support_ne_nil
    cases hs : c.support with
    | nil => exact absurd hs hne
    | cons a as => simp [hs] at htail ⊢; omega
  refine mem_biUnion.mpr ⟨c.support.length, mem_range.mpr (by omega),
    mem_image.mpr ⟨fun i ↦ c.support.get i, mem_univ _, List.ofFn_get _⟩⟩

theorem weightedGirth_le_walkLength {V : Type*} [Finite V] (W : WeightedGraph V)
    {v : V} {c : W.graph.Walk v v} (hc : c.IsCycle) :
    weightedGirth W ≤ walkLength W.weight c :=
  csInf_le (finite_cycle_walkLengths W).bddBelow ⟨v, c, hc, rfl⟩

theorem exists_isCycle_walkLength_eq_weightedGirth {V : Type*} [Finite V] (W : WeightedGraph V)
    (hcyc : ¬ W.graph.IsAcyclic) :
    ∃ (v : V) (c : W.graph.Walk v v), c.IsCycle ∧ walkLength W.weight c = weightedGirth W := by
  have hfin := finite_cycle_walkLengths W
  have hne : ({ r : ℝ | ∃ (v : V) (c : W.graph.Walk v v),
      c.IsCycle ∧ walkLength W.weight c = r }).Nonempty := by
    change ¬ ∀ (v : V) (c : W.graph.Walk v v), ¬ c.IsCycle at hcyc
    push Not at hcyc
    obtain ⟨v, c, hc⟩ := hcyc
    exact ⟨walkLength W.weight c, v, c, hc, rfl⟩
  let S : Finset ℝ := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hmin_mem : S.min' hSne ∈
      { r : ℝ | ∃ (v : V) (c : W.graph.Walk v v), c.IsCycle ∧ walkLength W.weight c = r } :=
    hfin.mem_toFinset.mp (Finset.min'_mem S hSne)
  have hmin_eq : S.min' hSne = weightedGirth W := by
    apply le_antisymm
    · refine le_csInf hne fun r hr ↦ Finset.min'_le S r (hfin.mem_toFinset.mpr hr)
    · exact csInf_le hfin.bddBelow hmin_mem
  rw [hmin_eq] at hmin_mem
  exact hmin_mem

theorem weightedGirth_pos {V : Type*} [Finite V] (W : WeightedGraph V)
    (hcyc : ¬ W.graph.IsAcyclic) : 0 < weightedGirth W := by
  obtain ⟨v, c, hc, hlen⟩ := exists_isCycle_walkLength_eq_weightedGirth W hcyc
  rw [← hlen]
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | cons hadj q =>
    rw [walkLength_cons]
    linarith [W.weight_pos hadj, walkLength_nonneg W.weight W.weight_nonneg q]

/-- For a unit-weight connected graph with a cycle, `weightedGirth` equals `SimpleGraph.girth`. -/
theorem weightedGirth_unit {V : Type*} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hcyc : ¬ G.IsAcyclic) :
    weightedGirth (unitWeightedGraph G hconn) = (G.girth : ℝ) := by
  apply le_antisymm
  · obtain ⟨v, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hcyc
    calc weightedGirth (unitWeightedGraph G hconn)
        ≤ walkLength (fun _ ↦ 1) c := weightedGirth_le_walkLength (unitWeightedGraph G hconn) hc
      _ = (c.length : ℝ) := walkLength_unit c
      _ = (G.girth : ℝ) := by rw [← hlen]
  · obtain ⟨v, c, hc, hlen⟩ :=
      exists_isCycle_walkLength_eq_weightedGirth (unitWeightedGraph G hconn) hcyc
    rw [← hlen, unitWeightedGraph_weight, walkLength_unit]
    exact_mod_cast hc.girth_le_length

/-- The weighted diameter of a connected weighted graph `W`: the maximum shortest-path vertex
distance in `W`. -/
noncomputable def weightedDiam {V : Type*} (W : WeightedGraph V) : ℝ :=
  sSup { r : ℝ | ∃ u v : V, vertexDist W.graph W.weight u v = r }

private theorem finite_vertexDists {V : Type*} [Finite V] (W : WeightedGraph V) :
    Set.Finite { r : ℝ | ∃ u v : V, vertexDist W.graph W.weight u v = r } := by
  have h : { r : ℝ | ∃ u v : V, vertexDist W.graph W.weight u v = r } =
      Set.range (fun p : V × V ↦ vertexDist W.graph W.weight p.1 p.2) := by
    ext r; simp [Prod.exists]
  rw [h]
  exact Set.finite_range _

theorem vertexDist_le_weightedDiam {V : Type*} [Finite V] (W : WeightedGraph V) (u v : V) :
    vertexDist W.graph W.weight u v ≤ weightedDiam W :=
  le_csSup (finite_vertexDists W).bddAbove ⟨u, v, rfl⟩

theorem weightedDiam_nonneg {V : Type*} [Finite V] [Nonempty V] (W : WeightedGraph V) :
    0 ≤ weightedDiam W := by
  obtain ⟨v⟩ := ‹Nonempty V›
  calc (0 : ℝ) = vertexDist W.graph W.weight v v := (vertexDist_self W.weight_nonneg v).symm
    _ ≤ weightedDiam W := vertexDist_le_weightedDiam W v v

theorem weightedDiam_le_iff {V : Type*} [Finite V] [Nonempty V] (W : WeightedGraph V) {B : ℝ} :
    weightedDiam W ≤ B ↔ ∀ u v : V, vertexDist W.graph W.weight u v ≤ B := by
  constructor
  · intro h u v
    exact (vertexDist_le_weightedDiam W u v).trans h
  · intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    refine csSup_le ⟨_, v, v, rfl⟩ ?_
    rintro r ⟨u, w, rfl⟩
    exact h u w

/-- For a unit-weight connected finite graph, `weightedDiam` equals `SimpleGraph.diam`. -/
theorem weightedDiam_unit {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hconn : G.Connected) :
    weightedDiam (unitWeightedGraph G hconn) = (G.diam : ℝ) := by
  have hediam : G.ediam ≠ ⊤ := by
    classical
    have := Fintype.ofFinite V
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) ?_
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    obtain ⟨p⟩ := hconn u v
    calc G.edist u v ≤ (p.bypass.length : ℕ∞) := SimpleGraph.edist_le p.bypass
      _ ≤ (Fintype.card V : ℕ∞) := by
        exact_mod_cast le_of_lt (p.bypass_isPath.length_lt)
  apply le_antisymm
  · rw [weightedDiam_le_iff]
    intro u v
    rw [unitWeightedGraph_graph, unitWeightedGraph_weight, vertexDist_unit_eq_dist hconn]
    exact_mod_cast G.dist_le_diam hediam
  · obtain ⟨u, v, huv⟩ := SimpleGraph.exists_dist_eq_diam (G := G)
    have hle := vertexDist_le_weightedDiam (unitWeightedGraph G hconn) u v
    rw [unitWeightedGraph_graph, unitWeightedGraph_weight,
      vertexDist_unit_eq_dist hconn, huv] at hle
    exact hle

end Papers.arxiv_2401_09585
