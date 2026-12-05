module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rockel-Wolff, "A Fast
   3-Approximation for the Capacitated Tree Cover Problem with Edge Loads", arXiv:2404.10638
   (v1), https://arxiv.org/abs/2404.10638. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10638.Defs
public import Papers.arxiv_2404_10638.LPAlgorithm
public import Papers.arxiv_2404_10638.RoundingAnalysis
public import Papers.arxiv_2404_10638.IntegralityGap
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Papers.arxiv_2404_10638.LPOptimality
import Papers.arxiv_2404_10638.RoundingBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: 3-Approximation Algorithm and Exact Integrality Gap

This module assembles the end-to-end 3-approximation guarantee (Theorem 1, `TreeCover.tex:80-82`)
and exact LP integrality-gap characterization (Section 6 Corollary, `TreeCover.tex:759-762`) for
Benjamin Rockel-Wolff, *"A Fast 3-Approximation for the Capacitated Tree Cover Problem with Edge
Loads"* (`arXiv:2404.10638v1`).

## Main declarations

* `Papers.arxiv_2404_10638.algEdgeSeq`, `Papers.arxiv_2404_10638.algForest`: sorted edge
  sequence and `α = 2 / 3` rounded-and-split integral forest on any finite graph `G`.
* `Papers.arxiv_2404_10638.algForest_isFeasibleForest`,
  `Papers.arxiv_2404_10638.algForest_forestCost_le_three_mul_lpOptVal`,
  `Papers.arxiv_2404_10638.algForest_forestCost_le_three_mul_optVal`: feasibility and
  3-approximation when `c(e) ≤ γ` for all edges.
* `Papers.arxiv_2404_10638.truncateEdgeCosts`, `Papers.arxiv_2404_10638.fullAlgForest`,
  `Papers.arxiv_2404_10638.fullAlgForest_isFeasibleForest`,
  `Papers.arxiv_2404_10638.fullAlgForest_forestCost_le_three_mul_optVal`,
  `Papers.arxiv_2404_10638.theorem_one_three_approx`: general 3-approximation without
  `HasBoundedEdgeCosts` via cost truncation `c'(e) = min(c(e), γ)` and heavy-edge pruning
  (`TreeCover.tex:90`).
* `Papers.arxiv_2404_10638.optVal_le_three_mul_lpOptVal`,
  `Papers.arxiv_2404_10638.integrality_gap_le_three`,
  `Papers.arxiv_2404_10638.integrality_gap_eq_three`: upper bound `OPT ≤ 3 * OPT_LP` and
  combining Corollary establishing that the LP integrality gap is `3` (`TreeCover.tex:759-762`).

## Source correspondence

* Section 2, Theorem 1 (`TreeCover.tex:80-82`) and Section 3 reduction (`TreeCover.tex:90`):
  `algEdgeSeq`, `algForest`, `truncateEdgeCosts`, `fullAlgForest`,
  `fullAlgForest_isFeasibleForest`, `fullAlgForest_forestCost_le_three_mul_optVal`,
  `theorem_one_three_approx`.
* Section 6, Corollary (`TreeCover.tex:759-762`): `optVal_le_three_mul_lpOptVal`,
  `integrality_gap_le_three`, `integrality_gap_eq_three`.

## Formalization Notes

* None in this module. (The asymptotic running time `O(m log n)` stated in Theorem 1 is not
  modeled in Lean's mathematical formalization; all correctness and approximation bounds hold
  unconditionally, even generalizing from `b v < 1` to `b v ≤ 1`.)
-/

public section

namespace Papers.arxiv_2404_10638

open scoped BigOperators Topology

section BoundedCostAlgorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Canonical edge ordering sorted monotonically by reduced cost `(c(e) - γ) / (1 + u(e))`
(`TreeCover.tex:126,140`). -/
noncomputable def algEdgeSeq (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fin G.edgeFinset.card ≃ G.edgeFinset :=
  (exists_sorted_edgeSeq I G).choose

omit [DecidableEq V] in
theorem algEdgeSeq_monotone (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Monotone fun i : Fin G.edgeFinset.card ↦
      (I.c (algEdgeSeq I G i).1 - I.gamma) / (1 + I.u (algEdgeSeq I G i).1) :=
  (exists_sorted_edgeSeq I G).choose_spec

/-- Integral forest produced by solving LP (5)--(8) with `algEdgeSeq`, threshold-rounding at
`α = 2 / 3`, and splitting overloaded trees (`TreeCover.tex:80-82, 336-342, 711`). -/
noncomputable def algForest (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : SimpleGraph V := by
  classical
  exact finalForest I G (algEdgeSeq I G) (2 / 3) (by norm_num)

theorem algForest_def (I : TreeCoverInstance V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    algForest I G =
      let _ : DecidableRel (roundedGraph I G (algEdgeSeq I G) (2 / 3)).Adj := Classical.decRel _
      finalForest I G (algEdgeSeq I G) (2 / 3) (by norm_num) := by
  classical
  rfl

theorem algForest_isFeasibleForest (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsFeasibleForest I (algForest I G) := by
  classical
  rw [algForest_def]
  exact finalForest_isFeasibleForest (I := I) (G := G) (edgeSeq := algEdgeSeq I G)
    (α := 2 / 3) (by norm_num)

theorem algForest_forestCost_le_three_mul_lpObjX (I : TreeCoverInstance V) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    forestCost I (algForest I G) ≤ 3 * lpObjX I G (algoX I G (algEdgeSeq I G)) := by
  classical
  rw [algForest_def]
  exact finalForest_forestCost_le_three_mul_lpObjX (I := I) (G := G) (edgeSeq := algEdgeSeq I G)

theorem algForest_forestCost_le_three_mul_lpObjX_of_feasible (I : TreeCoverInstance V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbnd : I.HasBoundedEdgeCosts)
    {x : Sym2 V → ℝ} (hx : IsLPFeasibleX I G x) :
    forestCost I (algForest I G) ≤ 3 * lpObjX I G x :=
  (algForest_forestCost_le_three_mul_lpObjX I G).trans
    (mul_le_mul_of_nonneg_left
      (algoX_optimality I G hbnd (algEdgeSeq I G) (algEdgeSeq_monotone I G) hx) (by norm_num))

/-- When `c(e) ≤ γ` for all edges, `algForest I ⊤` costs at most `3 * OPT_LP(I)`. -/
theorem algForest_forestCost_le_three_mul_lpOptVal (I : TreeCoverInstance V)
    (hbnd : I.HasBoundedEdgeCosts) :
    forestCost I (algForest I ⊤) ≤ 3 * lpOptVal I := by
  have hle : forestCost I (algForest I ⊤) / 3 ≤ lpOptVal I := by
    refine le_lpOptVal_of_forall I fun x hx ↦ ?_
    have h3 := algForest_forestCost_le_three_mul_lpObjX_of_feasible I ⊤ hbnd hx
    linarith
  linarith

/-- When `c(e) ≤ γ` for all edges, `algForest I ⊤` costs at most `3 * OPT(I)`. -/
theorem algForest_forestCost_le_three_mul_optVal (I : TreeCoverInstance V)
    (hbnd : I.HasBoundedEdgeCosts) :
    forestCost I (algForest I ⊤) ≤ 3 * optVal I := by
  obtain ⟨F, hF, hcost⟩ := exists_optimal_forest I
  rw [← hcost]
  classical
  have hlp := algForest_forestCost_le_three_mul_lpObjX_of_feasible I ⊤ hbnd
    (integral_forest_isLPFeasibleX I (le_top : F ≤ ⊤) hF)
  rwa [integral_forest_lpObjX_eq I (le_top : F ≤ ⊤) hF] at hlp

end BoundedCostAlgorithm

section EdgeCostTruncationAndTheoremOne

/-- Truncate edge costs to `c'(e) = min(c(e), γ)` (`TreeCover.tex:90`), preserving metricity and
load-cost monotonicity while guaranteeing `HasBoundedEdgeCosts`. -/
@[expose] def truncateEdgeCosts {V : Type*} (I : TreeCoverInstance V) : TreeCoverInstance V where
  b := I.b
  c e := min (I.c e) I.gamma
  u := I.u
  gamma := I.gamma
  b_nonneg := I.b_nonneg
  b_le_one := I.b_le_one
  c_metric :=
    { nonneg := fun e ↦ le_min (I.c_nonneg e) I.gamma_nonneg
      diag_zero := fun v ↦ by simp [I.c_metric.diag_zero v, I.gamma_nonneg]
      tri := fun x y z ↦ by
        by_cases hxy : I.c s(x, y) ≤ I.gamma <;> by_cases hyz : I.c s(y, z) ≤ I.gamma
        · rw [min_eq_left hxy, min_eq_left hyz]
          exact (min_le_left _ _).trans (I.c_metric.tri x y z)
        · have hyz' : I.gamma ≤ I.c s(y, z) := le_of_not_ge hyz
          rw [min_eq_right hyz']
          exact (min_le_right _ _).trans
            (le_add_of_nonneg_left (le_min (I.c_nonneg _) I.gamma_nonneg))
        · have hxy' : I.gamma ≤ I.c s(x, y) := le_of_not_ge hxy
          rw [min_eq_right hxy']
          exact (min_le_right _ _).trans
            (le_add_of_nonneg_right (le_min (I.c_nonneg _) I.gamma_nonneg))
        · have hxy' : I.gamma ≤ I.c s(x, y) := le_of_not_ge hxy
          have hyz' : I.gamma ≤ I.c s(y, z) := le_of_not_ge hyz
          rw [min_eq_right hxy', min_eq_right hyz']
          have := I.gamma_nonneg
          exact (min_le_right _ _).trans (by linarith) }
  u_metric := I.u_metric
  u_lt_imp_c_le e f hlt := min_le_min_right I.gamma (I.u_lt_imp_c_le e f hlt)
  gamma_nonneg := I.gamma_nonneg

@[simp]
theorem truncateEdgeCosts_b {V : Type*} (I : TreeCoverInstance V) (v : V) :
    (truncateEdgeCosts I).b v = I.b v := rfl

@[simp]
theorem truncateEdgeCosts_c {V : Type*} (I : TreeCoverInstance V) (e : Sym2 V) :
    (truncateEdgeCosts I).c e = min (I.c e) I.gamma := rfl

@[simp]
theorem truncateEdgeCosts_u {V : Type*} (I : TreeCoverInstance V) (e : Sym2 V) :
    (truncateEdgeCosts I).u e = I.u e := rfl

@[simp]
theorem truncateEdgeCosts_gamma {V : Type*} (I : TreeCoverInstance V) :
    (truncateEdgeCosts I).gamma = I.gamma := rfl

theorem truncateEdgeCosts_hasBoundedEdgeCosts {V : Type*} (I : TreeCoverInstance V) :
    (truncateEdgeCosts I).HasBoundedEdgeCosts := fun e ↦ by
  simp only [truncateEdgeCosts_c, truncateEdgeCosts_gamma]
  exact min_le_right _ _

theorem truncateEdgeCosts_hasStrictVertexLoads {V : Type*} (I : TreeCoverInstance V)
    (hI : I.HasStrictVertexLoads) : (truncateEdgeCosts I).HasStrictVertexLoads :=
  hI

section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lpOptVal_truncateEdgeCosts_le (I : TreeCoverInstance V) :
    lpOptVal (truncateEdgeCosts I) ≤ lpOptVal I := by
  refine le_lpOptVal_of_forall I fun x hx ↦ ?_
  have hx' : IsLPFeasibleX (truncateEdgeCosts I) ⊤ x :=
    ⟨hx.support_subset, hx.nonneg, hx.le_one, hx.forest, hx.load⟩
  have hobj : lpObjX (truncateEdgeCosts I) ⊤ x ≤ lpObjX I ⊤ x := by
    rw [lpObjX_def, lpObjX_def]
    simp only [truncateEdgeCosts_c, truncateEdgeCosts_gamma]
    refine add_le_add ?_ le_rfl
    exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hx.nonneg e)
  exact (lpOptVal_le_lpObjX (truncateEdgeCosts I) hx').trans hobj

omit [DecidableEq V] in
theorem optVal_truncateEdgeCosts_le (I : TreeCoverInstance V) :
    optVal (truncateEdgeCosts I) ≤ optVal I := by
  obtain ⟨F, hF, hcost⟩ := exists_optimal_forest I
  rw [← hcost]
  classical
  have hF' : IsFeasibleForest (truncateEdgeCosts I) F := by
    rw [isFeasibleForest_iff] at hF ⊢
    refine ⟨hF.1, fun C ↦ ?_⟩
    have hC := hF.2 C
    rw [componentLoad_def] at hC ⊢
    simpa only [truncateEdgeCosts_b, truncateEdgeCosts_u] using hC
  have hobj : forestCost (truncateEdgeCosts I) F ≤ forestCost I F := by
    rw [← integral_forest_lpObjX_eq (truncateEdgeCosts I) (le_top : F ≤ ⊤) hF',
      ← integral_forest_lpObjX_eq I (le_top : F ≤ ⊤) hF, lpObjX_def, lpObjX_def]
    simp only [truncateEdgeCosts_c, truncateEdgeCosts_gamma]
    refine add_le_add ?_ le_rfl
    exact Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by
        simp only [indicatorOfForest_apply]; split_ifs <;> norm_num)
  exact (optVal_le_forestCost (truncateEdgeCosts I) hF').trans hobj

/-- Full algorithm on arbitrary instances: run `algForest` on `truncateEdgeCosts I` and remove
any edge with `I.c e > I.gamma` (`TreeCover.tex:80-82, 90`). -/
noncomputable def fullAlgForest (I : TreeCoverInstance V) : SimpleGraph V := by
  classical
  let F' := algForest (truncateEdgeCosts I) ⊤
  exact SimpleGraph.fromEdgeSet { e ∈ F'.edgeSet | I.c e ≤ I.gamma }

private lemma fullAlgForest_le (I : TreeCoverInstance V) :
    fullAlgForest I ≤ algForest (truncateEdgeCosts I) ⊤ := by
  classical
  intro u v huv
  unfold fullAlgForest at huv
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  exact (SimpleGraph.mem_edgeSet _).mp huv.1.1

theorem fullAlgForest_isFeasibleForest (I : TreeCoverInstance V) :
    IsFeasibleForest I (fullAlgForest I) := by
  classical
  let F := fullAlgForest I
  let F' := algForest (truncateEdgeCosts I) ⊤
  have hF' := (isFeasibleForest_iff (truncateEdgeCosts I) F').mp
    (algForest_isFeasibleForest (truncateEdgeCosts I) ⊤)
  have hFF' : F ≤ F' := fullAlgForest_le I
  rw [isFeasibleForest_iff]
  refine ⟨hF'.1.anti hFF', fun C ↦ ?_⟩
  refine C.ind fun v ↦ ?_
  let C' := F'.connectedComponentMk v
  have hsubV : componentVerts F (F.connectedComponentMk v) ⊆ componentVerts F' C' := by
    intro w hw
    rw [mem_componentVerts_iff, SimpleGraph.ConnectedComponent.eq] at hw ⊢
    exact hw.mono hFF'
  have hsubE : inducedEdges F (componentVerts F (F.connectedComponentMk v)) ⊆
      inducedEdges F' (componentVerts F' C') :=
    (inducedEdges_mono_left hFF' _).trans (inducedEdges_mono_right F' hsubV)
  have hbv : ∑ w ∈ componentVerts F (F.connectedComponentMk v), I.b w ≤
      ∑ w ∈ componentVerts F' C', (truncateEdgeCosts I).b w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubV fun _ _ _ ↦ I.b_nonneg _
  have hue : ∑ e ∈ inducedEdges F (componentVerts F (F.connectedComponentMk v)), I.u e ≤
      ∑ e ∈ inducedEdges F' (componentVerts F' C'), (truncateEdgeCosts I).u e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubE fun _ _ _ ↦ I.u_nonneg _
  have hload := hF'.2 C'
  rw [componentLoad_def] at hload ⊢
  linarith

theorem fullAlgForest_forestCost_eq (I : TreeCoverInstance V) :
    forestCost I (fullAlgForest I) =
      forestCost (truncateEdgeCosts I) (algForest (truncateEdgeCosts I) ⊤) := by
  classical
  let F := fullAlgForest I
  let F' := algForest (truncateEdgeCosts I) ⊤
  have hF_isFeas := fullAlgForest_isFeasibleForest I
  have hF'_isFeas := algForest_isFeasibleForest (truncateEdgeCosts I) ⊤
  have hF_edge : F.edgeFinset = F'.edgeFinset.filter (fun e ↦ I.c e ≤ I.gamma) := by
    ext e
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    change e ∈ (SimpleGraph.fromEdgeSet { e ∈ F'.edgeSet | I.c e ≤ I.gamma }).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨fun ⟨⟨heF', hle⟩, _⟩ ↦ ⟨heF', hle⟩, fun ⟨heF', hle⟩ ↦ ⟨⟨heF', hle⟩, ?_⟩⟩
    exact F'.not_isDiag_of_mem_edgeSet heF'
  let E_keep := F'.edgeFinset.filter (fun e ↦ I.c e ≤ I.gamma)
  let E_drop := F'.edgeFinset.filter (fun e ↦ ¬ I.c e ≤ I.gamma)
  have hdisj : Disjoint E_keep E_drop :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : F'.edgeFinset = E_keep ∪ E_drop := by
    ext e; simp only [E_keep, E_drop, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_E : F'.edgeFinset.card = F.edgeFinset.card + E_drop.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hF_edge]
  have hcard_F := card_connectedComponent_of_isAcyclic F hF_isFeas.1
  have hcard_F' := card_connectedComponent_of_isAcyclic F' hF'_isFeas.1
  have hcard_comp : (Nat.card F.ConnectedComponent : ℝ) =
      (Nat.card F'.ConnectedComponent : ℝ) + (E_drop.card : ℝ) := by
    exact_mod_cast (by omega :
      Nat.card F.ConnectedComponent = Nat.card F'.ConnectedComponent + E_drop.card)
  have hsum_keep : ∑ e ∈ F.edgeFinset, I.c e =
      ∑ e ∈ E_keep, (truncateEdgeCosts I).c e := by
    rw [hF_edge]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [truncateEdgeCosts_c, min_eq_left (Finset.mem_filter.mp he).2]
  have hsum_drop : I.gamma * (E_drop.card : ℝ) =
      ∑ e ∈ E_drop, (truncateEdgeCosts I).c e := by
    have hconst : ∑ e ∈ E_drop, (truncateEdgeCosts I).c e = ∑ _e ∈ E_drop, I.gamma := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [truncateEdgeCosts_c, min_eq_right (le_of_not_ge (Finset.mem_filter.mp he).2)]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [forestCost_eq_forestCostWith I F, forestCost_eq_forestCostWith (truncateEdgeCosts I) F']
  change (∑ e ∈ F.edgeFinset, I.c e) + I.gamma * (Nat.card F.ConnectedComponent : ℝ) =
    (∑ e ∈ F'.edgeFinset, (truncateEdgeCosts I).c e) +
      (truncateEdgeCosts I).gamma * (Nat.card F'.ConnectedComponent : ℝ)
  have hsum_F' : ∑ e ∈ F'.edgeFinset, (truncateEdgeCosts I).c e =
      (∑ e ∈ E_keep, (truncateEdgeCosts I).c e) + ∑ e ∈ E_drop, (truncateEdgeCosts I).c e := by
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
  rw [hsum_F', hsum_keep, hcard_comp, truncateEdgeCosts_gamma]
  linarith

/-- For every instance `I` (even without `c(e) ≤ γ`), `fullAlgForest I` has cost at most
`3 * OPT_LP(I)`. -/
theorem fullAlgForest_forestCost_le_three_mul_lpOptVal (I : TreeCoverInstance V) :
    forestCost I (fullAlgForest I) ≤ 3 * lpOptVal I := by
  rw [fullAlgForest_forestCost_eq]
  have h1 := algForest_forestCost_le_three_mul_lpOptVal (truncateEdgeCosts I)
    (truncateEdgeCosts_hasBoundedEdgeCosts I)
  have h2 := lpOptVal_truncateEdgeCosts_le I
  linarith

/-- For every instance `I` (even without `c(e) ≤ γ`), `fullAlgForest I` has cost at most
`3 * OPT(I)`. -/
theorem fullAlgForest_forestCost_le_three_mul_optVal (I : TreeCoverInstance V) :
    forestCost I (fullAlgForest I) ≤ 3 * optVal I := by
  rw [fullAlgForest_forestCost_eq]
  have h1 := algForest_forestCost_le_three_mul_optVal (truncateEdgeCosts I)
    (truncateEdgeCosts_hasBoundedEdgeCosts I)
  have h2 := optVal_truncateEdgeCosts_le I
  linarith

/-- Theorem 1 (`TreeCover.tex:80-82`): for every instance `I`, `fullAlgForest I` is a feasible
integral forest cover whose cost is at most `3 * OPT_LP(I)` and at most `3 * OPT(I)`. -/
theorem theorem_one_three_approx (I : TreeCoverInstance V) :
    IsFeasibleForest I (fullAlgForest I) ∧
      forestCost I (fullAlgForest I) ≤ 3 * lpOptVal I ∧
      forestCost I (fullAlgForest I) ≤ 3 * optVal I :=
  ⟨fullAlgForest_isFeasibleForest I,
    fullAlgForest_forestCost_le_three_mul_lpOptVal I,
    fullAlgForest_forestCost_le_three_mul_optVal I⟩

end

end EdgeCostTruncationAndTheoremOne

section IntegralityGapCorollary

/-- Section 6 upper bound (`TreeCover.tex:759-762`): `OPT(I) ≤ 3 * OPT_LP(I)` for all instances.
-/
theorem optVal_le_three_mul_lpOptVal {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) :
    optVal I ≤ 3 * lpOptVal I :=
  (optVal_le_forestCost I (fullAlgForest_isFeasibleForest I)).trans
    (fullAlgForest_forestCost_le_three_mul_lpOptVal I)

/-- Every instance with `0 < OPT_LP(I)` has integrality gap ratio `OPT(I) / OPT_LP(I) ≤ 3`. -/
theorem integrality_gap_le_three {V : Type*} [Fintype V] [DecidableEq V]
    (I : TreeCoverInstance V) (hlp : 0 < lpOptVal I) :
    optVal I / lpOptVal I ≤ 3 :=
  (div_le_iff₀ hlp).mpr (optVal_le_three_mul_lpOptVal I)

/-- Section 6 Corollary (`TreeCover.tex:759-762`): the integrality gap of the LP relaxation (1)--(4)
is `3`, combining the universal upper bound `OPT / OPT_LP ≤ 3` with the tight lower-bound
family `I_{k, 1/k^2}` tending to `3`. -/
theorem integrality_gap_eq_three :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (I : TreeCoverInstance V),
        optVal I ≤ 3 * lpOptVal I) ∧
      (∀ {V : Type*} [Fintype V] [DecidableEq V] (I : TreeCoverInstance V),
        0 < lpOptVal I → optVal I / lpOptVal I ≤ 3) ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          if hk : 3 ≤ k then
            let I := gapInstance k (1 / (k : ℝ) ^ 2) (eps_inv_sq_pos hk) (eps_inv_sq_lt_half hk)
            optVal I / lpOptVal I
          else 0)
        Filter.atTop (𝓝 3) :=
  ⟨fun I ↦ optVal_le_three_mul_lpOptVal I,
    fun I hlp ↦ integrality_gap_le_three I hlp,
    integrality_gap_at_least_three⟩

/-- End-to-end non-vacuity sanity check: `fullAlgForest witnessInstance` is feasible and meets
the 3-approximation bound on the concrete `Fin 3` witness from `Defs.lean`. -/
theorem witnessInstance_three_approx_check :
    IsFeasibleForest witnessInstance (fullAlgForest witnessInstance) ∧
      forestCost witnessInstance (fullAlgForest witnessInstance) ≤
        3 * lpOptVal witnessInstance ∧
      forestCost witnessInstance (fullAlgForest witnessInstance) ≤
        3 * optVal witnessInstance :=
  theorem_one_three_approx witnessInstance

end IntegralityGapCorollary

end Papers.arxiv_2404_10638

end
