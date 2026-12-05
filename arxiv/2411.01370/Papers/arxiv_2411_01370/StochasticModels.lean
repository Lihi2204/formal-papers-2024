module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.ScenarioTree

import Mathlib.Topology.Order.Compact

/-!
# Risk-Averse Multistage and Two-Stage Stochastic Capacity Planning Models

This module formalizes the risk-averse multistage and two-stage stochastic capacity planning
programs over finite scenario trees under expected conditional risk measures (ECRMs) under
standard Lean axioms. We prove the exact Rockafellar–Uryasev equivalence between the extensive-form
mixed-integer programs and their nested tree ECRM representations, prove existence of optimal
solutions for the multistage and two-stage models and their LP relaxations, establish ordering
inequalities including `0 ≤ vmsR`, and prove monotonicity in the risk-attitude parameter `λ`.

## Main declarations

- `Papers.arxiv_2411_01370.StochCapacityParams`,
  `Papers.arxiv_2411_01370.StochCapacityParams.extensiveObj`,
  `Papers.arxiv_2411_01370.StochCapacityParams.treeECRMObj`,
  `Papers.arxiv_2411_01370.StochCapacityParams.nestedSubtreeRisk`: stochastic capacity planning
  parameters, extensive objective, tree ECRM objective, and recursive nested ECRM.
- `Papers.arxiv_2411_01370.StochCapacityParams.IsMSLPFeasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsTSLPFeasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsMSFeasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.IsTSFeasible`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zMSLP`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zTSLP`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zMSR`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zTSR`,
  `Papers.arxiv_2411_01370.StochCapacityParams.vmsR`: feasibility, optimality, optimal values, and
  the value of risk-averse multistage stochastic programming.
- `Papers.arxiv_2411_01370.StochCapacityParams.root_add_nestedSubtreeRisk_eq_treeECRMObj`,
  `Papers.arxiv_2411_01370.StochCapacityParams.isLeast_extensiveObj_eta_u`: nested ECRM tower
  identity and Rockafellar–Uryasev extensive-form equivalence.
- `Papers.arxiv_2411_01370.StochCapacityParams.exists_isMSLPOptimal`,
  `Papers.arxiv_2411_01370.StochCapacityParams.exists_isTSLPOptimal`,
  `Papers.arxiv_2411_01370.StochCapacityParams.exists_isMSOptimal`,
  `Papers.arxiv_2411_01370.StochCapacityParams.exists_isTSOptimal`,
  `Papers.arxiv_2411_01370.StochCapacityParams.vmsR_nonneg`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zMSR_mono_lambda`,
  `Papers.arxiv_2411_01370.StochCapacityParams.zTSR_mono_lambda`: optimal attainment, value
  ordering, and risk-attitude monotonicity.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 2.3, Models `(9)`–`(11)`: `StochCapacityParams`, `extensiveObj`, `treeECRMObj`,
  `nestedSubtreeRisk`, `IsMSFeasible`, `IsTSFeasible`, `zMSR`, `zTSR`, `vmsR`, `vmsR_nonneg`,
  `root_add_nestedSubtreeRisk_eq_treeECRMObj`, `isLeast_extensiveObj_eta_u`.
- Proposition 1 and Appendix B:
  `zMSR_mono_lambda`, `zTSR_mono_lambda`, `zMSR_lt_of_lam_lt`, `zTSR_lt_of_lam_lt`,
  `exists_isMSLPOptimal`, `exists_isTSLPOptimal`, `exists_isMSOptimal`, `exists_isTSOptimal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_01370

/-! ### Risk-averse multistage and two-stage stochastic capacity planning -/

/-- Problem parameters for risk-averse multistage and two-stage stochastic capacity planning over a
finite scenario tree `tree` with `M > 0` facilities and `N > 0` customer sites. -/
structure StochCapacityParams (T M N : ℕ) {V : Type*} [Fintype V]
    (tree : ScenarioTree T V) where
  /-- Number of facilities is positive. -/
  hM : 0 < M
  /-- Number of customer sites is positive. -/
  hN : 0 < N
  /-- Per-unit maintenance cost `f_{ti}` in stage `t` at facility `i`. -/
  maintCost : Fin T → Fin M → ℝ
  /-- Per-unit operational cost `c_{tij}` serving site `j` from facility `i` in stage `t`. -/
  opCost : Fin T → Fin M → Fin N → ℝ
  /-- Unit service capacity `h_{ti}` of facility `i` in stage `t`. -/
  unitCap : Fin T → Fin M → ℝ
  /-- Node-specific customer demand `d_{nj}` at scenario node `n` and site `j`. -/
  demand : V → Fin N → ℝ
  /-- Stagewise risk-attitude weight `λ_t ∈ [0, 1]` interpolating expectation and CVaR. -/
  lam : Fin T → ℝ
  /-- Stagewise CVaR confidence level `α_t ∈ (0, 1)`. -/
  alpha : Fin T → ℝ
  /-- Maintenance costs are nonnegative. -/
  maintCost_nonneg : ∀ t i, 0 ≤ maintCost t i
  /-- Operational costs are nonnegative. -/
  opCost_nonneg : ∀ t i j, 0 ≤ opCost t i j
  /-- Unit service capacities are strictly positive. -/
  unitCap_pos : ∀ t i, 0 < unitCap t i
  /-- Node customer demands are nonnegative. -/
  demand_nonneg : ∀ n j, 0 ≤ demand n j
  /-- Risk-attitude weights lie in `[0, 1]`. -/
  lam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℝ) 1
  /-- Confidence levels lie in `(0, 1)`. -/
  alpha_mem : ∀ t, alpha t ∈ Set.Ioo (0 : ℝ) 1

namespace StochCapacityParams

variable {T M N : ℕ} {V : Type*} [Fintype V] {tree : ScenarioTree T V}
  (P : StochCapacityParams T M N tree)

lemma lam_nonneg (t : Fin T) : 0 ≤ P.lam t := (P.lam_mem t).1
lemma lam_le_one (t : Fin T) : P.lam t ≤ 1 := (P.lam_mem t).2
lemma one_sub_lam_nonneg (t : Fin T) : 0 ≤ 1 - P.lam t := sub_nonneg.mpr (P.lam_le_one t)
lemma one_sub_alpha_pos (t : Fin T) : 0 < 1 - P.alpha t := sub_pos.mpr (P.alpha_mem t).2

/-- Demand-aggregation matrix `A` associated with `P`. -/
def matA : Matrix (Fin N) (Fin M × Fin N) ℝ := demandMatrix M N

/-- Stagewise capacity-utilization matrix `B_t` associated with `P`. -/
noncomputable def matB (t : Fin T) : Matrix (Fin M) (Fin M × Fin N) ℝ :=
  capacityMatrix (P.unitCap t)

/-- Required resource units `(B_{t_n} y_n)_i = (∑_j y_{nij}) / h_{t_n, i}` at node `n` and
facility `i`. -/
noncomputable def reqCap (n : V) (y : V → Fin M → Fin N → ℝ) (i : Fin M) : ℝ :=
  (∑ j : Fin N, y n i j) / P.unitCap (tree.stage n) i

/-- Unfolding formula for `StochCapacityParams.reqCap`. -/
lemma reqCap_def (n : V) (y : V → Fin M → Fin N → ℝ) (i : Fin M) :
    P.reqCap n y i = (∑ j : Fin N, y n i j) / P.unitCap (tree.stage n) i := rfl

/-- Exact agreement between scalar `P.reqCap n y` and matrix-vector product
`P.matB (tree.stage n) *ᵥ (fun p ↦ y n p.1 p.2)`. -/
@[simp]
theorem reqCap_eq_matB_mulVec (n : V) (y : V → Fin M → Fin N → ℝ) :
    P.reqCap n y = P.matB (tree.stage n) *ᵥ fun p ↦ y n p.1 p.2 := by
  ext i; simp [reqCap, matB]

/-- Required capacity `P.reqCap n y i` is nonnegative for nonnegative allocations. -/
lemma reqCap_nonneg {n : V} {y : V → Fin M → Fin N → ℝ} {i : Fin M}
    (hy : ∀ j, 0 ≤ y n i j) : 0 ≤ P.reqCap n y i :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ hy j) (P.unitCap_pos (tree.stage n) i).le

/-- Equivalence between `P.reqCap n y i ≤ cap` and scalar capacity constraint. -/
lemma reqCap_le_iff (n : V) (y : V → Fin M → Fin N → ℝ) (i : Fin M) (cap : ℝ) :
    P.reqCap n y i ≤ cap ↔ ∑ j : Fin N, y n i j ≤ P.unitCap (tree.stage n) i * cap := by
  rw [reqCap, div_le_iff₀ (P.unitCap_pos (tree.stage n) i), mul_comm]

/-- Node-modified maintenance cost `f̃_n`. -/
def tildeMaint (n : V) (i : Fin M) : ℝ :=
  if (tree.stage n).val = 0 then P.maintCost (tree.stage n) i
  else (1 - P.lam (tree.stage n)) * P.maintCost (tree.stage n) i

/-- Unfolding formula for `StochCapacityParams.tildeMaint`. -/
lemma tildeMaint_def (n : V) (i : Fin M) :
    P.tildeMaint n i =
      if (tree.stage n).val = 0 then P.maintCost (tree.stage n) i
      else (1 - P.lam (tree.stage n)) * P.maintCost (tree.stage n) i := rfl

/-- Node-modified operational cost `c̃_n`. -/
def tildeOp (n : V) (i : Fin M) (j : Fin N) : ℝ :=
  if (tree.stage n).val = 0 then P.opCost (tree.stage n) i j
  else (1 - P.lam (tree.stage n)) * P.opCost (tree.stage n) i j

/-- Unfolding formula for `StochCapacityParams.tildeOp`. -/
lemma tildeOp_def (n : V) (i : Fin M) (j : Fin N) :
    P.tildeOp n i j =
      if (tree.stage n).val = 0 then P.opCost (tree.stage n) i j
      else (1 - P.lam (tree.stage n)) * P.opCost (tree.stage n) i j := rfl

/-- Node-modified VaR weight `λ̃_n`. -/
def tildeLam (n : V) : ℝ :=
  if h : (tree.stage n).val + 1 < T then P.lam ⟨(tree.stage n).val + 1, h⟩ else 0

/-- Unfolding formula for `StochCapacityParams.tildeLam`. -/
lemma tildeLam_def (n : V) :
    P.tildeLam n =
      if h : (tree.stage n).val + 1 < T then P.lam ⟨(tree.stage n).val + 1, h⟩ else 0 := rfl

/-- Node-modified excess-loss weight `α̃_n`. -/
noncomputable def tildeAlpha (n : V) : ℝ :=
  if (tree.stage n).val = 0 then 0
  else P.lam (tree.stage n) / (1 - P.alpha (tree.stage n))

/-- Unfolding formula for `StochCapacityParams.tildeAlpha`. -/
lemma tildeAlpha_def (n : V) :
    P.tildeAlpha n =
      if (tree.stage n).val = 0 then 0
      else P.lam (tree.stage n) / (1 - P.alpha (tree.stage n)) := rfl

@[simp] lemma tildeMaint_root (i : Fin M) :
    P.tildeMaint tree.root i = P.maintCost (tree.stage tree.root) i := by
  simp [tildeMaint, tree.stage_root]

lemma tildeMaint_of_ne_root {n : V} (hn : n ≠ tree.root) (i : Fin M) :
    P.tildeMaint n i = (1 - P.lam (tree.stage n)) * P.maintCost (tree.stage n) i := by
  unfold tildeMaint; split_ifs with h
  · exact absurd (tree.stage_val_eq_zero_iff.mp h) hn
  · rfl

@[simp] lemma tildeOp_root (i : Fin M) (j : Fin N) :
    P.tildeOp tree.root i j = P.opCost (tree.stage tree.root) i j := by
  simp [tildeOp, tree.stage_root]

lemma tildeOp_of_ne_root {n : V} (hn : n ≠ tree.root) (i : Fin M) (j : Fin N) :
    P.tildeOp n i j = (1 - P.lam (tree.stage n)) * P.opCost (tree.stage n) i j := by
  unfold tildeOp; split_ifs with h
  · exact absurd (tree.stage_val_eq_zero_iff.mp h) hn
  · rfl

lemma tildeLam_of_lt {n : V} (h : (tree.stage n).val + 1 < T) :
    P.tildeLam n = P.lam ⟨(tree.stage n).val + 1, h⟩ := by simp [tildeLam, h]

@[simp] lemma tildeLam_of_mem_leaves {n : V} (hn : n ∈ tree.leaves) : P.tildeLam n = 0 := by
  have hnot : ¬ (tree.stage n).val + 1 < T := by
    rw [← tree.notMem_leaves_iff]; exact not_not.mpr hn
  simp [tildeLam, hnot]

@[simp] lemma tildeAlpha_root : P.tildeAlpha tree.root = 0 := by
  simp [tildeAlpha, tree.stage_root]

lemma tildeAlpha_of_ne_root {n : V} (hn : n ≠ tree.root) :
    P.tildeAlpha n = P.lam (tree.stage n) / (1 - P.alpha (tree.stage n)) := by
  unfold tildeAlpha; split_ifs with h
  · exact absurd (tree.stage_val_eq_zero_iff.mp h) hn
  · rfl

lemma tildeMaint_nonneg (n : V) (i : Fin M) : 0 ≤ P.tildeMaint n i := by
  unfold tildeMaint; split_ifs
  · exact P.maintCost_nonneg _ i
  · exact mul_nonneg (P.one_sub_lam_nonneg _) (P.maintCost_nonneg _ i)

lemma tildeOp_nonneg (n : V) (i : Fin M) (j : Fin N) : 0 ≤ P.tildeOp n i j := by
  unfold tildeOp; split_ifs
  · exact P.opCost_nonneg _ i j
  · exact mul_nonneg (P.one_sub_lam_nonneg _) (P.opCost_nonneg _ i j)

lemma tildeLam_nonneg (n : V) : 0 ≤ P.tildeLam n := by
  unfold tildeLam; split_ifs
  · exact P.lam_nonneg _
  · exact le_rfl

lemma tildeAlpha_nonneg (n : V) : 0 ≤ P.tildeAlpha n := by
  unfold tildeAlpha; split_ifs
  · exact le_rfl
  · exact div_nonneg (P.lam_nonneg _) (P.one_sub_alpha_pos _).le

/-- Period-wise stage cost `g_n(x, y)` at node `n`. -/
noncomputable def nodeStageCost (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) : ℝ :=
  (∑ i : Fin M, P.maintCost (tree.stage n) i * ∑ m ∈ tree.ancestors n, x m i) +
    ∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * y n i j

/-- Unfolding formula for `StochCapacityParams.nodeStageCost`. -/
lemma nodeStageCost_def (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) :
    P.nodeStageCost x y n =
      (∑ i : Fin M, P.maintCost (tree.stage n) i * ∑ m ∈ tree.ancestors n, x m i) +
        ∑ i : Fin M, ∑ j : Fin N, P.opCost (tree.stage n) i j * y n i j := rfl

/-- Extensive-form objective value for capacity plans `x`, auxiliary VaR thresholds `eta`,
operational allocations `y`, and excess-cost variables `u`. -/
noncomputable def extensiveObj (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : ℝ :=
  ∑ n : V, tree.prob n *
    ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x m i) +
      (∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * y n i j) +
      P.tildeLam n * eta n + P.tildeAlpha n * u n)

/-- Unfolding formula for `StochCapacityParams.extensiveObj`. -/
lemma extensiveObj_def (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) :
    P.extensiveObj x eta y u =
      ∑ n : V, tree.prob n *
        ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x m i) +
          (∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * y n i j) +
          P.tildeLam n * eta n + P.tildeAlpha n * u n) := rfl

/-- Decomposition of `extensiveObj` into `(x, eta)` and `(y, u)` components. -/
lemma extensiveObj_eq_add (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) :
    P.extensiveObj x eta y u =
      (∑ n : V, tree.prob n *
        ((∑ i : Fin M, P.tildeMaint n i * ∑ m ∈ tree.ancestors n, x m i) +
          P.tildeLam n * eta n)) +
      ∑ n : V, tree.prob n *
        ((∑ i : Fin M, ∑ j : Fin N, P.tildeOp n i j * y n i j) +
          P.tildeAlpha n * u n) := by
  rw [extensiveObj, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Feasibility predicate for the LP relaxation of the risk-averse multistage model (`MSLP`). -/
def IsMSLPFeasible (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  (∀ n j, ∑ i : Fin M, y n i j = P.demand n j) ∧
    (∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, x m i) ∧
    (∀ n, n ≠ tree.root → P.nodeStageCost x y n ≤ u n + eta (tree.parent n)) ∧
    (∀ n i, 0 ≤ x n i) ∧
    (∀ n i j, 0 ≤ y n i j) ∧
    (∀ n, n ≠ tree.root → 0 ≤ u n)

/-- Feasibility predicate for the LP relaxation of the risk-averse two-stage model (`TSLP`). -/
def IsTSLPFeasible (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsMSLPFeasible x eta y u ∧
    ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t → x m = x n

/-- Feasibility predicate for the integer risk-averse multistage model (`MS`). -/
def IsMSFeasible (x : V → Fin M → ℤ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsMSLPFeasible (fun n i ↦ (x n i : ℝ)) eta y u

/-- Feasibility predicate for the integer risk-averse two-stage model (`TS`). -/
def IsTSFeasible (x : V → Fin M → ℤ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsTSLPFeasible (fun n i ↦ (x n i : ℝ)) eta y u

/-- Optimality predicate for the multistage LP relaxation (`MSLP`). -/
def IsMSLPOptimal (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsMSLPFeasible x eta y u ∧
    ∀ x' eta' y' u', P.IsMSLPFeasible x' eta' y' u' →
      P.extensiveObj x eta y u ≤ P.extensiveObj x' eta' y' u'

/-- Optimality predicate for the two-stage LP relaxation (`TSLP`). -/
def IsTSLPOptimal (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsTSLPFeasible x eta y u ∧
    ∀ x' eta' y' u', P.IsTSLPFeasible x' eta' y' u' →
      P.extensiveObj x eta y u ≤ P.extensiveObj x' eta' y' u'

/-- Optimality predicate for the integer risk-averse multistage model (`MS`). -/
def IsMSOptimal (x : V → Fin M → ℤ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsMSFeasible x eta y u ∧
    ∀ x' eta' y' u', P.IsMSFeasible x' eta' y' u' →
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤
        P.extensiveObj (fun n i ↦ (x' n i : ℝ)) eta' y' u'

/-- Optimality predicate for the integer risk-averse two-stage model (`TS`). -/
def IsTSOptimal (x : V → Fin M → ℤ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) : Prop :=
  P.IsTSFeasible x eta y u ∧
    ∀ x' eta' y' u', P.IsTSFeasible x' eta' y' u' →
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤
        P.extensiveObj (fun n i ↦ (x' n i : ℝ)) eta' y' u'

/-- Optimal objective value `z^{MSLP}` of the multistage LP relaxation. -/
noncomputable def zMSLP : ℝ :=
  sInf {v : ℝ | ∃ x eta y u, P.IsMSLPFeasible x eta y u ∧ P.extensiveObj x eta y u = v}

/-- Optimal objective value `z^{TSLP}` of the two-stage LP relaxation. -/
noncomputable def zTSLP : ℝ :=
  sInf {v : ℝ | ∃ x eta y u, P.IsTSLPFeasible x eta y u ∧ P.extensiveObj x eta y u = v}

/-- Optimal objective value `z^{MS}_R` of the risk-averse multistage model. -/
noncomputable def zMSR : ℝ :=
  sInf {v : ℝ | ∃ x eta y u, P.IsMSFeasible x eta y u ∧
    P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v}

/-- Unfolding formula for `StochCapacityParams.zMSR`. -/
lemma zMSR_def :
    P.zMSR = sInf {v : ℝ | ∃ x eta y u, P.IsMSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} := rfl

/-- Optimal objective value `z^{TS}_R` of the risk-averse two-stage model. -/
noncomputable def zTSR : ℝ :=
  sInf {v : ℝ | ∃ x eta y u, P.IsTSFeasible x eta y u ∧
    P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v}

/-- Unfolding formula for `StochCapacityParams.zTSR`. -/
lemma zTSR_def :
    P.zTSR = sInf {v : ℝ | ∃ x eta y u, P.IsTSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} := rfl

/-- Value of risk-averse multistage stochastic programming `VMS_R = z^{TS}_R - z^{MS}_R`. -/
noncomputable def vmsR : ℝ := P.zTSR - P.zMSR

/-- Unfolding formula for `StochCapacityParams.vmsR`. -/
lemma vmsR_def : P.vmsR = P.zTSR - P.zMSR := rfl

/-! ### Equivalence between extensive form and nested tree ECRM -/

/-- Conditional one-step mean-CVaR risk of child stage costs at node `n` (`0` on leaves). -/
noncomputable def nodeCondRisk (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then
    have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hn).coe_sort
    let t' : Fin T := ⟨(tree.stage n).val + 1, hn⟩
    (1 - P.lam t') * (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val) +
      P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
        (fun m : tree.children n ↦ P.nodeStageCost x y m.val)
  else 0

/-- Evaluation of `StochCapacityParams.nodeCondRisk` at any non-leaf node. -/
lemma nodeCondRisk_of_lt (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) {n : V}
    (hlt : (tree.stage n).val + 1 < T) :
    P.nodeCondRisk x y n =
      let _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
      let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
      (1 - P.lam t') * (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val) +
        P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
          (fun m : tree.children n ↦ P.nodeStageCost x y m.val) := by
  dsimp only; rw [nodeCondRisk, dite_eq_left hlt]

/-- Scenario-tree expected conditional risk measure (ECRM) objective value of `(x, y)`. -/
noncomputable def treeECRMObj (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) : ℝ :=
  P.nodeStageCost x y tree.root + ∑ n ∈ tree.nonLeaves, tree.prob n * P.nodeCondRisk x y n

/-- Unfolding formula for `StochCapacityParams.treeECRMObj`. -/
lemma treeECRMObj_def (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) :
    P.treeECRMObj x y =
      P.nodeStageCost x y tree.root + ∑ n ∈ tree.nonLeaves, tree.prob n * P.nodeCondRisk x y n :=
  rfl

/-- Nested recursive subtree conditional risk from node `n` onward. -/
noncomputable def nestedSubtreeRisk (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) : ℝ :=
  if _hn : (tree.stage n).val + 1 < T then
    P.nodeCondRisk x y n +
      ∑ m ∈ (tree.children n).attach,
        (tree.prob m.val / tree.prob n) * nestedSubtreeRisk x y m.val
  else 0
termination_by T - (tree.stage n).val
decreasing_by
  have hm_stage := tree.stage_of_mem_children m.prop
  omega

/-- Scenario-tree tower identity: the nested recursive ECRM from `tree.root` equals
`treeECRMObj`. -/
theorem root_add_nestedSubtreeRisk_eq_treeECRMObj (x : V → Fin M → ℝ)
    (y : V → Fin M → Fin N → ℝ) :
    P.nodeStageCost x y tree.root + P.nestedSubtreeRisk x y tree.root = P.treeECRMObj x y := by
  classical
  have _ : NeZero T := ⟨Nat.ne_of_gt tree.hT⟩
  suffices ∀ d : ℕ, ∀ t : Fin T, T - 1 - t.val = d →
      ∑ n ∈ tree.stageNodes t, tree.prob n * P.nestedSubtreeRisk x y n =
        ∑ l ∈ tree.nonLeaves.filter (fun l ↦ t ≤ tree.stage l),
          tree.prob l * P.nodeCondRisk x y l by
    have h0 := this (T - 1) ⟨0, tree.hT⟩ (by simp)
    rw [tree.stageNodes_zero, Finset.sum_singleton, tree.prob_root, one_mul] at h0
    have hfilt : tree.nonLeaves.filter (fun l ↦ (⟨0, tree.hT⟩ : Fin T) ≤ tree.stage l) =
        tree.nonLeaves := Finset.filter_eq_self.mpr fun _ _ ↦ Fin.zero_le _
    rw [treeECRMObj, h0, hfilt]
  intro d
  induction d with
  | zero =>
    intro t hd
    have ht_lt := t.isLt
    have hlhs : ∑ n ∈ tree.stageNodes t, tree.prob n * P.nestedSubtreeRisk x y n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hst := tree.mem_stageNodes_iff.mp hn
        have hnot : ¬ (tree.stage n).val + 1 < T := by rw [hst]; omega
        have hnst : P.nestedSubtreeRisk x y n = 0 := by
          rw [nestedSubtreeRisk, dite_eq_right hnot]
        rw [hnst, mul_zero]
    have hrhs : ∑ l ∈ tree.nonLeaves.filter (fun l ↦ t ≤ tree.stage l),
        tree.prob l * P.nodeCondRisk x y l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rcases Finset.mem_filter.mp hl with ⟨hnl, hle⟩
        have hlt := tree.mem_nonLeaves_iff.mp hnl
        have hle' := Fin.le_iff_val_le_val.mp hle
        omega
    rw [hlhs, hrhs]
  | succ d ih =>
    intro t hd
    have ht_lt : t.val + 1 < T := by have := t.isLt; omega
    let t' : Fin T := ⟨t.val + 1, ht_lt⟩
    have hexp : ∀ n ∈ tree.stageNodes t,
        tree.prob n * P.nestedSubtreeRisk x y n =
          tree.prob n * P.nodeCondRisk x y n +
            ∑ m ∈ tree.children n, tree.prob m * P.nestedSubtreeRisk x y m := fun n hn ↦ by
      have hst : (tree.stage n).val + 1 < T := by rw [tree.mem_stageNodes_iff.mp hn]; exact ht_lt
      have hnst : P.nestedSubtreeRisk x y n = P.nodeCondRisk x y n +
          ∑ m ∈ tree.children n, (tree.prob m / tree.prob n) * P.nestedSubtreeRisk x y m := by
        rw [nestedSubtreeRisk, dite_eq_left hst]
        congr 1
        exact Finset.sum_attach (tree.children n)
          (fun m ↦ (tree.prob m / tree.prob n) * P.nestedSubtreeRisk x y m)
      rw [hnst, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (tree.prob_pos n).ne']
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
      ← Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ tree.disjoint_children hne,
      ← tree.stageNodes_succ_eq_biUnion t ht_lt, ih t' (by dsimp [t']; omega)]
    have hsplit : tree.nonLeaves.filter (fun l ↦ t ≤ tree.stage l) =
        tree.stageNodes t ∪ tree.nonLeaves.filter (fun l ↦ t' ≤ tree.stage l) := by
      ext l
      simp only [Finset.mem_filter, ScenarioTree.mem_nonLeaves_iff, Finset.mem_union,
        ScenarioTree.mem_stageNodes_iff, Fin.le_iff_val_le_val, Fin.ext_iff, t']
      omega
    have hdisj : Disjoint (tree.stageNodes t)
        (tree.nonLeaves.filter (fun l ↦ t' ≤ tree.stage l)) :=
      Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦ by
        have h₁ := tree.mem_stageNodes_iff.mp hl₁
        have h₂ := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hl₂).2
        rw [h₁] at h₂; dsimp [t'] at h₂; omega
    rw [hsplit, Finset.sum_union hdisj]

/-- Optimal conditional Value-at-Risk threshold `η*_n` at node `n` for fixed `(x, y)`. -/
noncomputable def optEta (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) : ℝ :=
  if hn : (tree.stage n).val + 1 < T then
    ProbabilityTheory.finVaR (tree.condProb n) (P.alpha ⟨(tree.stage n).val + 1, hn⟩)
      (fun m : tree.children n ↦ P.nodeStageCost x y m.val)
  else 0

/-- Optimal excess-cost variable `u*_n = max(g_n(x, y) - η*_{a(n)}, 0)` at node `n`. -/
noncomputable def optU (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) (n : V) : ℝ :=
  if (tree.stage n).val = 0 then 0
  else max (P.nodeStageCost x y n - P.optEta x y (tree.parent n)) 0

lemma optU_nonneg (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) {n : V}
    (_hn : n ≠ tree.root) : 0 ≤ P.optU x y n := by
  unfold optU; split_ifs
  · exact le_rfl
  · exact le_max_right _ _

lemma nodeStageCost_le_optU_add_optEta (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ)
    {n : V} (hn : n ≠ tree.root) :
    P.nodeStageCost x y n ≤ P.optU x y n + P.optEta x y (tree.parent n) := by
  unfold optU; split_ifs with h
  · exact absurd (tree.stage_val_eq_zero_iff.mp h) hn
  · linarith [le_max_left (P.nodeStageCost x y n - P.optEta x y (tree.parent n)) 0]

private lemma extensiveObj_eq_root_add_nonLeaves_sum (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ) :
    P.extensiveObj x eta y u =
      P.nodeStageCost x y tree.root +
        ∑ n ∈ tree.nonLeaves.attach,
          let t' : Fin T := ⟨(tree.stage n.val).val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩
          tree.prob n.val *
            ((1 - P.lam t') *
              (∑ m ∈ tree.children n.val,
                (tree.prob m / tree.prob n.val) * P.nodeStageCost x y m) +
            P.lam t' *
              (eta n.val + (1 - P.alpha t')⁻¹ *
                ∑ m ∈ tree.children n.val, (tree.prob m / tree.prob n.val) * u m)) := by
  have split_eta : ∑ n : V, tree.prob n * (P.tildeLam n * eta n) =
      ∑ n ∈ tree.nonLeaves, tree.prob n * (P.tildeLam n * eta n) := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n ↦ n ∈ tree.nonLeaves)]
    have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ n ∉ tree.nonLeaves),
        tree.prob n * (P.tildeLam n * eta n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hnot : ¬ (tree.stage n).val + 1 < T :=
          mt tree.mem_nonLeaves_iff.mpr (Finset.mem_filter.mp hn).2
        simp [tildeLam, hnot]
    have hsub : Finset.univ.filter (fun n ↦ n ∈ tree.nonLeaves) = tree.nonLeaves := by
      ext n; simp
    rw [hzero, add_zero, hsub]
  have hmain : P.extensiveObj x eta y u =
      (∑ m : V, tree.prob m *
        ((∑ i : Fin M, P.tildeMaint m i * ∑ l ∈ tree.ancestors m, x l i) +
          (∑ i : Fin M, ∑ j : Fin N, P.tildeOp m i j * y m i j) + P.tildeAlpha m * u m)) +
      ∑ n : V, tree.prob n * (P.tildeLam n * eta n) := by
    rw [extensiveObj, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hmain, tree.sum_univ_eq_root_add_sum_nonLeaves_children, split_eta, add_assoc]
  congr 1
  · simp [tree.prob_root, nodeStageCost]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_attach tree.nonLeaves]
    refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
    have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
    let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
    rw [P.tildeLam_of_lt hlt]
    have hchild : ∀ m ∈ tree.children n,
        tree.prob m *
          ((∑ i : Fin M, P.tildeMaint m i * ∑ l ∈ tree.ancestors m, x l i) +
            (∑ i : Fin M, ∑ j : Fin N, P.tildeOp m i j * y m i j) + P.tildeAlpha m * u m) =
        tree.prob n *
          ((1 - P.lam t') * ((tree.prob m / tree.prob n) * P.nodeStageCost x y m) +
            P.lam t' * ((1 - P.alpha t')⁻¹ * ((tree.prob m / tree.prob n) * u m))) :=
      fun m hm ↦ by
        have hne : m ≠ tree.root := tree.ne_root_of_mem_children hm
        have hst : tree.stage m = t' := Fin.ext (tree.stage_of_mem_children hm)
        simp_rw [P.tildeMaint_of_ne_root hne, P.tildeOp_of_ne_root hne, P.tildeAlpha_of_ne_root hne,
          hst, mul_assoc, ← Finset.mul_sum]
        have hp_ne : tree.prob n ≠ 0 := (tree.prob_pos n).ne'
        have hsc : P.nodeStageCost x y m =
            (∑ i : Fin M, P.maintCost t' i * ∑ l ∈ tree.ancestors m, x l i) +
              ∑ i : Fin M, ∑ j : Fin N, P.opCost t' i j * y m i j := by
          simp [nodeStageCost, hst]
        rw [hsc, div_eq_mul_inv (P.lam t')]
        field_simp [hp_ne]
    rw [Finset.sum_congr rfl hchild, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- Evaluating `extensiveObj` at `(P.optEta x y, P.optU x y)` yields `P.treeECRMObj x y`. -/
theorem extensiveObj_optEta_optU (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) :
    P.extensiveObj x (P.optEta x y) y (P.optU x y) = P.treeECRMObj x y := by
  rw [P.extensiveObj_eq_root_add_nonLeaves_sum, treeECRMObj,
    ← Finset.sum_attach tree.nonLeaves (fun n ↦ tree.prob n * P.nodeCondRisk x y n)]
  congr 1
  refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  have hsum_exp : ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val =
      ∑ m ∈ tree.children n, (tree.prob m / tree.prob n) * P.nodeStageCost x y m := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (tree.children n)
      (fun m : V ↦ (tree.prob m / tree.prob n) * P.nodeStageCost x y m)
  have hsum_u : ∑ m ∈ tree.children n, (tree.prob m / tree.prob n) * P.optU x y m =
      ∑ m : tree.children n, tree.condProb n m *
        max (P.nodeStageCost x y m.val -
          ProbabilityTheory.finVaR (tree.condProb n) (P.alpha t')
            (fun l : tree.children n ↦ P.nodeStageCost x y l.val)) 0 := by
    rw [Finset.univ_eq_attach]; symm
    refine (Finset.sum_congr rfl fun m (_ : m ∈ (tree.children n).attach) ↦ ?_).trans
      (Finset.sum_attach (tree.children n) (fun m : V ↦ (tree.prob m / tree.prob n) * P.optU x y m))
    have hne : m.val ≠ tree.root := tree.ne_root_of_mem_children m.prop
    have hpar : tree.parent m.val = n := tree.parent_eq_of_mem_children m.prop
    have h0 : (tree.stage m.val).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hne
    have hoptu : P.optU x y m.val = max (P.nodeStageCost x y m.val -
        ProbabilityTheory.finVaR (tree.condProb n) (P.alpha t')
          (fun l : tree.children n ↦ P.nodeStageCost x y l.val)) 0 := by
      rw [optU, ite_eq_right h0, hpar, optEta, dite_eq_left hlt]
    rw [hoptu]; rfl
  have hcvar_eq := ProbabilityTheory.finCVaR_of_mem_Ioo (tree.condProb n) (P.alpha_mem t')
    (fun m : tree.children n ↦ P.nodeStageCost x y m.val)
  change tree.prob n * ((1 - P.lam t') * _ + P.lam t' * (P.optEta x y n + (1 - P.alpha t')⁻¹ * _)) =
    tree.prob n * P.nodeCondRisk x y n
  have heta : P.optEta x y n = ProbabilityTheory.finVaR (tree.condProb n) (P.alpha t')
      (fun m : tree.children n ↦ P.nodeStageCost x y m.val) := by simp [optEta, hlt, t']
  have hcond : P.nodeCondRisk x y n =
      (1 - P.lam t') * (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val) +
        P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
          (fun m : tree.children n ↦ P.nodeStageCost x y m.val) := by
    simp [nodeCondRisk, hlt, t']
  rw [heta, hsum_u, ← hsum_exp, ← hcvar_eq, hcond]

/-- Lower bound: for any `(eta, u)` satisfying the excess-cost constraints, `P.treeECRMObj x y` is
at most `P.extensiveObj x eta y u`. -/
theorem treeECRMObj_le_extensiveObj (x : V → Fin M → ℝ) (eta : V → ℝ)
    (y : V → Fin M → Fin N → ℝ) (u : V → ℝ)
    (hcost : ∀ n, n ≠ tree.root → P.nodeStageCost x y n ≤ u n + eta (tree.parent n))
    (hu : ∀ n, n ≠ tree.root → 0 ≤ u n) :
    P.treeECRMObj x y ≤ P.extensiveObj x eta y u := by
  rw [P.extensiveObj_eq_root_add_nonLeaves_sum, treeECRMObj,
    ← Finset.sum_attach tree.nonLeaves (fun n ↦ tree.prob n * P.nodeCondRisk x y n)]
  refine add_le_add_right (Finset.sum_le_sum fun ⟨n, hn⟩ _ ↦ ?_) _
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ (tree.prob_nonneg n)
  have hsum_exp : ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val =
      ∑ m ∈ tree.children n, (tree.prob m / tree.prob n) * P.nodeStageCost x y m := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (tree.children n)
      (fun m : V ↦ (tree.prob m / tree.prob n) * P.nodeStageCost x y m)
  have hcond : P.nodeCondRisk x y n =
      (1 - P.lam t') * (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val) +
        P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
          (fun m : tree.children n ↦ P.nodeStageCost x y m.val) := by
    simp [nodeCondRisk, hlt, t']
  rw [hcond, hsum_exp]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (P.lam_nonneg t')) _
  have hcvar := finCVaR_le_rockafellarUryasev (tree.isProbDist_condProb hlt) (P.alpha_mem t')
    (fun m : tree.children n ↦ P.nodeStageCost x y m.val) (eta n)
  refine hcvar.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (P.one_sub_alpha_pos t').le)) _)
  rw [Finset.univ_eq_attach]
  refine (Finset.sum_attach (tree.children n)
    (fun m : V ↦ (tree.prob m / tree.prob n) * max (P.nodeStageCost x y m - eta n) 0)).le.trans
    (Finset.sum_le_sum fun m hm ↦ ?_)
  have hne : m ≠ tree.root := tree.ne_root_of_mem_children hm
  have hpar : tree.parent m = n := tree.parent_eq_of_mem_children hm
  refine mul_le_mul_of_nonneg_left (max_le ?_ (hu m hne))
    (div_nonneg (tree.prob_nonneg m) (tree.prob_nonneg n))
  have hc := hcost m hne; rw [hpar] at hc; linarith

/-- Equivalence of the extensive form and tree ECRM: for fixed `(x, y)`, `P.treeECRMObj x y` is the
least value of `P.extensiveObj x eta y u` over all feasible auxiliary pairs `(eta, u)`. -/
theorem isLeast_extensiveObj_eta_u (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) :
    IsLeast {v : ℝ | ∃ eta u,
      (∀ n, n ≠ tree.root → P.nodeStageCost x y n ≤ u n + eta (tree.parent n)) ∧
      (∀ n, n ≠ tree.root → 0 ≤ u n) ∧ P.extensiveObj x eta y u = v}
      (P.treeECRMObj x y) :=
  ⟨⟨P.optEta x y, P.optU x y, fun _ hn ↦ P.nodeStageCost_le_optU_add_optEta x y hn,
      fun _ hn ↦ P.optU_nonneg x y hn, P.extensiveObj_optEta_optU x y⟩,
    by rintro _ ⟨eta, u, hc, hu, rfl⟩; exact P.treeECRMObj_le_extensiveObj x eta y u hc hu⟩

/-! ### Continuity, monotonicity, and existence of optimal solutions -/

private lemma treeECRMObj_mono_cumCap {x₁ x₂ : V → Fin M → ℝ} (y : V → Fin M → Fin N → ℝ)
    (hle : ∀ n i, ∑ m ∈ tree.ancestors n, x₁ m i ≤ ∑ m ∈ tree.ancestors n, x₂ m i) :
    P.treeECRMObj x₁ y ≤ P.treeECRMObj x₂ y := by
  have hg : ∀ n : V, P.nodeStageCost x₁ y n ≤ P.nodeStageCost x₂ y n := fun n ↦
    add_le_add_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hle n i) (P.maintCost_nonneg (tree.stage n) i)) _
  rw [treeECRMObj, treeECRMObj]
  refine add_le_add (hg tree.root) (Finset.sum_le_sum fun n hn ↦ ?_)
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ (tree.prob_nonneg n)
  have hcond : ∀ x', P.nodeCondRisk x' y n =
      (1 - P.lam t') * (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x' y m.val) +
        P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
          (fun m : tree.children n ↦ P.nodeStageCost x' y m.val) := fun x' ↦ by
    simp [nodeCondRisk, hlt, t']
  rw [hcond x₁, hcond x₂]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hg m.val) (tree.condProb_pos n m).le)
      (P.one_sub_lam_nonneg t'))
    (mul_le_mul_of_nonneg_left
      (finCVaR_mono (tree.isProbDist_condProb hlt) (P.alpha_mem t') fun m ↦ hg m.val)
      (P.lam_nonneg t'))

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t hat ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma continuous_nodeStageCost (n : V) :
    Continuous (fun p : (V → Fin M → ℝ) × (V → Fin M → Fin N → ℝ) ↦
      P.nodeStageCost p.1 p.2 n) := by
  unfold nodeStageCost
  exact (continuous_sum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_sum (tree.ancestors n) fun m _ ↦ (continuous_apply i).comp
        ((continuous_apply m).comp continuous_fst))).add
    (continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp
        ((continuous_apply i).comp ((continuous_apply n).comp continuous_snd))))

private lemma continuous_treeECRMObj :
    Continuous (fun p : (V → Fin M → ℝ) × (V → Fin M → Fin N → ℝ) ↦ P.treeECRMObj p.1 p.2) := by
  unfold treeECRMObj
  refine (P.continuous_nodeStageCost tree.root).add
    (continuous_sum tree.nonLeaves fun n hn ↦ continuous_const.mul ?_)
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  have hcond : (fun p : (V → Fin M → ℝ) × (V → Fin M → Fin N → ℝ) ↦ P.nodeCondRisk p.1 p.2 n) =
      fun p ↦ (1 - P.lam t') *
        (∑ m : tree.children n, tree.condProb n m * P.nodeStageCost p.1 p.2 m.val) +
        P.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P.alpha t')
          (fun m : tree.children n ↦ P.nodeStageCost p.1 p.2 m.val) := by
    ext p; simp [nodeCondRisk, hlt, t']
  rw [hcond]
  exact (continuous_const.mul (continuous_sum Finset.univ fun m _ ↦
      continuous_const.mul (P.continuous_nodeStageCost m.val))).add
    (continuous_const.mul ((continuous_finCVaR (tree.isProbDist_condProb hlt)
      (P.alpha_mem t')).comp (continuous_pi fun m ↦ P.continuous_nodeStageCost m.val)))

private def allocSet : Set (V → Fin M → Fin N → ℝ) :=
  {y | (∀ n i j, 0 ≤ y n i j) ∧ ∀ n j, ∑ i : Fin M, y n i j = P.demand n j}

private lemma allocSet_nonempty : P.allocSet.Nonempty := by
  let i₀ : Fin M := ⟨0, P.hM⟩
  refine ⟨fun n i j ↦ if i = i₀ then P.demand n j else 0, fun n i j ↦ ?_, fun n j ↦ by simp⟩
  dsimp only; split_ifs
  · exact P.demand_nonneg n j
  · exact le_rfl

private lemma isClosed_allocSet : IsClosed P.allocSet := by
  have heq : P.allocSet =
      (⋂ n : V, ⋂ i : Fin M, ⋂ j : Fin N, {y : V → Fin M → Fin N → ℝ | 0 ≤ y n i j}) ∩
        (⋂ n : V, ⋂ j : Fin N, {y : V → Fin M → Fin N → ℝ |
          ∑ i : Fin M, y n i j = P.demand n j}) := by ext y; simp [allocSet]
  rw [heq]
  exact (isClosed_iInter fun n ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const)

private lemma isCompact_allocSet : IsCompact P.allocSet := by
  have hbox : IsCompact (Set.pi Set.univ fun n : V ↦ Set.pi Set.univ fun _ : Fin M ↦
      Set.pi Set.univ fun j : Fin N ↦ Set.Icc (0 : ℝ) (P.demand n j)) :=
    isCompact_univ_pi fun n ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun j ↦ isCompact_Icc
  refine hbox.of_isClosed_subset P.isClosed_allocSet fun y hy n _ i _ j _ ↦ ⟨hy.1 n i j, ?_⟩
  rw [← hy.2 n j]
  exact Finset.single_le_sum (fun i' _ ↦ hy.1 n i' j) (Finset.mem_univ i)

private lemma exists_optimal_lp_of_op (C : (V → Fin M → ℝ) → Prop)
    (xOp : (V → Fin M → Fin N → ℝ) → V → Fin M → ℝ) (hcont : Continuous xOp)
    (hC : ∀ y, C (xOp y)) (hnn : ∀ y ∈ P.allocSet, ∀ n i, 0 ≤ xOp y n i)
    (hcap : ∀ y ∈ P.allocSet, ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, xOp y m i)
    (hle : ∀ x y, C x → (∀ n i, 0 ≤ x n i) →
      (∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, x m i) →
      ∀ n i, ∑ m ∈ tree.ancestors n, xOp y m i ≤ ∑ m ∈ tree.ancestors n, x m i) :
    ∃ x eta y u, (P.IsMSLPFeasible x eta y u ∧ C x) ∧
      ∀ x' eta' y' u', P.IsMSLPFeasible x' eta' y' u' → C x' →
        P.extensiveObj x eta y u ≤ P.extensiveObj x' eta' y' u' := by
  have hcont_obj : Continuous (fun y : V → Fin M → Fin N → ℝ ↦ P.treeECRMObj (xOp y) y) :=
    Continuous.comp (f := fun y ↦ (xOp y, y)) (g := fun p ↦ P.treeECRMObj p.1 p.2)
      P.continuous_treeECRMObj (hcont.prodMk continuous_id)
  obtain ⟨yStar, hyStar, hmin⟩ :=
    P.isCompact_allocSet.exists_isMinOn P.allocSet_nonempty hcont_obj.continuousOn
  refine ⟨xOp yStar, P.optEta (xOp yStar) yStar, yStar, P.optU (xOp yStar) yStar,
    ⟨⟨hyStar.2, hcap yStar hyStar, fun _ hn ↦ P.nodeStageCost_le_optU_add_optEta _ _ hn,
      hnn yStar hyStar, hyStar.1, fun _ hn ↦ P.optU_nonneg _ _ hn⟩, hC yStar⟩, ?_⟩
  intro x' eta' y' u' hfeas hCx'
  calc P.extensiveObj (xOp yStar) (P.optEta (xOp yStar) yStar) yStar (P.optU (xOp yStar) yStar)
      = P.treeECRMObj (xOp yStar) yStar := P.extensiveObj_optEta_optU _ _
    _ ≤ P.treeECRMObj (xOp y') y' := hmin ⟨hfeas.2.2.2.2.1, hfeas.1⟩
    _ ≤ P.treeECRMObj x' y' :=
        P.treeECRMObj_mono_cumCap y' (hle x' y' hCx' hfeas.2.2.2.1 hfeas.2.1)
    _ ≤ P.extensiveObj x' eta' y' u' :=
        P.treeECRMObj_le_extensiveObj x' eta' y' u' hfeas.2.2.1 hfeas.2.2.2.2.2

private lemma continuous_reqCap (m : V) (i : Fin M) :
    Continuous (fun y : V → Fin M → Fin N → ℝ ↦ P.reqCap m y i) := by
  unfold reqCap
  exact (continuous_sum Finset.univ fun j _ ↦
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply m))).div_const _

/-- Existence of an optimal solution to the multistage LP relaxation (`MSLP`). -/
theorem exists_isMSLPOptimal : ∃ x eta y u, P.IsMSLPOptimal x eta y u := by
  let X_lp : (V → Fin M → Fin N → ℝ) → V → Fin M → ℝ := fun y n i ↦
    (tree.ancestors n).sup' (tree.ancestors_nonempty n) (fun m ↦ P.reqCap m y i)
  let x_lp : (V → Fin M → Fin N → ℝ) → V → Fin M → ℝ := fun y n i ↦
    if (tree.stage n).val = 0 then X_lp y tree.root i else X_lp y n i - X_lp y (tree.parent n) i
  have hx_sum : ∀ y n i, ∑ m ∈ tree.ancestors n, x_lp y m i = X_lp y n i := fun y n i ↦
    tree.sum_ancestors_telescope (fun m ↦ x_lp y m i) (fun m ↦ X_lp y m i)
      (by simp [x_lp, tree.stage_root])
      (fun m hm ↦ by simp [x_lp, mt tree.stage_val_eq_zero_iff.mp hm]) n
  have hcont_X : ∀ n i, Continuous (fun y ↦ X_lp y n i) := fun n i ↦
    continuous_finset_sup' (tree.ancestors_nonempty n) fun m _ ↦ P.continuous_reqCap m i
  have hcont_x : Continuous x_lp := continuous_pi fun n ↦ continuous_pi fun i ↦ by
    dsimp only [x_lp]; split_ifs
    · exact hcont_X tree.root i
    · exact (hcont_X n i).sub (hcont_X (tree.parent n) i)
  obtain ⟨x, eta, y, u, ⟨hf, _⟩, hopt⟩ := P.exists_optimal_lp_of_op (fun _ ↦ True) x_lp hcont_x
    (fun _ ↦ trivial)
    (fun y hy n i ↦ by
      dsimp only [x_lp]; split_ifs with h0
      · simp only [X_lp, tree.ancestors_root, Finset.sup'_singleton]
        exact P.reqCap_nonneg (fun j ↦ hy.1 _ i j)
      · exact sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup'
          (fun l ↦ P.reqCap l y i)
          (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm)))
    (fun y _ n i ↦ by
      rw [hx_sum]; exact Finset.le_sup' (fun m ↦ P.reqCap m y i) (tree.mem_ancestors_self n))
    (fun x y _ hx_nn hcap n i ↦ by
      rw [hx_sum]
      exact Finset.sup'_le _ _ fun m hm ↦ (hcap m i).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
          fun l _ _ ↦ hx_nn l i))
  exact ⟨x, eta, y, u, hf, fun x' eta' y' u' h ↦ hopt x' eta' y' u' h trivial⟩

/-- Existence of an optimal solution to the two-stage LP relaxation (`TSLP`). -/
theorem exists_isTSLPOptimal : ∃ x eta y u, P.IsTSLPOptimal x eta y u := by
  let stageMax : (V → Fin M → Fin N → ℝ) → Fin T → Fin M → ℝ := fun y s i ↦
    (tree.stageNodes s).sup' (tree.stageNodes_nonempty s) (fun l ↦ P.reqCap l y i)
  let X_tslp : (V → Fin M → Fin N → ℝ) → Fin T → Fin M → ℝ := fun y t i ↦
    (Finset.univ.filter (· ≤ t)).sup' ⟨t, by simp⟩ (fun s ↦ stageMax y s i)
  let x_tslp : (V → Fin M → Fin N → ℝ) → V → Fin M → ℝ := fun y n i ↦
    if h : (tree.stage n).val = 0 then X_tslp y ⟨0, tree.hT⟩ i
    else X_tslp y (tree.stage n) i - X_tslp y ⟨(tree.stage n).val - 1, by omega⟩ i
  have hx_sum : ∀ y n i, ∑ m ∈ tree.ancestors n, x_tslp y m i = X_tslp y (tree.stage n) i :=
    fun y n i ↦ tree.sum_ancestors_telescope (fun m ↦ x_tslp y m i)
      (fun m ↦ X_tslp y (tree.stage m) i) (by simp [x_tslp, tree.stage_root])
      (fun m hm ↦ by
        have h0 : (tree.stage m).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hm
        have hpar := tree.stage_parent m hm
        have hst : (⟨(tree.stage m).val - 1, by omega⟩ : Fin T) = tree.stage (tree.parent m) :=
          Fin.ext (by dsimp; omega)
        simp [x_tslp, h0, hst]) n
  have hcont_sm : ∀ s i, Continuous (fun y ↦ stageMax y s i) := fun s i ↦
    continuous_finset_sup' (tree.stageNodes_nonempty s) fun l _ ↦ P.continuous_reqCap l i
  have hcont_X : ∀ t i, Continuous (fun y ↦ X_tslp y t i) := fun t i ↦
    continuous_finset_sup' ⟨t, by simp⟩ fun s _ ↦ hcont_sm s i
  have hcont_x : Continuous x_tslp := continuous_pi fun n ↦ continuous_pi fun i ↦ by
    dsimp only [x_tslp]; split_ifs
    · exact hcont_X ⟨0, tree.hT⟩ i
    · exact (hcont_X (tree.stage n) i).sub (hcont_X _ i)
  obtain ⟨x, eta, y, u, hf, hopt⟩ := P.exists_optimal_lp_of_op
    (fun x ↦ ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t → x m = x n)
    x_tslp hcont_x
    (fun y t m n hm hn ↦ by
      ext i; simp only [x_tslp, tree.mem_stageNodes_iff.mp hm, tree.mem_stageNodes_iff.mp hn])
    (fun y hy n i ↦ by
      dsimp only [x_tslp]; split_ifs with h0
      · have hfilt : Finset.univ.filter (· ≤ (⟨0, tree.hT⟩ : Fin T)) = {⟨0, tree.hT⟩} := by
          ext s; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
        simp only [X_tslp, hfilt, Finset.sup'_singleton, stageMax, tree.stageNodes_zero]
        exact P.reqCap_nonneg (fun j ↦ hy.1 _ i j)
      · refine sub_nonneg.mpr (Finset.sup'_le _ _ fun s hs ↦
          Finset.le_sup' (fun s' ↦ stageMax y s' i) ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hs ⊢
        omega)
    (fun y _ n i ↦ by
      rw [hx_sum]
      exact (Finset.le_sup' (fun l ↦ P.reqCap l y i) (tree.mem_stageNodes_iff.mpr rfl)).trans
        (Finset.le_sup' (fun s ↦ stageMax y s i) (by simp)))
    (fun x y hconst hx_nn hcap n i ↦ by
      rw [hx_sum]
      refine Finset.sup'_le _ _ fun s hs ↦ Finset.sup'_le _ _ fun l hl ↦ ?_
      have hs_le : s ≤ tree.stage n := (Finset.mem_filter.mp hs).2
      let m := tree.ancestorAtStage n s hs_le
      have hsum_eq : ∑ k ∈ tree.ancestors l, x k i = ∑ k ∈ tree.ancestors m, x k i :=
        tree.sum_ancestors_eq_of_stage_const
          (fun s' a b ha hb ↦ congr_fun (hconst s' a b ha hb) i) hl
          (tree.ancestorAtStage_mem_stageNodes n s hs_le)
      exact (hcap l i).trans (hsum_eq.le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (tree.ancestors_subset_of_mem_ancestors (tree.ancestorAtStage_mem_ancestors n s hs_le))
          fun k _ _ ↦ hx_nn k i)))
  exact ⟨x, eta, y, u, hf, fun x' eta' y' u' ⟨h₁, h₂⟩ ↦ hopt x' eta' y' u' h₁ h₂⟩

private noncomputable def demandCapBound : ℤ :=
  ((Finset.univ : Finset V).sup fun m ↦
    (Finset.univ : Finset (Fin M)).sup fun i ↦
      ⌈(∑ j : Fin N, P.demand m j) / P.unitCap (tree.stage m) i⌉₊ : ℕ)

private lemma ceil_reqCap_le_demandCapBound {y : V → Fin M → Fin N → ℝ} (hy : y ∈ P.allocSet)
    (m : V) (i : Fin M) : ⌈P.reqCap m y i⌉ ≤ P.demandCapBound := by
  have hreq_le : P.reqCap m y i ≤ (∑ j : Fin N, P.demand m j) / P.unitCap (tree.stage m) i :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ by
      rw [← hy.2 m j]; exact Finset.single_le_sum (fun i' _ ↦ hy.1 m i' j) (Finset.mem_univ i))
      (P.unitCap_pos (tree.stage m) i).le
  have hnat_le : ⌈(∑ j : Fin N, P.demand m j) / P.unitCap (tree.stage m) i⌉₊ ≤
      ((Finset.univ : Finset V).sup fun m' ↦
        (Finset.univ : Finset (Fin M)).sup fun i' ↦
          ⌈(∑ j : Fin N, P.demand m' j) / P.unitCap (tree.stage m') i'⌉₊) :=
    (Finset.le_sup (f := fun i' : Fin M ↦
      ⌈(∑ j : Fin N, P.demand m j) / P.unitCap (tree.stage m) i'⌉₊) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun m' : V ↦ (Finset.univ : Finset (Fin M)).sup fun i' ↦
        ⌈(∑ j : Fin N, P.demand m' j) / P.unitCap (tree.stage m') i'⌉₊) (Finset.mem_univ m))
  unfold demandCapBound
  exact Int.ceil_le.mpr (hreq_le.trans ((Nat.le_ceil _).trans (by exact_mod_cast hnat_le)))

private lemma exists_optimal_int_of_truncation (C : (V → Fin M → ℤ) → Prop)
    (hCB : C (fun _ _ ↦ P.demandCapBound))
    (htrunc : ∀ (x : V → Fin M → ℤ) (y : V → Fin M → Fin N → ℝ),
      C x → (∀ n i, 0 ≤ x n i) → y ∈ P.allocSet →
      (∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)) →
      ∃ x' : V → Fin M → ℤ, C x' ∧ (∀ n i, x' n i ∈ Finset.Icc 0 P.demandCapBound) ∧
        (∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x' m i : ℝ)) ∧
        (∀ n i, ∑ m ∈ tree.ancestors n, (x' m i : ℝ) ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ))) :
    ∃ x eta y u, (P.IsMSFeasible x eta y u ∧ C x) ∧
      ∀ x' eta' y' u', P.IsMSFeasible x' eta' y' u' → C x' →
        P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤
          P.extensiveObj (fun n i ↦ (x' n i : ℝ)) eta' y' u' := by
  classical
  have hB : 0 ≤ P.demandCapBound := Int.natCast_nonneg _
  let boxX : Finset (V → Fin M → ℤ) :=
    Fintype.piFinset fun _ : V ↦ Fintype.piFinset fun _ : Fin M ↦ Finset.Icc 0 P.demandCapBound
  let sliceY : (V → Fin M → ℤ) → Set (V → Fin M → Fin N → ℝ) := fun x ↦
    {y ∈ P.allocSet | ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)}
  let feasX : Finset (V → Fin M → ℤ) := boxX.filter fun x ↦ C x ∧ (sliceY x).Nonempty
  have hB_mem : (fun _ _ ↦ P.demandCapBound) ∈ feasX := by
    obtain ⟨y₀, hy₀⟩ := P.allocSet_nonempty
    refine Finset.mem_filter.mpr ⟨by simp [boxX, Fintype.mem_piFinset, hB], hCB, ⟨y₀, hy₀, ?_⟩⟩
    intro n i
    calc P.reqCap n y₀ i ≤ (⌈P.reqCap n y₀ i⌉ : ℝ) := Int.le_ceil _
      _ ≤ (P.demandCapBound : ℝ) := by exact_mod_cast P.ceil_reqCap_le_demandCapBound hy₀ n i
      _ ≤ ∑ m ∈ tree.ancestors n, (P.demandCapBound : ℝ) :=
          Finset.single_le_sum (f := fun _ : V ↦ (P.demandCapBound : ℝ))
            (fun _ _ ↦ by exact_mod_cast hB) (tree.mem_ancestors_self n)
  have hslice_compact : ∀ x, IsCompact (sliceY x) := fun x ↦ by
    have hcl : IsClosed {y : V → Fin M → Fin N → ℝ |
        ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)} := by
      have heq : {y : V → Fin M → Fin N → ℝ |
          ∀ n i, P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)} =
          ⋂ n : V, ⋂ i : Fin M,
            {y : V → Fin M → Fin N → ℝ | P.reqCap n y i ≤ ∑ m ∈ tree.ancestors n, (x m i : ℝ)} := by
        ext y; simp
      rw [heq]
      exact isClosed_iInter fun n ↦ isClosed_iInter fun i ↦
        isClosed_le (P.continuous_reqCap n i) continuous_const
    exact P.isCompact_allocSet.of_isClosed_subset (P.isClosed_allocSet.inter hcl) fun _ hy ↦ hy.1
  have hmin_y : ∀ x ∈ feasX, ∃ y ∈ sliceY x,
      IsMinOn (fun y' ↦ P.treeECRMObj (fun n i ↦ (x n i : ℝ)) y') (sliceY x) y := fun x hx ↦
    (hslice_compact x).exists_isMinOn (Finset.mem_filter.mp hx).2.2
      (P.continuous_treeECRMObj.comp (continuous_const.prodMk continuous_id)).continuousOn
  choose yBest hyBest_mem hyBest_min using fun x : feasX ↦ hmin_y x.val x.prop
  obtain ⟨xStarSub, _, hxStar_min⟩ := (Finset.univ : Finset feasX).exists_min_image
    (fun x : feasX ↦ P.treeECRMObj (fun n i ↦ (x.val n i : ℝ)) (yBest x))
    ⟨⟨_, hB_mem⟩, Finset.mem_univ _⟩
  let xStar := xStarSub.val
  let yStar := yBest xStarSub
  have hxStar_props := Finset.mem_filter.mp xStarSub.prop
  have hxStar_nn : ∀ n i, 0 ≤ (xStar n i : ℝ) := fun n i ↦ by
    have hmem := hxStar_props.1
    simp only [boxX, Fintype.mem_piFinset, Finset.mem_Icc] at hmem
    exact_mod_cast (hmem n i).1
  have hyStar_slice := hyBest_mem xStarSub
  let xcStar : V → Fin M → ℝ := fun n i ↦ (xStar n i : ℝ)
  refine ⟨xStar, P.optEta xcStar yStar, yStar, P.optU xcStar yStar,
    ⟨⟨hyStar_slice.1.2, hyStar_slice.2, fun _ hn ↦ P.nodeStageCost_le_optU_add_optEta _ _ hn,
      hxStar_nn, hyStar_slice.1.1, fun _ hn ↦ P.optU_nonneg _ _ hn⟩, hxStar_props.2.1⟩, ?_⟩
  intro x' eta' y' u' hfeas hCx'
  have hx'_nn : ∀ n i, 0 ≤ x' n i := fun n i ↦ Int.cast_nonneg_iff.mp (hfeas.2.2.2.1 n i)
  have hy'_mem : y' ∈ P.allocSet := ⟨hfeas.2.2.2.2.1, hfeas.1⟩
  obtain ⟨x'', hCx'', hx''_box, hx''_cap, hx''_le⟩ := htrunc x' y' hCx' hx'_nn hy'_mem hfeas.2.1
  let x''Sub : feasX := ⟨x'', Finset.mem_filter.mpr
    ⟨by simpa only [boxX, Fintype.mem_piFinset] using hx''_box, hCx'', ⟨y', hy'_mem, hx''_cap⟩⟩⟩
  calc P.extensiveObj xcStar (P.optEta xcStar yStar) yStar (P.optU xcStar yStar)
      = P.treeECRMObj xcStar yStar := P.extensiveObj_optEta_optU _ _
    _ ≤ P.treeECRMObj (fun n i ↦ (x'' n i : ℝ)) (yBest x''Sub) :=
        hxStar_min x''Sub (Finset.mem_univ _)
    _ ≤ P.treeECRMObj (fun n i ↦ (x'' n i : ℝ)) y' := hyBest_min x''Sub ⟨hy'_mem, hx''_cap⟩
    _ ≤ P.treeECRMObj (fun n i ↦ (x' n i : ℝ)) y' := P.treeECRMObj_mono_cumCap y' hx''_le
    _ ≤ P.extensiveObj (fun n i ↦ (x' n i : ℝ)) eta' y' u' :=
        P.treeECRMObj_le_extensiveObj _ eta' y' u' hfeas.2.2.1 hfeas.2.2.2.2.2

/-- Existence of an optimal solution to the integer risk-averse multistage model (`MS`). -/
theorem exists_isMSOptimal : ∃ x eta y u, P.IsMSOptimal x eta y u := by
  obtain ⟨x, eta, y, u, ⟨hfeas, _⟩, hopt⟩ :=
    P.exists_optimal_int_of_truncation (fun _ ↦ True) trivial (fun x y _ hx_nn hy hcap ↦ by
      let X_int : V → Fin M → ℤ := fun n i ↦
        (tree.ancestors n).sup' (tree.ancestors_nonempty n) fun m ↦ ⌈P.reqCap m y i⌉
      let x' : V → Fin M → ℤ := fun n i ↦
        if (tree.stage n).val = 0 then X_int tree.root i else X_int n i - X_int (tree.parent n) i
      have hx'_sum : ∀ n i, ∑ m ∈ tree.ancestors n, x' m i = X_int n i := fun n i ↦
        tree.sum_ancestors_telescope (fun m ↦ x' m i) (fun m ↦ X_int m i)
          (by simp [x', tree.stage_root])
          (fun m hm ↦ by simp [x', mt tree.stage_val_eq_zero_iff.mp hm]) n
      have hX_nn : ∀ n i, 0 ≤ X_int n i := fun n i ↦
        (Int.ceil_nonneg (P.reqCap_nonneg (fun j ↦ hy.1 n i j))).trans
          (Finset.le_sup' (fun m ↦ ⌈P.reqCap m y i⌉) (tree.mem_ancestors_self n))
      have hx'_nn : ∀ n i, 0 ≤ x' n i := fun n i ↦ by
        dsimp only [x']; split_ifs with h0
        · exact hX_nn tree.root i
        · exact sub_nonneg.mpr (Finset.sup'_le _ _ fun m hm ↦ Finset.le_sup'
            (fun l ↦ ⌈P.reqCap l y i⌉)
            (tree.ancestors_parent_subset (mt tree.stage_val_eq_zero_iff.mpr h0) hm))
      have hx'_ub : ∀ n i, x' n i ≤ P.demandCapBound := fun n i ↦ by
        have hX_ub : X_int n i ≤ P.demandCapBound :=
          Finset.sup'_le _ _ fun m _ ↦ P.ceil_reqCap_le_demandCapBound hy m i
        dsimp only [x']; split_ifs with h0
        · exact Finset.sup'_le _ _ fun m _ ↦ P.ceil_reqCap_le_demandCapBound hy m i
        · linarith [hX_nn (tree.parent n) i]
      refine ⟨x', trivial, fun n i ↦ Finset.mem_Icc.mpr ⟨hx'_nn n i, hx'_ub n i⟩,
        fun n i ↦ ?_, fun n i ↦ ?_⟩
      · rw [← Int.cast_sum, hx'_sum]
        have hceil : ⌈P.reqCap n y i⌉ ≤ X_int n i :=
          Finset.le_sup' (fun m ↦ ⌈P.reqCap m y i⌉) (tree.mem_ancestors_self n)
        exact (Int.le_ceil _).trans (by exact_mod_cast hceil)
      · rw [← Int.cast_sum, ← Int.cast_sum, Int.cast_le, hx'_sum]
        refine Finset.sup'_le _ _ fun m hm ↦ Int.ceil_le.mpr ?_
        rw [Int.cast_sum]
        exact (hcap m i).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (tree.ancestors_subset_of_mem_ancestors hm)
            fun l _ _ ↦ by exact_mod_cast hx_nn l i))
  exact ⟨x, eta, y, u, hfeas, fun x' eta' y' u' hf ↦ hopt x' eta' y' u' hf trivial⟩

/-- Existence of an optimal solution to the integer risk-averse two-stage model (`TS`). -/
theorem exists_isTSOptimal : ∃ x eta y u, P.IsTSOptimal x eta y u := by
  let C : (V → Fin M → ℤ) → Prop := fun x ↦
    ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t → x m = x n
  have hC_iff : ∀ x : V → Fin M → ℤ, C x ↔
      ∀ (t : Fin T) (m n : V), m ∈ tree.stageNodes t → n ∈ tree.stageNodes t →
        (fun i ↦ (x m i : ℝ)) = (fun i ↦ (x n i : ℝ)) := fun x ↦ by simp [C, funext_iff]
  obtain ⟨x, eta, y, u, ⟨hfeas, hCx⟩, hopt⟩ :=
    P.exists_optimal_int_of_truncation C (fun _ _ _ _ _ ↦ rfl) (fun x y hCx' hx_nn hy hcap ↦ by
      let stageCeil : Fin T → Fin M → ℤ := fun s i ↦
        (tree.stageNodes s).sup' (tree.stageNodes_nonempty s) fun l ↦ ⌈P.reqCap l y i⌉
      let X_int : Fin T → Fin M → ℤ := fun t i ↦
        (Finset.univ.filter (· ≤ t)).sup' ⟨t, by simp⟩ fun s ↦ stageCeil s i
      let x' : V → Fin M → ℤ := fun n i ↦
        if h : (tree.stage n).val = 0 then X_int ⟨0, tree.hT⟩ i
        else X_int (tree.stage n) i - X_int ⟨(tree.stage n).val - 1, by omega⟩ i
      have hx'_sum : ∀ n i, ∑ m ∈ tree.ancestors n, x' m i = X_int (tree.stage n) i := fun n i ↦
        tree.sum_ancestors_telescope (fun m ↦ x' m i) (fun m ↦ X_int (tree.stage m) i)
          (by simp [x', tree.stage_root])
          (fun m hm ↦ by
            have h0 : (tree.stage m).val ≠ 0 := mt tree.stage_val_eq_zero_iff.mp hm
            have hpar := tree.stage_parent m hm
            have hst : (⟨(tree.stage m).val - 1, by omega⟩ : Fin T) = tree.stage (tree.parent m) :=
              Fin.ext (by dsimp; omega)
            simp [x', h0, hst]) n
      have hX_nn : ∀ t i, 0 ≤ X_int t i := fun t i ↦ by
        obtain ⟨l, hl⟩ := tree.stageNodes_nonempty t
        exact (Int.ceil_nonneg (P.reqCap_nonneg (fun j ↦ hy.1 l i j))).trans
          ((Finset.le_sup' (fun l' ↦ ⌈P.reqCap l' y i⌉) hl).trans
            (Finset.le_sup' (fun s ↦ stageCeil s i) (by simp)))
      have hx'_nn : ∀ n i, 0 ≤ x' n i := fun n i ↦ by
        dsimp only [x']; split_ifs with h0
        · exact hX_nn ⟨0, tree.hT⟩ i
        · refine sub_nonneg.mpr (Finset.sup'_le _ _ fun s hs ↦
            Finset.le_sup' (fun s' ↦ stageCeil s' i) ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hs ⊢
          omega
      have hx'_ub : ∀ n i, x' n i ≤ P.demandCapBound := fun n i ↦ by
        have hX_ub : ∀ t, X_int t i ≤ P.demandCapBound := fun t ↦
          Finset.sup'_le _ _ fun s _ ↦ Finset.sup'_le _ _ fun l _ ↦
            P.ceil_reqCap_le_demandCapBound hy l i
        dsimp only [x']; split_ifs with h0
        · exact hX_ub ⟨0, tree.hT⟩
        · linarith [hX_ub (tree.stage n), hX_nn ⟨(tree.stage n).val - 1, by omega⟩ i]
      have hx'_C : C x' := fun t m n hm hn ↦ by
        ext i; simp only [x', tree.mem_stageNodes_iff.mp hm, tree.mem_stageNodes_iff.mp hn]
      refine ⟨x', hx'_C, fun n i ↦ Finset.mem_Icc.mpr ⟨hx'_nn n i, hx'_ub n i⟩,
        fun n i ↦ ?_, fun n i ↦ ?_⟩
      · rw [← Int.cast_sum, hx'_sum]
        have hceil : ⌈P.reqCap n y i⌉ ≤ X_int (tree.stage n) i :=
          (Finset.le_sup' (fun l ↦ ⌈P.reqCap l y i⌉) (tree.mem_stageNodes_iff.mpr rfl)).trans
            (Finset.le_sup' (fun s ↦ stageCeil s i) (by simp))
        exact (Int.le_ceil _).trans (by exact_mod_cast hceil)
      · rw [← Int.cast_sum, ← Int.cast_sum, Int.cast_le, hx'_sum]
        refine Finset.sup'_le _ _ fun s hs ↦ Finset.sup'_le _ _ fun l hl ↦ Int.ceil_le.mpr ?_
        have hs_le : s ≤ tree.stage n := (Finset.mem_filter.mp hs).2
        let m := tree.ancestorAtStage n s hs_le
        have hsum_eq : ∑ k ∈ tree.ancestors l, x k i = ∑ k ∈ tree.ancestors m, x k i :=
          tree.sum_ancestors_eq_of_stage_const
            (fun s' a b ha hb ↦ congr_fun (hCx' s' a b ha hb) i) hl
            (tree.ancestorAtStage_mem_stageNodes n s hs_le)
        have hsum_eq_r : ∑ k ∈ tree.ancestors l, (x k i : ℝ) =
            ∑ k ∈ tree.ancestors m, (x k i : ℝ) := by
          rw [← Int.cast_sum, ← Int.cast_sum, hsum_eq]
        have hanc_le : ∑ k ∈ tree.ancestors m, (x k i : ℝ) ≤
            ∑ k ∈ tree.ancestors n, (x k i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (tree.ancestors_subset_of_mem_ancestors (tree.ancestorAtStage_mem_ancestors n s hs_le))
            fun k _ _ ↦ by exact_mod_cast hx_nn k i
        rw [Int.cast_sum]
        exact (hcap l i).trans (hsum_eq_r.le.trans hanc_le))
  exact ⟨x, eta, y, u, ⟨hfeas, (hC_iff x).mp hCx⟩,
    fun x' eta' y' u' ⟨hf, hc⟩ ↦ hopt x' eta' y' u' hf ((hC_iff x').mpr hc)⟩

/-! ### Optimal-value API, ordering inequalities, and nonnegativity of `vmsR` -/

private lemma isLeast_sInf_of_exists {α : Type*} {Feas : α → Prop} {obj : α → ℝ}
    (hex : ∃ a, Feas a ∧ ∀ a', Feas a' → obj a ≤ obj a') :
    IsLeast {v : ℝ | ∃ a, Feas a ∧ obj a = v} (sInf {v : ℝ | ∃ a, Feas a ∧ obj a = v}) := by
  obtain ⟨a, hf, hmin⟩ := hex
  have hl : IsLeast {v : ℝ | ∃ a', Feas a' ∧ obj a' = v} (obj a) :=
    ⟨⟨a, hf, rfl⟩, by rintro _ ⟨a', hf', rfl⟩; exact hmin a' hf'⟩
  rwa [hl.csInf_eq]

lemma isLeast_zMSLP_set :
    IsLeast {v : ℝ | ∃ x eta y u, P.IsMSLPFeasible x eta y u ∧ P.extensiveObj x eta y u = v}
      P.zMSLP := by
  obtain ⟨x, eta, y, u, hf, hm⟩ := P.exists_isMSLPOptimal
  have h := isLeast_sInf_of_exists (Feas := fun q : (_ × _ × _ × _) ↦
    P.IsMSLPFeasible q.1 q.2.1 q.2.2.1 q.2.2.2)
    (obj := fun q ↦ P.extensiveObj q.1 q.2.1 q.2.2.1 q.2.2.2)
    ⟨⟨x, eta, y, u⟩, hf, fun q hq ↦ hm q.1 q.2.1 q.2.2.1 q.2.2.2 hq⟩
  simpa [zMSLP] using h

lemma isLeast_zTSLP_set :
    IsLeast {v : ℝ | ∃ x eta y u, P.IsTSLPFeasible x eta y u ∧ P.extensiveObj x eta y u = v}
      P.zTSLP := by
  obtain ⟨x, eta, y, u, hf, hm⟩ := P.exists_isTSLPOptimal
  have h := isLeast_sInf_of_exists (Feas := fun q : (_ × _ × _ × _) ↦
    P.IsTSLPFeasible q.1 q.2.1 q.2.2.1 q.2.2.2)
    (obj := fun q ↦ P.extensiveObj q.1 q.2.1 q.2.2.1 q.2.2.2)
    ⟨⟨x, eta, y, u⟩, hf, fun q hq ↦ hm q.1 q.2.1 q.2.2.1 q.2.2.2 hq⟩
  simpa [zTSLP] using h

lemma isLeast_zMSR_set :
    IsLeast {v : ℝ | ∃ x eta y u, P.IsMSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} P.zMSR := by
  obtain ⟨x, eta, y, u, hf, hm⟩ := P.exists_isMSOptimal
  have h := isLeast_sInf_of_exists (Feas := fun q : (_ × _ × _ × _) ↦
    P.IsMSFeasible q.1 q.2.1 q.2.2.1 q.2.2.2)
    (obj := fun q ↦ P.extensiveObj (fun n i ↦ (q.1 n i : ℝ)) q.2.1 q.2.2.1 q.2.2.2)
    ⟨⟨x, eta, y, u⟩, hf, fun q hq ↦ hm q.1 q.2.1 q.2.2.1 q.2.2.2 hq⟩
  simpa [zMSR] using h

lemma isLeast_zTSR_set :
    IsLeast {v : ℝ | ∃ x eta y u, P.IsTSFeasible x eta y u ∧
      P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = v} P.zTSR := by
  obtain ⟨x, eta, y, u, hf, hm⟩ := P.exists_isTSOptimal
  have h := isLeast_sInf_of_exists (Feas := fun q : (_ × _ × _ × _) ↦
    P.IsTSFeasible q.1 q.2.1 q.2.2.1 q.2.2.2)
    (obj := fun q ↦ P.extensiveObj (fun n i ↦ (q.1 n i : ℝ)) q.2.1 q.2.2.1 q.2.2.2)
    ⟨⟨x, eta, y, u⟩, hf, fun q hq ↦ hm q.1 q.2.1 q.2.2.1 q.2.2.2 hq⟩
  simpa [zTSR] using h

/-- Any `MSLP`-feasible tuple upper bounds `P.zMSLP`. -/
lemma zMSLP_le_of_feasible {x : V → Fin M → ℝ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u : V → ℝ} (h : P.IsMSLPFeasible x eta y u) : P.zMSLP ≤ P.extensiveObj x eta y u :=
  P.isLeast_zMSLP_set.2 ⟨x, eta, y, u, h, rfl⟩

/-- Any `TSLP`-feasible tuple upper bounds `P.zTSLP`. -/
lemma zTSLP_le_of_feasible {x : V → Fin M → ℝ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u : V → ℝ} (h : P.IsTSLPFeasible x eta y u) : P.zTSLP ≤ P.extensiveObj x eta y u :=
  P.isLeast_zTSLP_set.2 ⟨x, eta, y, u, h, rfl⟩

/-- Any `MS`-feasible tuple upper bounds `P.zMSR`. -/
lemma zMSR_le_of_feasible {x : V → Fin M → ℤ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u : V → ℝ} (h : P.IsMSFeasible x eta y u) :
    P.zMSR ≤ P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u :=
  P.isLeast_zMSR_set.2 ⟨x, eta, y, u, h, rfl⟩

/-- Any `TS`-feasible tuple upper bounds `P.zTSR`. -/
lemma zTSR_le_of_feasible {x : V → Fin M → ℤ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ}
    {u : V → ℝ} (h : P.IsTSFeasible x eta y u) :
    P.zTSR ≤ P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u :=
  P.isLeast_zTSR_set.2 ⟨x, eta, y, u, h, rfl⟩

/-- Every `MSLP`-optimal solution attains `P.zMSLP`. -/
lemma IsMSLPOptimal.extensiveObj_eq_zMSLP {x : V → Fin M → ℝ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ} (h : P.IsMSLPOptimal x eta y u) :
    P.extensiveObj x eta y u = P.zMSLP := by
  obtain ⟨x', eta', y', u', hf', heq'⟩ := P.isLeast_zMSLP_set.1
  exact le_antisymm (heq' ▸ h.2 x' eta' y' u' hf') (P.zMSLP_le_of_feasible h.1)

/-- Every `TSLP`-optimal solution attains `P.zTSLP`. -/
lemma IsTSLPOptimal.extensiveObj_eq_zTSLP {x : V → Fin M → ℝ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ} (h : P.IsTSLPOptimal x eta y u) :
    P.extensiveObj x eta y u = P.zTSLP := by
  obtain ⟨x', eta', y', u', hf', heq'⟩ := P.isLeast_zTSLP_set.1
  exact le_antisymm (heq' ▸ h.2 x' eta' y' u' hf') (P.zTSLP_le_of_feasible h.1)

/-- Every `MS`-optimal solution attains `P.zMSR`. -/
lemma IsMSOptimal.extensiveObj_eq_zMSR {x : V → Fin M → ℤ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ} (h : P.IsMSOptimal x eta y u) :
    P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = P.zMSR := by
  obtain ⟨x', eta', y', u', hf', heq'⟩ := P.isLeast_zMSR_set.1
  exact le_antisymm (heq' ▸ h.2 x' eta' y' u' hf') (P.zMSR_le_of_feasible h.1)

/-- Every `TS`-optimal solution attains `P.zTSR`. -/
lemma IsTSOptimal.extensiveObj_eq_zTSR {x : V → Fin M → ℤ} {eta : V → ℝ}
    {y : V → Fin M → Fin N → ℝ} {u : V → ℝ} (h : P.IsTSOptimal x eta y u) :
    P.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u = P.zTSR := by
  obtain ⟨x', eta', y', u', hf', heq'⟩ := P.isLeast_zTSR_set.1
  exact le_antisymm (heq' ▸ h.2 x' eta' y' u' hf') (P.zTSR_le_of_feasible h.1)

/-- The optimal objective value of the multistage LP relaxation is nonnegative. -/
theorem zMSLP_nonneg : 0 ≤ P.zMSLP := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zMSLP_set.1
  rw [← heq]
  refine le_trans ?_ (P.treeECRMObj_le_extensiveObj x eta y u hfeas.2.2.1 hfeas.2.2.2.2.2)
  have hg_nn : ∀ n : V, 0 ≤ P.nodeStageCost x y n := fun n ↦
    add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.maintCost_nonneg _ i)
        (Finset.sum_nonneg fun m _ ↦ hfeas.2.2.2.1 m i))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (P.opCost_nonneg _ i j) (hfeas.2.2.2.2.1 n i j))
  refine add_nonneg (hg_nn tree.root) (Finset.sum_nonneg fun n hn ↦ ?_)
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  refine mul_nonneg (tree.prob_nonneg n) ?_
  rw [P.nodeCondRisk_of_lt x y hlt]
  have hexp_nn : 0 ≤ ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (tree.condProb_pos n m).le (hg_nn m.val)
  exact add_nonneg (mul_nonneg (P.one_sub_lam_nonneg t') hexp_nn)
    (mul_nonneg (P.lam_nonneg t')
      (hexp_nn.trans (sum_mul_le_finCVaR (tree.isProbDist_condProb hlt) (P.alpha_mem t') _)))

/-- The multistage LP relaxation lower bounds the integer multistage model: `zMSLP ≤ zMSR`. -/
theorem zMSLP_le_zMSR : P.zMSLP ≤ P.zMSR := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zMSR_set.1
  exact heq ▸ P.zMSLP_le_of_feasible hfeas

/-- The multistage LP relaxation lower bounds the two-stage LP relaxation: `zMSLP ≤ zTSLP`. -/
theorem zMSLP_le_zTSLP : P.zMSLP ≤ P.zTSLP := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zTSLP_set.1
  exact heq ▸ P.zMSLP_le_of_feasible hfeas.1

/-- The two-stage LP relaxation lower bounds the integer two-stage model: `zTSLP ≤ zTSR`. -/
theorem zTSLP_le_zTSR : P.zTSLP ≤ P.zTSR := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zTSR_set.1
  exact heq ▸ P.zTSLP_le_of_feasible hfeas

/-- The integer multistage model achieves cost no greater than the integer two-stage model:
`zMSR ≤ zTSR`. -/
theorem zMSR_le_zTSR : P.zMSR ≤ P.zTSR := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P.isLeast_zTSR_set.1
  exact heq ▸ P.zMSR_le_of_feasible hfeas.1

/-- Nonnegativity of the value of risk-averse multistage stochastic programming: `0 ≤ P.vmsR`. -/
theorem vmsR_nonneg : 0 ≤ P.vmsR := sub_nonneg.mpr P.zMSR_le_zTSR

/-! ### Monotonicity of optimal objective values in the risk-attitude parameter -/

private lemma treeECRMObj_mono_lam {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t)
    (x : V → Fin M → ℝ) (y : V → Fin M → Fin N → ℝ) :
    P₁.treeECRMObj x y ≤ P₂.treeECRMObj x y := by
  have hg : P₁.nodeStageCost x y = P₂.nodeStageCost x y := by
    ext n; simp [nodeStageCost, hmaint, hop]
  rw [treeECRMObj, treeECRMObj, hg]
  refine add_le_add_right (Finset.sum_le_sum fun n hn ↦ ?_) _
  have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
  have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
  let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ (tree.prob_nonneg n)
  have h1 : P₁.nodeCondRisk x y n =
      (1 - P₁.lam t') * (∑ m : tree.children n, tree.condProb n m * P₂.nodeStageCost x y m.val) +
        P₁.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P₂.alpha t')
          (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val) := by
    simp [nodeCondRisk, hlt, t', hg, halpha]
  have h2 : P₂.nodeCondRisk x y n =
      (1 - P₂.lam t') * (∑ m : tree.children n, tree.condProb n m * P₂.nodeStageCost x y m.val) +
        P₂.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P₂.alpha t')
          (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val) := by
    simp [nodeCondRisk, hlt, t']
  rw [h1, h2]
  have hle_cvar := sum_mul_le_finCVaR (tree.isProbDist_condProb hlt) (P₂.alpha_mem t')
    (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val)
  nlinarith [hlam t']

/-- Monotonicity of the risk-averse multistage optimal objective value `zMSR` in `lam`. -/
theorem zMSR_mono_lambda {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (hcap : P₁.unitCap = P₂.unitCap) (hdem : P₁.demand = P₂.demand)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t) :
    P₁.zMSR ≤ P₂.zMSR := by
  obtain ⟨x, eta, y, u, hfeas, heq⟩ := P₂.isLeast_zMSR_set.1
  let xc : V → Fin M → ℝ := fun n i ↦ (x n i : ℝ)
  have hfeas₁ : P₁.IsMSFeasible x (P₁.optEta xc y) y (P₁.optU xc y) :=
    ⟨by simpa [hdem] using hfeas.1, by simpa [reqCap, hcap] using hfeas.2.1,
     fun _ hn ↦ P₁.nodeStageCost_le_optU_add_optEta xc y hn,
     hfeas.2.2.2.1, hfeas.2.2.2.2.1, fun _ hn ↦ P₁.optU_nonneg xc y hn⟩
  calc P₁.zMSR ≤ P₁.extensiveObj xc (P₁.optEta xc y) y (P₁.optU xc y) :=
        P₁.zMSR_le_of_feasible hfeas₁
    _ = P₁.treeECRMObj xc y := P₁.extensiveObj_optEta_optU xc y
    _ ≤ P₂.treeECRMObj xc y := treeECRMObj_mono_lam hmaint hop halpha hlam xc y
    _ ≤ P₂.extensiveObj xc eta y u :=
        P₂.treeECRMObj_le_extensiveObj xc eta y u hfeas.2.2.1 hfeas.2.2.2.2.2
    _ = P₂.zMSR := heq

/-- Monotonicity of the risk-averse two-stage optimal objective value `zTSR` in `lam`. -/
theorem zTSR_mono_lambda {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (hcap : P₁.unitCap = P₂.unitCap) (hdem : P₁.demand = P₂.demand)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t) :
    P₁.zTSR ≤ P₂.zTSR := by
  obtain ⟨x, eta, y, u, ⟨hfeas, hconst⟩, heq⟩ := P₂.isLeast_zTSR_set.1
  let xc : V → Fin M → ℝ := fun n i ↦ (x n i : ℝ)
  have hfeas₁ : P₁.IsTSFeasible x (P₁.optEta xc y) y (P₁.optU xc y) :=
    ⟨⟨by simpa [hdem] using hfeas.1, by simpa [reqCap, hcap] using hfeas.2.1,
      fun _ hn ↦ P₁.nodeStageCost_le_optU_add_optEta xc y hn,
      hfeas.2.2.2.1, hfeas.2.2.2.2.1, fun _ hn ↦ P₁.optU_nonneg xc y hn⟩, hconst⟩
  calc P₁.zTSR ≤ P₁.extensiveObj xc (P₁.optEta xc y) y (P₁.optU xc y) :=
        P₁.zTSR_le_of_feasible hfeas₁
    _ = P₁.treeECRMObj xc y := P₁.extensiveObj_optEta_optU xc y
    _ ≤ P₂.treeECRMObj xc y := treeECRMObj_mono_lam hmaint hop halpha hlam xc y
    _ ≤ P₂.extensiveObj xc eta y u :=
        P₂.treeECRMObj_le_extensiveObj xc eta y u hfeas.2.2.1 hfeas.2.2.2.2.2
    _ = P₂.zTSR := heq

private lemma treeECRMObj_lt_of_spread {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t)
    {x : V → Fin M → ℝ} {y : V → Fin M → Fin N → ℝ} {n₀ : V} (hn₀ : n₀ ∉ tree.leaves)
    (hlam_lt : P₁.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩ <
      P₂.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩)
    (hspread : ∃ m₁ ∈ tree.children n₀, ∃ m₂ ∈ tree.children n₀,
      P₂.nodeStageCost x y m₁ ≠ P₂.nodeStageCost x y m₂) :
    P₁.treeECRMObj x y < P₂.treeECRMObj x y := by
  have hg : P₁.nodeStageCost x y = P₂.nodeStageCost x y := by
    ext n; simp [nodeStageCost, hmaint, hop]
  have hlt₀ : (tree.stage n₀).val + 1 < T := tree.notMem_leaves_iff.mp hn₀
  rw [treeECRMObj, treeECRMObj, hg]
  refine add_lt_add_right (Finset.sum_lt_sum (fun n hn ↦ ?_)
    ⟨n₀, tree.mem_nonLeaves_iff.mpr hlt₀, ?_⟩) _
  · have hlt : (tree.stage n).val + 1 < T := tree.mem_nonLeaves_iff.mp hn
    have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
    let t' : Fin T := ⟨(tree.stage n).val + 1, hlt⟩
    refine mul_le_mul_of_nonneg_left ?_ (tree.prob_nonneg n)
    have h1 : P₁.nodeCondRisk x y n =
        (1 - P₁.lam t') *
          (∑ m : tree.children n, tree.condProb n m * P₂.nodeStageCost x y m.val) +
          P₁.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P₂.alpha t')
            (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val) := by
      simp [nodeCondRisk, hlt, t', hg, halpha]
    have h2 : P₂.nodeCondRisk x y n =
        (1 - P₂.lam t') *
          (∑ m : tree.children n, tree.condProb n m * P₂.nodeStageCost x y m.val) +
          P₂.lam t' * ProbabilityTheory.finCVaR (tree.condProb n) (P₂.alpha t')
            (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val) := by
      simp [nodeCondRisk, hlt, t']
    rw [h1, h2]
    have hle_cvar := sum_mul_le_finCVaR (tree.isProbDist_condProb hlt) (P₂.alpha_mem t')
      (fun m : tree.children n ↦ P₂.nodeStageCost x y m.val)
    nlinarith [hlam t']
  · have _ : Nonempty (tree.children n₀) := (tree.children_nonempty_of_lt hlt₀).coe_sort
    let t' : Fin T := ⟨(tree.stage n₀).val + 1, hlt₀⟩
    refine mul_lt_mul_of_pos_left ?_ (tree.prob_pos n₀)
    have h1 : P₁.nodeCondRisk x y n₀ =
        (1 - P₁.lam t') *
          (∑ m : tree.children n₀, tree.condProb n₀ m * P₂.nodeStageCost x y m.val) +
          P₁.lam t' * ProbabilityTheory.finCVaR (tree.condProb n₀) (P₂.alpha t')
            (fun m : tree.children n₀ ↦ P₂.nodeStageCost x y m.val) := by
      simp [nodeCondRisk, hlt₀, t', hg, halpha]
    have h2 : P₂.nodeCondRisk x y n₀ =
        (1 - P₂.lam t') *
          (∑ m : tree.children n₀, tree.condProb n₀ m * P₂.nodeStageCost x y m.val) +
          P₂.lam t' * ProbabilityTheory.finCVaR (tree.condProb n₀) (P₂.alpha t')
            (fun m : tree.children n₀ ↦ P₂.nodeStageCost x y m.val) := by
      simp [nodeCondRisk, hlt₀, t']
    rw [h1, h2]
    rcases hspread with ⟨m₁, hm₁, m₂, hm₂, hne⟩
    have hlt_cvar := (sum_mul_lt_finCVaR_iff_exists_ne (tree.isProbDist_condProb hlt₀)
      (tree.condProb_pos n₀) (P₂.alpha_mem t')
      (fun m : tree.children n₀ ↦ P₂.nodeStageCost x y m.val)).mpr ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩, hne⟩
    nlinarith

/-- Strict monotonicity `P₁.zMSR < P₂.zMSR` when `lam` increases strictly at a non-leaf node whose
child stage costs are non-constant at an optimal solution of `P₂`. -/
theorem zMSR_lt_of_lam_lt {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (hcap : P₁.unitCap = P₂.unitCap) (hdem : P₁.demand = P₂.demand)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t)
    {x : V → Fin M → ℤ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hopt : P₂.IsMSOptimal x eta y u) {n₀ : V} (hn₀ : n₀ ∉ tree.leaves)
    (hlam_lt : P₁.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩ <
      P₂.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩)
    (hspread : ∃ m₁ ∈ tree.children n₀, ∃ m₂ ∈ tree.children n₀,
      P₂.nodeStageCost (fun n i ↦ (x n i : ℝ)) y m₁ ≠
        P₂.nodeStageCost (fun n i ↦ (x n i : ℝ)) y m₂) :
    P₁.zMSR < P₂.zMSR := by
  let xc : V → Fin M → ℝ := fun n i ↦ (x n i : ℝ)
  have hfeas₁ : P₁.IsMSFeasible x (P₁.optEta xc y) y (P₁.optU xc y) :=
    ⟨by simpa [hdem] using hopt.1.1, by simpa [reqCap, hcap] using hopt.1.2.1,
     fun _ hn ↦ P₁.nodeStageCost_le_optU_add_optEta xc y hn,
     hopt.1.2.2.2.1, hopt.1.2.2.2.2.1, fun _ hn ↦ P₁.optU_nonneg xc y hn⟩
  calc P₁.zMSR ≤ P₁.extensiveObj xc (P₁.optEta xc y) y (P₁.optU xc y) :=
        P₁.zMSR_le_of_feasible hfeas₁
    _ = P₁.treeECRMObj xc y := P₁.extensiveObj_optEta_optU xc y
    _ < P₂.treeECRMObj xc y := treeECRMObj_lt_of_spread hmaint hop halpha hlam hn₀ hlam_lt hspread
    _ ≤ P₂.extensiveObj xc eta y u :=
        P₂.treeECRMObj_le_extensiveObj xc eta y u hopt.1.2.2.1 hopt.1.2.2.2.2.2
    _ = P₂.zMSR := hopt.extensiveObj_eq_zMSR

/-- Strict monotonicity `P₁.zTSR < P₂.zTSR` when `lam` increases strictly at a non-leaf node whose
child stage costs are non-constant at an optimal solution of `P₂`. -/
theorem zTSR_lt_of_lam_lt {P₁ P₂ : StochCapacityParams T M N tree}
    (hmaint : P₁.maintCost = P₂.maintCost) (hop : P₁.opCost = P₂.opCost)
    (hcap : P₁.unitCap = P₂.unitCap) (hdem : P₁.demand = P₂.demand)
    (halpha : P₁.alpha = P₂.alpha) (hlam : ∀ t, P₁.lam t ≤ P₂.lam t)
    {x : V → Fin M → ℤ} {eta : V → ℝ} {y : V → Fin M → Fin N → ℝ} {u : V → ℝ}
    (hopt : P₂.IsTSOptimal x eta y u) {n₀ : V} (hn₀ : n₀ ∉ tree.leaves)
    (hlam_lt : P₁.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩ <
      P₂.lam ⟨(tree.stage n₀).val + 1, tree.notMem_leaves_iff.mp hn₀⟩)
    (hspread : ∃ m₁ ∈ tree.children n₀, ∃ m₂ ∈ tree.children n₀,
      P₂.nodeStageCost (fun n i ↦ (x n i : ℝ)) y m₁ ≠
        P₂.nodeStageCost (fun n i ↦ (x n i : ℝ)) y m₂) :
    P₁.zTSR < P₂.zTSR := by
  let xc : V → Fin M → ℝ := fun n i ↦ (x n i : ℝ)
  have hfeas₁ : P₁.IsTSFeasible x (P₁.optEta xc y) y (P₁.optU xc y) :=
    ⟨⟨by simpa [hdem] using hopt.1.1.1, by simpa [reqCap, hcap] using hopt.1.1.2.1,
      fun _ hn ↦ P₁.nodeStageCost_le_optU_add_optEta xc y hn,
      hopt.1.1.2.2.2.1, hopt.1.1.2.2.2.2.1, fun _ hn ↦ P₁.optU_nonneg xc y hn⟩, hopt.1.2⟩
  calc P₁.zTSR ≤ P₁.extensiveObj xc (P₁.optEta xc y) y (P₁.optU xc y) :=
        P₁.zTSR_le_of_feasible hfeas₁
    _ = P₁.treeECRMObj xc y := P₁.extensiveObj_optEta_optU xc y
    _ < P₂.treeECRMObj xc y := treeECRMObj_lt_of_spread hmaint hop halpha hlam hn₀ hlam_lt hspread
    _ ≤ P₂.extensiveObj xc eta y u :=
        P₂.treeECRMObj_le_extensiveObj xc eta y u hopt.1.1.2.2.1 hopt.1.1.2.2.2.2.2
    _ = P₂.zTSR := hopt.extensiveObj_eq_zTSR

end StochCapacityParams

end Papers.arxiv_2411_01370
