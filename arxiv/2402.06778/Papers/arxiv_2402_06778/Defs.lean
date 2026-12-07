module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions and Assumptions for Distributed Quasi-Newton Optimization (DQN & EC-DQN)

Core definitions, canonical carrier bridges, mixing-matrix assumptions, multi-agent convex smooth
coercive objective setup, step-size quantities, inverse-Hessian/Hessian spectral bounds, and the
unconstrained DQN and equality-constrained EC-DQN recurrences for `arXiv:2402.06778v2`
(*Distributed Quasi-Newton Method for Multi-Agent Optimization*, Ola Shorinwa & Mac Schwager),
formalized under standard Lean axioms.

## Main declarations

* **Carriers & consensus projections**: `AgentState`, `kronIdMap`, `meanProjMatrix`,
  `agentMeanVec`, `agentMean`, `agentDisagreement`, `scaleAgents`, `stateToMatrix`,
  `matrixToState`, `norm_kronIdMap_le_spectralNorm`,
  `norm_kronIdMap_le_of_mem_doublyStochastic`.
* **Graph, mixing & step-size definitions**: `IsCompatibleMixing` (using
  `SimpleGraph.closedNeighborSet`), `mixingRate`, `IsConsensusMixing`, `meanStepSize`,
  `IsBoundedStepSchedule`.
* **Multi-agent objectives (Assumptions 1–2)**: `IsSmoothConvexCoercive`, `aggAvgObj`,
  `aggSumObj`, `aggAvgGrad`, `jointObj`, `jointGrad`, `tendsto_aggAvgObj_cobounded`,
  `hasLipschitzGrad_aggAvgObj`, `hasLipschitzGrad_jointObj`,
  `exists_isMinOn_of_continuous_coercive`.
* **Spectral bounds, DQN & EC-DQN recurrences**: `HasSpectralBounds`, `IsDQNSequence`,
  `constrainedLagrangian`, `IsConstrainedKKT`, `kktResidual`, `IsLocalKKTStep`,
  `IsECDQNSequence`.

## Source correspondence

* `sections/preliminaries.tex` (`arXiv:2402.06778v2`): `AgentState`, `agentMean`,
  `IsCompatibleMixing`.
* `sections/problem.tex` (`arXiv:2402.06778v2`): `aggAvgObj` (`\label{eq:global_prob_uncons}`),
  `aggSumObj` (`\label{eq:global_prob_cons}`), `IsSmoothConvexCoercive`
  (`\label{assm:smooth_objective}`), `exists_isMinOn_of_continuous_coercive`
  (`\label{assm:solvable_problem}`), `IsConsensusMixing` (`\label{assm:mixing_matrix}`).
* `sections/distributed_algorithm.tex` & `sections/convergence_analysis.tex`: `jointObj`,
  `jointGrad`, `meanStepSize`, `IsBoundedStepSchedule`, `HasSpectralBounds`,
  `IsDQNSequence` (`\label{eq:dqn_joint_x_update}`–`\label{eq:dqn_joint_z_update}`,
  `\label{alg:distributed_algorithm_uncons}`).
* `sections/distributed_constrained_optimization.tex`: `constrainedLagrangian`
  (`\label{eq:lagrangian}`), `IsConstrainedKKT` (`\label{eq:KKT_stationarity}`,
  `\label{eq:KKT_primal_feasibility}`), `kktResidual` (`\label{eq:root_finding_problem}`),
  `IsLocalKKTStep` (`\label{eq:dis_newton_update_direction}`), `IsECDQNSequence`
  (`\label{alg:distributed_algorithm_cons}`).

## Formalization notes

See `Papers/arxiv-2402.06778/README.md` (`## Formalization Notes`) for details on the
Metropolis–Hastings diagonal sum, uniform spectral bounds on Hessian/inverse-Hessian estimates,
and step-size stability thresholds.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section

/-! ### 1. Agent State Space, Mean/Disagreement Projections, and Matrix Bridges -/

section AgentsAndMean

/-- Joint multi-agent state space over agent index type `ι` and decision coordinate type `κ`,
equipped with the Euclidean `PiLp 2` norm (isometric to the Frobenius norm on `Matrix ι κ ℝ`). -/
abbrev AgentState (ι κ : Type*) := PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ κ

/-- Kronecker-identity mixing operator `(A ⊗ I) x` acting on agent-indexed states in `PiLp 2`. -/
def kronIdMap {ι ι' E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix ι' ι ℝ) : (PiLp 2 fun _ : ι ↦ E) →ₗ[ℝ] (PiLp 2 fun _ : ι' ↦ E) where
  toFun x := WithLp.toLp 2 fun i' ↦ ∑ j : ι, A i' j • x j
  map_add' x y := by
    ext i'; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i'; simp [Finset.smul_sum, smul_comm c]

theorem kronIdMap_apply {ι ι' E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix ι' ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) (i' : ι') :
    kronIdMap A x i' = ∑ j : ι, A i' j • x j := (rfl)

theorem kronIdMap_id {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : kronIdMap (E := E) (1 : Matrix ι ι ℝ) = LinearMap.id := by
  ext x i
  simp [kronIdMap_apply, Matrix.one_apply]

theorem kronIdMap_sub {ι ι' E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Matrix ι' ι ℝ) : kronIdMap (E := E) (A - B) = kronIdMap A - kronIdMap B := by
  ext x i'
  simp [kronIdMap_apply, sub_smul, Finset.sum_sub_distrib]

theorem kronIdMap_mul {ι ι' ι'' E : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix ι'' ι' ℝ) (B : Matrix ι' ι ℝ) :
    kronIdMap (E := E) (A * B) = (kronIdMap A).comp (kronIdMap B) := by
  ext x i''
  simp only [kronIdMap_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- All-ones averaging matrix `(1 / |ι|) 1 1ᵀ` on `ι`. -/
noncomputable def meanProjMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem meanProjMatrix_def (ι : Type*) [Fintype ι] :
    meanProjMatrix ι = (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := (rfl)

theorem meanProjMatrix_apply (ι : Type*) [Fintype ι] (i j : ι) :
    meanProjMatrix ι i j = (Fintype.card ι : ℝ)⁻¹ := by
  rw [meanProjMatrix_def]; simp

theorem transpose_meanProjMatrix (ι : Type*) [Fintype ι] :
    (meanProjMatrix ι)ᵀ = meanProjMatrix ι := by
  ext i j
  simp [meanProjMatrix_apply]

theorem meanProjMatrix_mul_self (ι : Type*) [Fintype ι] [Nonempty ι] :
    meanProjMatrix ι * meanProjMatrix ι = meanProjMatrix ι := by
  ext i j
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply, meanProjMatrix_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]

/-- Row-wise mean vector `(1 / |ι|) ∑ i, x i`. -/
noncomputable def agentMeanVec {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i

theorem agentMeanVec_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentMeanVec x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := (rfl)

@[simp]
theorem agentMeanVec_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentMeanVec (x + y) = agentMeanVec x + agentMeanVec y := by
  simp only [agentMeanVec_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

@[simp]
theorem agentMeanVec_sub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentMeanVec (x - y) = agentMeanVec x - agentMeanVec y := by
  simp only [agentMeanVec_def, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Constant-row mean matrix `(1 / |ι|) 1 1ᵀ x` on `PiLp 2`. -/
noncomputable def agentMean {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun _ : ι ↦ agentMeanVec x

theorem agentMean_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean x = WithLp.toLp 2 fun _ : ι ↦ agentMeanVec x := (rfl)

theorem agentMean_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) (i : ι) : agentMean x i = agentMeanVec x := (rfl)

@[simp]
theorem agentMean_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) : agentMean (x + y) = agentMean x + agentMean y := by
  ext i
  simp only [agentMean_apply, PiLp.add_apply, agentMeanVec_add]

@[simp]
theorem agentMean_sub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) : agentMean (x - y) = agentMean x - agentMean y := by
  ext i
  simp only [agentMean_apply, PiLp.sub_apply, agentMeanVec_sub]

/-- Disagreement vector `x - agentMean x` (denoted `\tilde{x}` in the paper). -/
noncomputable def agentDisagreement {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  x - agentMean x

theorem agentDisagreement_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) : agentDisagreement x = x - agentMean x := (rfl)

theorem agentDisagreement_apply {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) (i : ι) : agentDisagreement x i = x i - agentMeanVec x := (rfl)

@[simp]
theorem agentDisagreement_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (x + y) = agentDisagreement x + agentDisagreement y := by
  ext i
  simp only [agentDisagreement_apply, PiLp.add_apply, agentMeanVec_add, sub_add_sub_comm]

@[simp]
theorem agentDisagreement_sub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (x - y) = agentDisagreement x - agentDisagreement y := by
  ext i
  simp only [agentDisagreement_apply, PiLp.sub_apply, agentMeanVec_sub, sub_sub_sub_comm]

theorem agentMean_eq_kronIdMap {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean x = kronIdMap (meanProjMatrix ι) x := by
  ext i
  simp only [agentMean_apply, agentMeanVec_def, kronIdMap_apply, meanProjMatrix_apply,
    ← Finset.smul_sum]

theorem agentDisagreement_eq_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement x = kronIdMap (1 - meanProjMatrix ι) x := by
  rw [agentDisagreement_def, kronIdMap_sub, kronIdMap_id, LinearMap.sub_apply,
    LinearMap.id_apply, agentMean_eq_kronIdMap]

theorem sum_agentDisagreement {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, agentDisagreement x i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [agentDisagreement_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, agentMeanVec_def, smul_smul, mul_inv_cancel₀ hcard, one_smul,
    sub_self]

@[simp]
theorem agentMean_agentDisagreement {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean (agentDisagreement x) = 0 := by
  ext i
  simp only [agentMean_apply, agentMeanVec_def, sum_agentDisagreement, smul_zero, PiLp.zero_apply]

@[simp]
theorem agentMean_agentMean {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean (agentMean x) = agentMean x := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  simp only [agentMean_apply, agentMeanVec_def, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]

@[simp]
theorem agentDisagreement_agentMean {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (agentMean x) = 0 := by
  simp [agentDisagreement_def]

@[simp]
theorem agentDisagreement_agentDisagreement {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (agentDisagreement x) = agentDisagreement x := by
  simp [agentDisagreement_def]

section HilbertSpaceNorms

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_agentMean_agentDisagreement [Nonempty ι] (x y : PiLp 2 fun _ : ι ↦ E) :
    ⟪agentMean x, agentDisagreement y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [agentMean_apply]
  rw [← inner_sum, sum_agentDisagreement, inner_zero_right]

theorem norm_sq_eq_agentMean_sq_add_agentDisagreement_sq [Nonempty ι]
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x‖ ^ 2 = ‖agentMean x‖ ^ 2 + ‖agentDisagreement x‖ ^ 2 := by
  have hadd : x = agentMean x + agentDisagreement x := by simp [agentDisagreement_def]
  conv_lhs => rw [hadd]
  rw [norm_add_sq_real, inner_agentMean_agentDisagreement, mul_zero, add_zero]

theorem norm_agentMean_sq_eq (x : PiLp 2 fun _ : ι ↦ E) :
    ‖agentMean x‖ ^ 2 = (Fintype.card ι : ℝ) * ‖agentMeanVec x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [agentMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_agentMean_eq (x : PiLp 2 fun _ : ι ↦ E) :
    ‖agentMean x‖ = Real.sqrt (Fintype.card ι : ℝ) * ‖agentMeanVec x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_agentMean_sq_eq, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem norm_agentMean_le [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) : ‖agentMean x‖ ≤ ‖x‖ := by
  have hsq : ‖agentMean x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_agentMean_sq_add_agentDisagreement_sq x]
    linarith [sq_nonneg ‖agentDisagreement x‖]
  nlinarith [norm_nonneg (agentMean x), norm_nonneg x]

theorem norm_agentDisagreement_le [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ‖agentDisagreement x‖ ≤ ‖x‖ := by
  have hsq : ‖agentDisagreement x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_agentMean_sq_add_agentDisagreement_sq x]
    linarith [sq_nonneg ‖agentMean x‖]
  nlinarith [norm_nonneg (agentDisagreement x), norm_nonneg x]

theorem agentMean_kronIdMap_of_mem_doublyStochastic [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean (kronIdMap W x) = agentMean x := by
  ext i
  simp only [agentMean_apply, agentMeanVec_def, kronIdMap_apply]
  congr 1
  calc ∑ k : ι, ∑ j : ι, W k j • x j
      = ∑ j : ι, ∑ k : ι, W k j • x j := Finset.sum_comm
    _ = ∑ j : ι, (∑ k : ι, W k j) • x j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_smul]
    _ = ∑ j : ι, x j := Finset.sum_congr rfl fun j _ ↦ by
        rw [sum_col_of_mem_doublyStochastic hW j, one_smul]

theorem agentDisagreement_kronIdMap_of_mem_doublyStochastic [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (kronIdMap W x) =
      kronIdMap (W - meanProjMatrix ι) (agentDisagreement x) := by
  have hW1 : W * meanProjMatrix ι = meanProjMatrix ι := by
    ext i j
    simp only [Matrix.mul_apply, meanProjMatrix_apply, ← Finset.sum_mul,
      sum_row_of_mem_doublyStochastic hW i, one_mul]
  have hM : W - meanProjMatrix ι = (W - meanProjMatrix ι) * (1 - meanProjMatrix ι) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    by_cases hne : Nonempty ι
    · rw [hW1, meanProjMatrix_mul_self]; abel
    · exact Matrix.ext fun i _ ↦ (hne ⟨i⟩).elim
  rw [agentDisagreement_def, agentMean_kronIdMap_of_mem_doublyStochastic hW, agentMean_eq_kronIdMap,
    ← LinearMap.sub_apply, ← kronIdMap_sub]
  conv_lhs => rw [hM, kronIdMap_mul, LinearMap.comp_apply, ← agentDisagreement_eq_kronIdMap]

theorem agentDisagreement_kronIdMap_eq_sub_meanProj [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    agentDisagreement (kronIdMap W x) = kronIdMap (W - meanProjMatrix ι) x := by
  rw [agentDisagreement_def, agentMean_kronIdMap_of_mem_doublyStochastic hW,
    agentMean_eq_kronIdMap, ← LinearMap.sub_apply, ← kronIdMap_sub]

theorem norm_kronIdMap_le_of_mem_doublyStochastic [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap W x‖ ≤ ‖x‖ := by
  have hsq : ‖kronIdMap W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖kronIdMap W x i‖ ^ 2
        ≤ ∑ i : ι, (∑ j : ι, W i j * ‖x j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [kronIdMap_apply]
          refine sq_le_sq' ?_ ?_
          · have h1 : 0 ≤ ∑ j : ι, W i j * ‖x j‖ := Finset.sum_nonneg fun j _ ↦
              mul_nonneg (nonneg_of_mem_doublyStochastic hW) (norm_nonneg _)
            linarith [norm_nonneg (∑ j : ι, W i j • x j)]
          · calc ‖∑ j : ι, W i j • x j‖ ≤ ∑ j : ι, ‖W i j • x j‖ := norm_sum_le _ _
              _ = ∑ j : ι, W i j * ‖x j‖ := Finset.sum_congr rfl fun j _ ↦ by
                  rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
      _ ≤ ∑ i : ι, ∑ j : ι, W i j * ‖x j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcvx := (convexOn_pow (𝕜 := ℝ) 2).map_sum_le
            (fun j _ ↦ nonneg_of_mem_doublyStochastic hW)
            (sum_row_of_mem_doublyStochastic hW i) (fun j _ ↦ Set.mem_Ici.mpr (norm_nonneg (x j)))
          simpa only [smul_eq_mul] using hcvx
      _ = ∑ j : ι, ‖x j‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]
  nlinarith [norm_nonneg (kronIdMap W x), norm_nonneg x]

end HilbertSpaceNorms

/-- Row-wise scaling of `AgentState` by per-agent scalars `α : ι → ℝ`. -/
noncomputable def scaleAgents {ι E : Type*} [SMul ℝ E]
    (α : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i ↦ α i • x i

theorem scaleAgents_def {ι E : Type*} [SMul ℝ E]
    (α : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    scaleAgents α x = WithLp.toLp 2 fun i ↦ α i • x i := (rfl)

theorem scaleAgents_apply {ι E : Type*} [SMul ℝ E]
    (α : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    scaleAgents α x i = α i • x i := (rfl)

theorem norm_scaleAgents_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ι → ℝ} {a : ℝ} (ha : ∀ i, |α i| ≤ a)
    (x : PiLp 2 fun _ : ι ↦ E) : ‖scaleAgents α x‖ ≤ a * ‖x‖ := by
  by_cases hne : Nonempty ι
  · have h0 : 0 ≤ a := le_trans (abs_nonneg (α hne.some)) (ha hne.some)
    have hsq : ‖scaleAgents α x‖ ^ 2 ≤ (a * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [scaleAgents_apply, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (α i)]) (ha i))
        (sq_nonneg _)
    nlinarith [norm_nonneg (scaleAgents α x), mul_nonneg h0 (norm_nonneg x)]
  · have hx0 : x = 0 := by ext i; exact (hne ⟨i⟩).elim
    have hs0 : scaleAgents α x = 0 := by ext i; exact (hne ⟨i⟩).elim
    rw [hs0, hx0, norm_zero, mul_zero]

/-- Matrix representation of an `AgentState ι κ` (rows indexed by agents `ι`, columns by `κ`). -/
noncomputable def stateToMatrix {ι κ : Type*} (x : AgentState ι κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ (x i) j

theorem stateToMatrix_def {ι κ : Type*} (x : AgentState ι κ) :
    stateToMatrix x = Matrix.of fun i j ↦ (x i) j := (rfl)

theorem stateToMatrix_apply {ι κ : Type*} (x : AgentState ι κ) (i : ι) (j : κ) :
    stateToMatrix x i j = (x i) j := (rfl)

/-- Conversion from `Matrix ι κ ℝ` back to `AgentState ι κ`. -/
noncomputable def matrixToState {ι κ : Type*} (A : Matrix ι κ ℝ) : AgentState ι κ :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j

theorem matrixToState_apply {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    matrixToState A i j = A i j := (rfl)

@[simp]
theorem stateToMatrix_matrixToState {ι κ : Type*} (A : Matrix ι κ ℝ) :
    stateToMatrix (matrixToState A) = A := by
  ext i j
  rw [stateToMatrix_apply, matrixToState_apply]

@[simp]
theorem matrixToState_stateToMatrix {ι κ : Type*} (x : AgentState ι κ) :
    matrixToState (stateToMatrix x) = x := by
  ext i j
  rw [matrixToState_apply, stateToMatrix_apply]

theorem stateToMatrix_kronIdMap {ι ι' κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι' ι ℝ) (x : AgentState ι κ) :
    stateToMatrix (kronIdMap A x) = A * stateToMatrix x := by
  ext i j
  simp [stateToMatrix_apply, kronIdMap_apply, Matrix.mul_apply]

open scoped Matrix.Norms.Frobenius in
theorem norm_stateToMatrix_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (x : AgentState ι κ) :
    ‖stateToMatrix x‖ = ‖x‖ := by
  have hsq : ‖stateToMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, Matrix.frobenius_real_inner_eq_sum_mul,
      PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [stateToMatrix_apply, Real.norm_eq_abs, sq]
  nlinarith [norm_nonneg (stateToMatrix x), norm_nonneg x]

open scoped Matrix.Norms.Frobenius in
/-- `kronIdMap` norm bound via `Matrix.spectralNorm`. -/
theorem norm_kronIdMap_le_spectralNorm {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ]
    [DecidableEq ι] (A : Matrix ι' ι ℝ) (x : AgentState ι κ) :
    ‖kronIdMap A x‖ ≤ Matrix.spectralNorm A * ‖x‖ := by
  rw [← norm_stateToMatrix_eq, stateToMatrix_kronIdMap, ← norm_stateToMatrix_eq x]
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul A (stateToMatrix x)

end AgentsAndMean

/-! ### 2. Communication Graph and Mixing Matrix Definitions -/

section MixingDefs

/-- Mixing matrix compatibility with `G`: `W i j = 0` for `j ∉ G.closedNeighborSet i`. -/
def IsCompatibleMixing {ι : Type*} (G : SimpleGraph ι) (W : Matrix ι ι ℝ) : Prop :=
  ∀ i j, j ∉ G.closedNeighborSet i → W i j = 0

theorem isCompatibleMixing_def {ι : Type*} (G : SimpleGraph ι) (W : Matrix ι ι ℝ) :
    IsCompatibleMixing G W = ∀ i j, j ∉ G.closedNeighborSet i → W i j = 0 := (rfl)

theorem isCompatibleMixing_iff {ι : Type*} (G : SimpleGraph ι) (W : Matrix ι ι ℝ) :
    IsCompatibleMixing G W ↔ ∀ i j, j ≠ i → ¬ G.Adj i j → W i j = 0 := by
  simp only [isCompatibleMixing_def, SimpleGraph.mem_closedNeighborSet, not_or]
  exact ⟨fun h i j hne hadj ↦ h i j ⟨hne, hadj⟩, fun h i j ⟨hne, hadj⟩ ↦ h i j hne hadj⟩

/-- Spectral norm `σ_max(W - (1 / |ι|) 1 1ᵀ)` measuring the consensus contraction rate. -/
noncomputable def mixingRate {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : ℝ :=
  Matrix.spectralNorm (W - meanProjMatrix ι)

theorem mixingRate_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    mixingRate W = Matrix.spectralNorm (W - meanProjMatrix ι) := (rfl)

theorem mixingRate_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    0 ≤ mixingRate W := Matrix.spectralNorm_nonneg _

/-- Consensus mixing condition (`W` is doubly stochastic and `mixingRate W < 1`). -/
def IsConsensusMixing {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : Prop :=
  W ∈ doublyStochastic ℝ ι ∧ mixingRate W < 1

theorem isConsensusMixing_def {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    IsConsensusMixing W = (W ∈ doublyStochastic ℝ ι ∧ mixingRate W < 1) := (rfl)

theorem isConsensusMixing_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    IsConsensusMixing W ↔ W ∈ doublyStochastic ℝ ι ∧ mixingRate W < 1 := (Iff.rfl)

/-- Metropolis–Hastings mixing matrix on an undirected communication graph `G` with offset `ε`,
summing off-diagonal neighbor weights over `r ≠ i` on the diagonal. -/
noncomputable def metropolisHastingsMatrix {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (ε : ℝ) :
    Matrix ι ι ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 1 - ∑ r ∈ Finset.univ.erase i, if G.Adj i r then
      (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0
    else if G.Adj i j then (max (G.degree i : ℝ) (G.degree j : ℝ) + ε)⁻¹ else 0

theorem metropolisHastingsMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) :
    metropolisHastingsMatrix G ε = Matrix.of fun i j ↦
      if i = j then 1 - ∑ r ∈ Finset.univ.erase i, if G.Adj i r then
        (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0
      else if G.Adj i j then (max (G.degree i : ℝ) (G.degree j : ℝ) + ε)⁻¹ else 0 := by
  unfold metropolisHastingsMatrix
  ext i j
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    congr 1
    refine Finset.sum_congr
      (congr_arg (fun d ↦ @Finset.erase ι d Finset.univ i) (Subsingleton.elim _ _))
      fun r _ ↦ ?_
    by_cases hr : G.Adj i r
    · simp only [hr, ↓reduceIte]; convert rfl
    · simp only [hr, ↓reduceIte]
  · simp only [hij, ↓reduceIte]
    by_cases hr : G.Adj i j
    · simp only [hr, ↓reduceIte]; convert rfl
    · simp only [hr, ↓reduceIte]

theorem metropolisHastingsMatrix_apply_ne {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) {i j : ι} (hij : i ≠ j) :
    metropolisHastingsMatrix G ε i j =
      if G.Adj i j then (max (G.degree i : ℝ) (G.degree j : ℝ) + ε)⁻¹ else 0 := by
  let _ := Classical.decEq ι
  rw [metropolisHastingsMatrix_def G ε]
  simp [hij]

theorem metropolisHastingsMatrix_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (ε : ℝ) (i : ι) :
    metropolisHastingsMatrix G ε i i =
      1 - ∑ r ∈ Finset.univ.erase i,
        if G.Adj i r then (max (G.degree i : ℝ) (G.degree r : ℝ) + ε)⁻¹ else 0 := by
  rw [metropolisHastingsMatrix_def G ε]
  simp

end MixingDefs

/-! ### 3. Multi-Agent Objective Functions and Smoothness/Coercivity Hypotheses -/

section MultiAgentObjective

/-- Multi-agent local objective regularity: each `f i` is convex on `univ`, coercive along
`Bornology.cobounded`, and `L i`-smooth (`0 < L i`) with gradient `g i`. -/
def IsSmoothConvexCoercive {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L : ι → ℝ) : Prop :=
  ∀ i : ι, ConvexOn ℝ Set.univ (f i) ∧
    Filter.Tendsto (f i) (Bornology.cobounded E) Filter.atTop ∧
    0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i)

theorem isSmoothConvexCoercive_def {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L : ι → ℝ) :
    IsSmoothConvexCoercive f g L = ∀ i : ι, ConvexOn ℝ Set.univ (f i) ∧
      Filter.Tendsto (f i) (Bornology.cobounded E) Filter.atTop ∧
      0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i) := (rfl)

theorem isSmoothConvexCoercive_iff {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (g : ι → E → E) (L : ι → ℝ) :
    IsSmoothConvexCoercive f g L ↔ ∀ i : ι, ConvexOn ℝ Set.univ (f i) ∧
      Filter.Tendsto (f i) (Bornology.cobounded E) Filter.atTop ∧
      0 < L i ∧ TauCeti.HasLipschitzGrad (L i) (f i) (g i) := (Iff.rfl)

/-- Normalized global objective `(1 / |ι|) ∑ i, f i x`. -/
noncomputable def aggAvgObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x

theorem aggAvgObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    aggAvgObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := (rfl)

/-- Aggregate sum objective `∑ i, f i x`. -/
noncomputable def aggSumObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) : ℝ :=
  ∑ i : ι, f i x

theorem aggSumObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    aggSumObj f x = ∑ i : ι, f i x := (rfl)

/-- Average gradient `(1 / |ι|) ∑ i, g i x`. -/
noncomputable def aggAvgGrad {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (g : ι → E → E) (x : E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i x

theorem aggAvgGrad_def {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (g : ι → E → E) (x : E) :
    aggAvgGrad g x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, g i x := (rfl)

/-- Joint separable multi-agent objective `∑ i, f i (x i)`. -/
noncomputable def jointObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ)
    (x : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  ∑ i : ι, f i (x i)

theorem jointObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ)
    (x : PiLp 2 fun _ : ι ↦ E) :
    jointObj f x = ∑ i : ι, f i (x i) := (rfl)

@[simp]
theorem jointObj_const {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    jointObj f (WithLp.toLp 2 fun _ : ι ↦ x) = aggSumObj f x := (rfl)

/-- Joint multi-agent gradient `(g i (x i))_{i ∈ ι}`. -/
noncomputable def jointGrad {ι E : Type*} (g : ι → E → E)
    (x : PiLp 2 fun _ : ι ↦ E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun i ↦ g i (x i)

theorem jointGrad_def {ι E : Type*} (g : ι → E → E)
    (x : PiLp 2 fun _ : ι ↦ E) :
    jointGrad g x = WithLp.toLp 2 fun i ↦ g i (x i) := (rfl)

theorem jointGrad_apply {ι E : Type*} (g : ι → E → E)
    (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    jointGrad g x i = g i (x i) := (rfl)

@[simp]
theorem agentMeanVec_jointGrad_const {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ι → E → E) (x : E) :
    agentMeanVec (jointGrad g (WithLp.toLp 2 fun _ : ι ↦ x)) = aggAvgGrad g x := (rfl)

theorem convexOn_aggSumObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ}
    (hf : IsSmoothConvexCoercive f g L) : ConvexOn ℝ Set.univ (aggSumObj f) := by
  classical
  have hmem : ∀ s : Finset ι, ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const 0 convex_univ
    | @insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; simp [Finset.sum_insert ha]
      rw [hfun]
      exact (hf a).1.add ih
  have heq : aggSumObj f = fun x ↦ ∑ i : ι, f i x := by ext x; rw [aggSumObj_def]
  rw [heq]
  exact hmem Finset.univ

theorem convexOn_aggAvgObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ}
    (hf : IsSmoothConvexCoercive f g L) : ConvexOn ℝ Set.univ (aggAvgObj f) := by
  have heq : aggAvgObj f = (Fintype.card ι : ℝ)⁻¹ • aggSumObj f := by
    ext x; simp [aggAvgObj_def, aggSumObj_def, smul_eq_mul]
  rw [heq]
  exact (convexOn_aggSumObj hf).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem convexOn_jointObj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) :
    ConvexOn ℝ Set.univ (jointObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [jointObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma exists_lowerBound_of_convex_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {L : ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcoerc : Filter.Tendsto f (Bornology.cobounded E) Filter.atTop)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) : ∃ c : ℝ, ∀ x : E, c ≤ f x := by
  rw [Filter.tendsto_atTop] at hcoerc
  obtain ⟨s, hs, hle⟩ := (hcoerc (f 0)).exists_mem
  have hbd : Bornology.IsBounded sᶜ :=
    Bornology.isCobounded_compl_iff.mp (by simpa using Bornology.isCobounded_def.mpr hs)
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  refine ⟨f 0 - ‖g 0‖ * max R 0, fun x ↦ ?_⟩
  by_cases hxs : x ∈ s
  · have := hle x hxs
    linarith [mul_nonneg (norm_nonneg (g 0)) hR0]
  · have hxball : x ∈ Metric.closedBall (0 : E) R := hR hxs
    rw [Metric.mem_closedBall, dist_zero_right] at hxball
    have htan := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) x
    rw [sub_zero] at htan
    have hcs : -⟪g 0, x⟫_ℝ ≤ ‖g 0‖ * ‖x‖ := by
      have h := (abs_le.mp (abs_real_inner_le_norm (g 0) x)).1
      linarith
    have hnorm : ‖g 0‖ * ‖x‖ ≤ ‖g 0‖ * max R 0 :=
      mul_le_mul_of_nonneg_left (hxball.trans (le_max_left R 0)) (norm_nonneg _)
    linarith

theorem tendsto_aggSumObj_cobounded {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) :
    Filter.Tendsto (aggSumObj f) (Bornology.cobounded E) Filter.atTop := by
  classical
  choose c hc using fun i ↦
    exists_lowerBound_of_convex_coercive (hf i).1 (hf i).2.1 (hf i).2.2.2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hge : ∀ x : E, f i₀ x + ∑ i ∈ Finset.univ.erase i₀, c i ≤ aggSumObj f x := by
    intro x
    rw [aggSumObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hc i x)
  have hshift : Filter.Tendsto (fun x ↦ f i₀ x + ∑ i ∈ Finset.univ.erase i₀, c i)
      (Bornology.cobounded E) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have := (Filter.tendsto_atTop.mp (hf i₀).2.1) (M - ∑ i ∈ Finset.univ.erase i₀, c i)
    exact this.mono fun x hx ↦ by linarith
  exact Filter.tendsto_atTop_mono hge hshift

/-- Coercivity of the normalized aggregate objective `aggAvgObj f` when `ι` is nonempty. -/
theorem tendsto_aggAvgObj_cobounded {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) :
    Filter.Tendsto (aggAvgObj f) (Bornology.cobounded E) Filter.atTop := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have heq : aggAvgObj f = fun x ↦ (Fintype.card ι : ℝ)⁻¹ * aggSumObj f x := by
    ext x; simp [aggAvgObj_def, aggSumObj_def]
  rw [heq]
  exact (tendsto_aggSumObj_cobounded hf).const_mul_atTop hpos

theorem hasLipschitzGrad_aggSumObj {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) :
    TauCeti.HasLipschitzGrad ((Fintype.card ι : ℝ) * Lmax)
      (aggSumObj f) (fun x ↦ ∑ i : ι, g i x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hLmax, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hf i).2.2.2.hasFDerivAt x
    have heq : aggSumObj f = ∑ i ∈ Finset.univ, f i := by ext z; simp [aggSumObj_def]
    rw [heq]
    simpa only [map_sum] using hsum
  · calc ‖(∑ i : ι, g i x) - (∑ i : ι, g i y)‖
        = ‖∑ i : ι, (g i x - g i y)‖ := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i : ι, ‖g i x - g i y‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, L i * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ (hf i).2.2.2.lipschitz x y
      _ ≤ ∑ _i : ι, Lmax * ‖x - y‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)
      _ = (Fintype.card ι : ℝ) * Lmax * ‖x - y‖ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- `Lmax`-smoothness of the normalized aggregate objective `aggAvgObj f` whenever `L i ≤ Lmax`. -/
theorem hasLipschitzGrad_aggAvgObj {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) :
    TauCeti.HasLipschitzGrad Lmax (aggAvgObj f) (aggAvgGrad g) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum := hasLipschitzGrad_aggSumObj hf hLmax hL
  rw [TauCeti.hasLipschitzGrad_iff] at hsum ⊢
  refine ⟨hLmax, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (hsum.2.1 x).const_smul (Fintype.card ι : ℝ)⁻¹
    have heq : aggAvgObj f = (Fintype.card ι : ℝ)⁻¹ • aggSumObj f := by
      ext z; simp [aggAvgObj_def, aggSumObj_def, smul_eq_mul]
    rw [heq]
    simpa only [aggAvgGrad_def, smul_apply, map_smul] using hd
  · rw [aggAvgGrad_def, aggAvgGrad_def, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, g i x - ∑ i : ι, g i y‖
        ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * Lmax * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hsum.2.2 x y) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = Lmax * ‖x - y‖ := by field_simp [hcard]

/-- `Lmax`-smoothness of the separable joint objective `jointObj f` on `PiLp 2`. -/
theorem hasLipschitzGrad_jointObj {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {g : ι → E → E} {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L)
    {Lmax : ℝ} (hLmax : 0 ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) :
    TauCeti.HasLipschitzGrad Lmax (jointObj f) (jointGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hLmax, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcoord : ∀ i : ι, HasFDerivAt (fun z : PiLp 2 fun _ : ι ↦ E ↦ f i (z i))
        ((innerSL ℝ (g i (x i))).comp (PiLp.proj 2 (fun _ : ι ↦ E) i)) x := fun i ↦
      ((hf i).2.2.2.hasFDerivAt (x i)).comp x (PiLp.proj 2 _ i).hasFDerivAt
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hcoord i
    have heq : jointObj f = ∑ i ∈ Finset.univ, fun z : PiLp 2 fun _ : ι ↦ E ↦ f i (z i) := by
      ext z; simp [jointObj_def]
    rw [heq]
    convert hsum using 1
    ext v
    simp [PiLp.inner_apply, jointGrad_apply]
  · have hsq : ‖jointGrad g x - jointGrad g y‖ ^ 2 ≤ (Lmax * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, jointGrad_apply]
      have hli : ‖g i (x i) - g i (y i)‖ ≤ Lmax * ‖x i - y i‖ :=
        ((hf i).2.2.2.lipschitz (x i) (y i)).trans
          (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hli 2
    nlinarith [norm_nonneg (jointGrad g x - jointGrad g y), mul_nonneg hLmax (norm_nonneg (x - y))]

/-- Any continuous coercive function on a nonempty closed subset of a finite-dimensional real
normed space attains its global minimum on that subset. -/
theorem exists_isMinOn_of_continuous_coercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E} (hSne : S.Nonempty) (hSclosed : IsClosed S)
    (hfcont : Continuous f) (hfcoerc : Filter.Tendsto f (Bornology.cobounded E) Filter.atTop) :
    ∃ xStar ∈ S, IsMinOn f S xStar := by
  obtain ⟨x₀, hx₀⟩ := hSne
  rw [Filter.tendsto_atTop] at hfcoerc
  obtain ⟨s, hs, hle⟩ := (hfcoerc (f x₀)).exists_mem
  have hbd : Bornology.IsBounded sᶜ :=
    Bornology.isCobounded_compl_iff.mp (by simpa using Bornology.isCobounded_def.mpr hs)
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
  let K : Set E := S ∩ Metric.closedBall (0 : E) (max R ‖x₀‖)
  have hKcomp : IsCompact K := (isCompact_closedBall (0 : E) (max R ‖x₀‖)).inter_left hSclosed
  have hx₀K : x₀ ∈ K := ⟨hx₀, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right _ _⟩
  obtain ⟨xStar, hxStarK, hmin⟩ := hKcomp.exists_isMinOn ⟨x₀, hx₀K⟩ hfcont.continuousOn
  refine ⟨xStar, hxStarK.1, fun y hy ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hmin hyK
  · have hys : y ∈ s := by
      by_contra hnys
      have hyball := hR hnys
      rw [Metric.mem_closedBall, dist_zero_right] at hyball
      exact hyK ⟨hy, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hyball.trans (le_max_left _ _)⟩
    exact (hmin hx₀K).trans (hle y hys)

end MultiAgentObjective

/-! ### 4. Inverse-Hessian Spectral Bounds and DQN Recurrence -/

section QuasiNewtonAndDQN

/-- Uniform positive-definite spectral bounds `μ ‖u‖² ≤ ⟪u, C u⟫ ≤ γ ‖u‖²` on symmetric `C`. -/
def HasSpectralBounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℝ) (μ γ : ℝ) : Prop :=
  C.IsSymm ∧ 0 < μ ∧ μ ≤ γ ∧ ∀ u : EuclideanSpace ℝ κ,
    μ * ‖u‖ ^ 2 ≤ ⟪u, C.toEuclideanLin u⟫_ℝ ∧ ⟪u, C.toEuclideanLin u⟫_ℝ ≤ γ * ‖u‖ ^ 2

theorem hasSpectralBounds_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℝ) (μ γ : ℝ) :
    HasSpectralBounds C μ γ = (C.IsSymm ∧ 0 < μ ∧ μ ≤ γ ∧ ∀ u : EuclideanSpace ℝ κ,
      μ * ‖u‖ ^ 2 ≤ ⟪u, C.toEuclideanLin u⟫_ℝ ∧ ⟪u, C.toEuclideanLin u⟫_ℝ ≤ γ * ‖u‖ ^ 2) := (rfl)

theorem hasSpectralBounds_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ κ ℝ) (μ γ : ℝ) :
    HasSpectralBounds C μ γ ↔ C.IsSymm ∧ 0 < μ ∧ μ ≤ γ ∧ ∀ u : EuclideanSpace ℝ κ,
      μ * ‖u‖ ^ 2 ≤ ⟪u, C.toEuclideanLin u⟫_ℝ ∧ ⟪u, C.toEuclideanLin u⟫_ℝ ≤ γ * ‖u‖ ^ 2 := (Iff.rfl)

/-- Joint iterate recurrence of the unconstrained Distributed Quasi-Newton (DQN) method. -/
def IsDQNSequence {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v z d : ℕ → AgentState ι κ) (C : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) : Prop :=
  v 0 = jointGrad g (x 0) ∧
  z 0 = kronIdMap W (d 0) ∧
  (∀ k i, d k i = -(C k i).toEuclideanLin (v k i)) ∧
  (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (z k))) ∧
  (∀ k, v (k + 1) = kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k))) ∧
  (∀ k, z (k + 1) = kronIdMap W (d (k + 1)))

theorem isDQNSequence_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v z d : ℕ → AgentState ι κ) (C : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsDQNSequence W g x v z d C α =
      (v 0 = jointGrad g (x 0) ∧
      z 0 = kronIdMap W (d 0) ∧
      (∀ k i, d k i = -(C k i).toEuclideanLin (v k i)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (z k))) ∧
      (∀ k, v (k + 1) = kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k))) ∧
      (∀ k, z (k + 1) = kronIdMap W (d (k + 1)))) := (rfl)

theorem isDQNSequence_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v z d : ℕ → AgentState ι κ) (C : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsDQNSequence W g x v z d C α ↔
      (v 0 = jointGrad g (x 0) ∧
      z 0 = kronIdMap W (d 0) ∧
      (∀ k i, d k i = -(C k i).toEuclideanLin (v k i)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (z k))) ∧
      (∀ k, v (k + 1) = kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k))) ∧
      (∀ k, z (k + 1) = kronIdMap W (d (k + 1)))) := (Iff.rfl)

/-- Mean scalar step-size `(1 / |ι|) ∑ i, α i` across agents at a given step. -/
noncomputable def meanStepSize {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i

theorem meanStepSize_def {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    meanStepSize α = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, α i := (rfl)

@[simp]
theorem meanStepSize_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    meanStepSize (fun _ : ι ↦ c) = c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanStepSize_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Uniform step-size upper bound `α_max` and heterogenous step-size ratio `r_α` for a
step-size schedule `α : ℕ → ι → ℝ`. -/
def IsBoundedStepSchedule {ι : Type*} [Fintype ι]
    (α : ℕ → ι → ℝ) (αmax rα : ℝ) : Prop :=
  0 < αmax ∧ 0 ≤ rα ∧
  (∀ k i, 0 < α k i ∧ α k i ≤ αmax) ∧
  (∀ k, αmax ≤ rα * meanStepSize (α k))

theorem isBoundedStepSchedule_def {ι : Type*} [Fintype ι]
    (α : ℕ → ι → ℝ) (αmax rα : ℝ) :
    IsBoundedStepSchedule α αmax rα = (0 < αmax ∧ 0 ≤ rα ∧
      (∀ k i, 0 < α k i ∧ α k i ≤ αmax) ∧
      (∀ k, αmax ≤ rα * meanStepSize (α k))) := (rfl)

theorem isBoundedStepSchedule_iff {ι : Type*} [Fintype ι]
    (α : ℕ → ι → ℝ) (αmax rα : ℝ) :
    IsBoundedStepSchedule α αmax rα ↔ 0 < αmax ∧ 0 ≤ rα ∧
      (∀ k i, 0 < α k i ∧ α k i ≤ αmax) ∧
      (∀ k, αmax ≤ rα * meanStepSize (α k)) := (Iff.rfl)

end QuasiNewtonAndDQN

/-! ### 5. Constrained KKT Formulation and EC-DQN Recurrence -/

section ConstrainedEC_DQN

/-- Lagrangian `L(x, β) = ∑ i, f i x + ⟪β, A x - b⟫` for equality-constrained distributed
optimization (`eq:lagrangian`). -/
noncomputable def constrainedLagrangian {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ)
    (b β : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) : ℝ :=
  aggSumObj f x + ⟪β, A.toEuclideanLin x - b⟫_ℝ

theorem constrainedLagrangian_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (f : ι → EuclideanSpace ℝ κ → ℝ) (A : Matrix μ κ ℝ)
    (b β : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) :
    constrainedLagrangian f A b β x = aggSumObj f x + ⟪β, A.toEuclideanLin x - b⟫_ℝ := (rfl)

/-- KKT residual pair `(∑ i, g i x + Aᵀ β, A x - b)` (`eq:root_finding_problem`). -/
noncomputable def kktResidual {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    EuclideanSpace ℝ κ × EuclideanSpace ℝ μ :=
  ((∑ i : ι, g i x) + Aᵀ.toEuclideanLin β, A.toEuclideanLin x - b)

theorem kktResidual_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    kktResidual g A b x β =
      ((∑ i : ι, g i x) + Aᵀ.toEuclideanLin β, A.toEuclideanLin x - b) := (rfl)

/-- First-order KKT optimality conditions for the equality-constrained problem
`eq:global_prob_cons` (`eq:KKT_stationarity` and `eq:KKT_primal_feasibility`). -/
def IsConstrainedKKT {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) : Prop :=
  (∑ i : ι, g i x) + Aᵀ.toEuclideanLin β = 0 ∧ A.toEuclideanLin x = b

theorem isConstrainedKKT_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsConstrainedKKT g A b x β =
      ((∑ i : ι, g i x) + Aᵀ.toEuclideanLin β = 0 ∧ A.toEuclideanLin x = b) := (rfl)

theorem isConstrainedKKT_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsConstrainedKKT g A b x β ↔
      (∑ i : ι, g i x) + Aᵀ.toEuclideanLin β = 0 ∧ A.toEuclideanLin x = b := (Iff.rfl)

theorem isConstrainedKKT_iff_kktResidual_eq_zero {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A : Matrix μ κ ℝ)
    (b : EuclideanSpace ℝ μ) (x : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsConstrainedKKT g A b x β ↔ kktResidual g A b x β = 0 := by
  rw [isConstrainedKKT_iff, kktResidual_def, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    sub_eq_zero]

/-- Local KKT saddle-point system solved by agent `i` at iteration `k` in EC-DQN
(`eq:dis_newton_update_direction`):
`B Δx + Aᵀ β = -v` and `A Δx = -(A x - b)`. -/
def IsLocalKKTStep {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v Δx : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) : Prop :=
  B.toEuclideanLin Δx + Aᵀ.toEuclideanLin β = -v ∧
  A.toEuclideanLin Δx = -(A.toEuclideanLin x - b)

theorem isLocalKKTStep_def {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v Δx : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsLocalKKTStep B A b x v Δx β =
      (B.toEuclideanLin Δx + Aᵀ.toEuclideanLin β = -v ∧
      A.toEuclideanLin Δx = -(A.toEuclideanLin x - b)) := (rfl)

theorem isLocalKKTStep_iff {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (B : Matrix κ κ ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (x v Δx : EuclideanSpace ℝ κ) (β : EuclideanSpace ℝ μ) :
    IsLocalKKTStep B A b x v Δx β ↔
      B.toEuclideanLin Δx + Aᵀ.toEuclideanLin β = -v ∧
      A.toEuclideanLin Δx = -(A.toEuclideanLin x - b) := (Iff.rfl)

/-- Joint iterate recurrence of the Equality-Constrained Distributed Quasi-Newton (EC-DQN)
method (`eq:dis_newton_update_direction`–`eq:local_x_update`, `alg:distributed_algorithm_cons`). -/
def IsECDQNSequence {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx d : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) : Prop :=
  v 0 = jointGrad g (x 0) ∧
  (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
  (∀ k, d k = kronIdMap W (dx k)) ∧
  (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (d k))) ∧
  (∀ k, v (k + 1) = kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))

theorem isECDQNSequence_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx d : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNSequence W A b g x v dx d β B α =
      (v 0 = jointGrad g (x 0) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k, d k = kronIdMap W (dx k)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (d k))) ∧
      (∀ k, v (k + 1) =
        kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))) := (rfl)

theorem isECDQNSequence_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    (W : Matrix ι ι ℝ) (A : Matrix μ κ ℝ) (b : EuclideanSpace ℝ μ)
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x v dx d : ℕ → AgentState ι κ) (β : ℕ → ι → EuclideanSpace ℝ μ)
    (B : ℕ → ι → Matrix κ κ ℝ) (α : ℕ → ι → ℝ) :
    IsECDQNSequence W A b g x v dx d β B α ↔
      (v 0 = jointGrad g (x 0) ∧
      (∀ k i, IsLocalKKTStep (B k i) A b (x k i) (v k i) (dx k i) (β (k + 1) i)) ∧
      (∀ k, d k = kronIdMap W (dx k)) ∧
      (∀ k, x (k + 1) = kronIdMap W (x k + scaleAgents (α k) (d k))) ∧
      (∀ k, v (k + 1) =
        kronIdMap W (v k + jointGrad g (x (k + 1)) - jointGrad g (x k)))) := (Iff.rfl)

end ConstrainedEC_DQN

end

end Papers.arxiv_2402_06778
