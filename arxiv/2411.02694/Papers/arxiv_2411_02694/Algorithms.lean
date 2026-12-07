module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v2),
   https://arxiv.org/abs/2411.02694v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.TimeOnlyStationary
public import Papers.arxiv_2411_02694.KernelRegularization
public import Papers.arxiv_2411_02694.NetworkEstimation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Batch-Based Training Algorithms for Time-Only and Network Point Processes

This module formalizes the stochastic batch-based training algorithms, empirical baseline
initialization, exact log-likelihood baseline derivatives, one-dimensional and Gauss–Seidel
baseline elimination equations, concrete trajectory barrier and kernel smoothness regularizers,
and end-of-training middle-chunk SVD low-rank kernel truncation for both the time-only and
on-network models from Section 6 and Appendix D.1 of Cheng, Gong, and Xie,
*"Point processes with event time uncertainty"* (`arXiv:2411.02694v2`).

## Main declarations

* **Time-only baseline initialization and exact `μ`-elimination**:
  `timeOnlyInitMu`, `timeOnlyInitMu_nonneg`, `timeOnlyInitMu_pos`, `timeOnlyInitMu_le_inv_h`,
  `timeOnlyLogLikelihoodMuDeriv`, `hasDerivAt_timeOnlyTrajLogLikelihood_mu`,
  `sum_timeOnlyLogLikelihoodMuDeriv_eq_elimMuResidual`.
* **Time-only barrier, smoothness penalty, and stochastic batch training**:
  `timeOnlyTrajBarrier`, `timeOnlyTrajBarrierGrad`, `hasGradientAt_timeOnlyTrajQuadBarrier`,
  `hasGradientAt_timeOnlyTrajLogBarrier`, `psiMatrixLinearMap`, `timeOnlySmoothnessPenalty`,
  `timeOnlySmoothnessGrad`, `hasGradientAt_timeOnlySmoothnessPenalty`, `timeOnlyHasViolation`,
  `min_timeOnlyParamIntensity_lt_iff`, `timeOnlyBatchDirection`,
  `timeOnlyBatchDirection_vi_of_no_violation`, `timeOnlyBatchDirection_gd_of_no_violation`,
  `hasGradientAt_timeOnlyBatchDirection_gd_of_no_violation`, `convexBaselineUpdate_one_tenth`,
  `timeOnlyBatchStep`, `timeOnlyBatchStep_mu_mem_Icc`, `timeOnlyEpochStep`,
  `timeOnlySVDTruncate`, `rank_submatrixSVDTruncate_psiMatrixOfParam_le`,
  `timeOnlySVDTruncate_stationaryEmbed_middleChunk`, `timeOnlyTrain`.
* **Network baseline initialization, Gauss–Seidel decoupling, and stochastic batch training**:
  `networkInitMu`, `networkInitMu_nonneg`, `networkInitMu_pos`,
  `networkLogLikelihoodMuDeriv`, `hasDerivAt_networkTrajectoryLogLikelihood_mu`,
  `sum_networkLogLikelihoodMuDeriv_eq_gaussSeidelResidual`,
  `networkGaussSeidel_fixedPoint_iff_batchMuStationary`, `networkTrajBarrier`,
  `networkTrajBarrierGrad`, `networkTrajBarrier_eq_double_sum`,
  `hasGradientAt_networkTrajQuadBarrier`, `networkPairPsiLinearMap`,
  `networkSmoothnessPenalty`, `networkSmoothnessGrad`, `hasGradientAt_networkSmoothnessPenalty`,
  `networkHasViolation`, `min_networkParamIntensity_lt_iff`, `networkBatchDirection`,
  `networkBatchDirection_vi_of_no_violation`, `networkBatchDirection_gd_of_no_violation`,
  `hasGradientAt_networkBatchDirection_gd_of_no_violation`, `networkBatchStep`,
  `networkEpochStep`, `tensorOfConcatPsi`, `tensorOfConcatPsi_networkConcatPsi`,
  `networkTruncatedConcatPsi`, `rank_networkTruncatedConcatPsi_le`, `networkSVDTruncate`,
  `networkSVDTruncate_stationary_middleChunk`, `networkTrain`, `exists_algorithms_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex` (Section 6.1, Section 6.2, and
Appendix D.1):
* Section 6.1, `\label{eq:eqn-elim-mu-timeonly}`: `timeOnlyInitMu`,
  `timeOnlyLogLikelihoodMuDeriv`, `hasDerivAt_timeOnlyTrajLogLikelihood_mu`,
  `sum_timeOnlyLogLikelihoodMuDeriv_eq_elimMuResidual`.
* Section 6.1,
  `\label{algorithm:train-time-only}`: `timeOnlyTrajBarrier`, `timeOnlyTrajBarrierGrad`,
  `hasGradientAt_timeOnlyTrajQuadBarrier`, `hasGradientAt_timeOnlyTrajLogBarrier`,
  `psiMatrixLinearMap`, `timeOnlySmoothnessPenalty`, `timeOnlySmoothnessGrad`,
  `hasGradientAt_timeOnlySmoothnessPenalty`, `timeOnlyHasViolation`,
  `min_timeOnlyParamIntensity_lt_iff`, `timeOnlyBatchDirection`, `timeOnlyBatchStep`,
  `timeOnlyEpochStep`, `timeOnlySVDTruncate`, `timeOnlySVDTruncate_stationaryEmbed_middleChunk`,
  `timeOnlyTrain`.
* Section 6.2 & Appendix D.1, `\label{apdx:algorithm:train-graph}`:
  `networkInitMu`, `networkLogLikelihoodMuDeriv`,
  `hasDerivAt_networkTrajectoryLogLikelihood_mu`,
  `sum_networkLogLikelihoodMuDeriv_eq_gaussSeidelResidual`,
  `networkGaussSeidel_fixedPoint_iff_batchMuStationary`, `networkTrajBarrier`,
  `networkTrajBarrierGrad`, `networkPairPsiLinearMap`, `networkSmoothnessPenalty`,
  `networkSmoothnessGrad`, `hasGradientAt_networkSmoothnessPenalty`, `networkHasViolation`,
  `min_networkParamIntensity_lt_iff`, `networkBatchDirection`, `networkBatchStep`,
  `networkEpochStep`, `tensorOfConcatPsi`, `networkTruncatedConcatPsi`, `networkSVDTruncate`,
  `networkSVDTruncate_stationary_middleChunk`, `networkTrain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open Filter
open scoped Topology Matrix

/-! ### 1. Time-Only Baseline Initialization and Exact `μ`-Elimination -/

section TimeOnlyBaselineElimination

/-- Empirical event-rate baseline initialization `(∑ m, ∑ t, y_t^{(m)}) / (M * N * h)` averaged
across `M` trajectories and `N` horizon steps of length `h`. -/
noncomputable def timeOnlyInitMu {N N' M : ℕ} (h : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) : ℝ :=
  (∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t))) / (((M * N : ℕ) : ℝ) * h)

theorem timeOnlyInitMu_def {N N' M : ℕ} (h : ℝ) (ys : Fin M → Fin (N' + N) → Bool) :
    timeOnlyInitMu h ys =
      (∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t))) / (((M * N : ℕ) : ℝ) * h) := by
  unfold timeOnlyInitMu; rfl

/-- Nonnegativity of `timeOnlyInitMu` for `0 ≤ h`. -/
theorem timeOnlyInitMu_nonneg {N N' M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (ys : Fin M → Fin (N' + N) → Bool) : 0 ≤ timeOnlyInitMu h ys := by
  rw [timeOnlyInitMu_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
    (by positivity)

/-- Strict positivity of `timeOnlyInitMu` when `0 < h` and at least one trajectory exhibits an
event on the observed horizon. -/
theorem timeOnlyInitMu_pos {N N' M : ℕ} {h : ℝ} (hh : 0 < h)
    {ys : Fin M → Fin (N' + N) → Bool} (hex : ∃ m t, ys m (horizonIdx t) = true) :
    0 < timeOnlyInitMu h ys := by
  obtain ⟨m₀, t₀, hm₀⟩ := hex
  have hMN : 0 < M * N := Nat.mul_pos m₀.pos t₀.pos
  have hden : 0 < ((M * N : ℕ) : ℝ) * h := mul_pos (Nat.cast_pos.mpr hMN) hh
  have ht₀ : (1 : ℝ) ≤ ∑ t : Fin N, boolToReal (ys m₀ (horizonIdx t)) := by
    have h1 : (1 : ℝ) = boolToReal (ys m₀ (horizonIdx t₀)) := by simp [hm₀]
    rw [h1]
    exact Finset.single_le_sum (f := fun t : Fin N ↦ boolToReal (ys m₀ (horizonIdx t)))
      (fun _ _ ↦ boolToReal_nonneg _) (Finset.mem_univ t₀)
  have hm_sum : ∑ t : Fin N, boolToReal (ys m₀ (horizonIdx t)) ≤
      ∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t)) :=
    Finset.single_le_sum (f := fun m : Fin M ↦ ∑ t : Fin N, boolToReal (ys m (horizonIdx t)))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ boolToReal_nonneg _)
      (Finset.mem_univ m₀)
  rw [timeOnlyInitMu_def]
  exact div_pos (lt_of_lt_of_le zero_lt_one (ht₀.trans hm_sum)) hden

/-- Since binary step indicators never exceed `1`, `timeOnlyInitMu h ys ≤ 1 / h` whenever
`0 < M`, `0 < N`, and `0 < h`. -/
theorem timeOnlyInitMu_le_inv_h {N N' M : ℕ} (hM : 0 < M) (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (ys : Fin M → Fin (N' + N) → Bool) : timeOnlyInitMu h ys ≤ 1 / h := by
  have hMN_ne : ((M * N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hM hN).ne'
  have hnum : (∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t))) ≤
      ((M * N : ℕ) : ℝ) := by
    have h1 : (∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t))) ≤
        ∑ _m : Fin M, ∑ _t : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ boolToReal_le_one _
    simpa [Nat.cast_mul] using h1
  rw [timeOnlyInitMu_def]
  calc (∑ m : Fin M, ∑ t : Fin N, boolToReal (ys m (horizonIdx t))) / (((M * N : ℕ) : ℝ) * h)
      ≤ ((M * N : ℕ) : ℝ) / (((M * N : ℕ) : ℝ) * h) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / h := by field_simp [hMN_ne, hh.ne']

/-- Exact partial derivative `∂_μ ℓ(μ, z) = ∑ t, h * (y_t / (1 - exp(-h * Λ_t(μ, z))) - 1)` of the
single-trajectory time-only log-likelihood with respect to the scalar baseline `μ`. -/
noncomputable def timeOnlyLogLikelihoodMuDeriv {N N' : ℕ} (h μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  ∑ t : Fin N,
    h * (boolToReal (y (horizonIdx t)) /
      (1 - Real.exp (-h * timeOnlyParamIntensity μ y z t)) - 1)

theorem timeOnlyLogLikelihoodMuDeriv_def {N N' : ℕ} (h μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyLogLikelihoodMuDeriv h μ y z =
      ∑ t : Fin N,
        h * (boolToReal (y (horizonIdx t)) /
          (1 - Real.exp (-h * timeOnlyParamIntensity μ y z t)) - 1) := by
  unfold timeOnlyLogLikelihoodMuDeriv; rfl

/-- Differentiating `μ' ↦ timeOnlyTrajLogLikelihood h μ' y z` at `μ` yields
`timeOnlyLogLikelihoodMuDeriv h μ y z` whenever `0 < h` and all horizon intensities are positive. -/
theorem hasDerivAt_timeOnlyTrajLogLikelihood_mu {N N' : ℕ} {h : ℝ} (hh : 0 < h) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hpos : ∀ t : Fin N, 0 < timeOnlyParamIntensity μ y z t) :
    HasDerivAt (fun μ' ↦ timeOnlyTrajLogLikelihood h μ' y z)
      (timeOnlyLogLikelihoodMuDeriv h μ y z) μ := by
  have hfn : (fun μ' ↦ timeOnlyTrajLogLikelihood h μ' y z) =
      fun μ' ↦ ∑ t : Fin N,
        (-(1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ' y z t +
          boolToReal (y (horizonIdx t)) *
            Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ' y z t))) :=
    funext fun μ' ↦ timeOnlyTrajLogLikelihood_def h μ' y z
  rw [hfn, timeOnlyLogLikelihoodMuDeriv_def]
  refine HasDerivAt.fun_sum fun t _ ↦ ?_
  have hΛ : HasDerivAt (fun μ' ↦ timeOnlyParamIntensity μ' y z t) 1 μ := by
    have heq : (fun μ' ↦ timeOnlyParamIntensity μ' y z t) =
        fun μ' ↦ μ' + inner ℝ (timeOnlyEta t y) z :=
      funext fun μ' ↦ timeOnlyParamIntensity_def μ' y z t
    rw [heq]
    exact (hasDerivAt_id μ).add_const _
  have hexp_lt : Real.exp (-h * timeOnlyParamIntensity μ y z t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [hpos t])
  have hden_ne : 1 - Real.exp (-h * timeOnlyParamIntensity μ y z t) ≠ 0 := by linarith
  have h1exp : HasDerivAt (fun μ' ↦ 1 - Real.exp (-h * timeOnlyParamIntensity μ' y z t))
      (h * Real.exp (-h * timeOnlyParamIntensity μ y z t)) μ :=
    ((hasDerivAt_const μ (1 : ℝ)).sub (hΛ.const_mul (-h)).exp).congr_deriv (by ring)
  have hterm1 : HasDerivAt
      (fun μ' ↦ -(1 - boolToReal (y (horizonIdx t))) * h * timeOnlyParamIntensity μ' y z t)
      (-(1 - boolToReal (y (horizonIdx t))) * h * 1) μ :=
    hΛ.const_mul (-(1 - boolToReal (y (horizonIdx t))) * h)
  have hterm2 : HasDerivAt
      (fun μ' ↦ boolToReal (y (horizonIdx t)) *
        Real.log (1 - Real.exp (-h * timeOnlyParamIntensity μ' y z t)))
      (boolToReal (y (horizonIdx t)) *
        ((h * Real.exp (-h * timeOnlyParamIntensity μ y z t)) /
          (1 - Real.exp (-h * timeOnlyParamIntensity μ y z t)))) μ :=
    (h1exp.log hden_ne).const_mul (boolToReal (y (horizonIdx t)))
  refine (hterm1.add hterm2).congr_deriv ?_
  set E := Real.exp (-h * timeOnlyParamIntensity μ y z t)
  have hE_ne : 1 - E ≠ 0 := hden_ne
  field_simp [hE_ne]
  ring

/-- Summing `timeOnlyLogLikelihoodMuDeriv` across any finite batch of trajectories equals the
1D root-finding residual `timeOnlyElimMuResidual`. -/
theorem sum_timeOnlyLogLikelihoodMuDeriv_eq_elimMuResidual {α : Type*} [Fintype α]
    {N N' : ℕ} (h μ : ℝ) (batch : α → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    ∑ m : α, timeOnlyLogLikelihoodMuDeriv h μ (batch m) z =
      timeOnlyElimMuResidual h (fun m t ↦ boolToReal (batch m (horizonIdx t)))
        (fun m t ↦ inner ℝ (timeOnlyEta t (batch m)) z) μ := by
  rw [timeOnlyElimMuResidual_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [timeOnlyLogLikelihoodMuDeriv_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [timeOnlyParamIntensity_def]

end TimeOnlyBaselineElimination

/-! ### 2. Concrete Time-Only Barrier, Smoothness Penalty, and Stochastic Batch Training -/

section TimeOnlyTrainingAlgorithm

/-- Per-trajectory lower-bound barrier `B^{(m)}(μ, z)` penalizing time-only horizon steps where
`timeOnlyParamIntensity μ y z t < b`. -/
noncomputable def timeOnlyTrajBarrier {N N' : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  trajectoryBarrier b lb (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) z

theorem timeOnlyTrajBarrier_def {N N' : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyTrajBarrier b lb μ y z =
      trajectoryBarrier b lb (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) z := by
  unfold timeOnlyTrajBarrier; rfl

/-- Explicit horizon-sum expansion of `timeOnlyTrajBarrier` in terms of `timeOnlyParamIntensity`. -/
theorem timeOnlyTrajBarrier_eq_sum {N N' : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyTrajBarrier b lb μ y z =
      ∑ t : Fin N,
        if timeOnlyParamIntensity μ y z t < b then lb (timeOnlyParamIntensity μ y z t) else 0 := by
  rw [timeOnlyTrajBarrier_def, trajectoryBarrier_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← timeOnlyParamIntensity_def]

/-- Kernel-parameter gradient `∂_z B^{(m)}(μ, z)` of `timeOnlyTrajBarrier`. -/
noncomputable def timeOnlyTrajBarrierGrad {N N' : ℕ} (b : ℝ) (lb' : ℝ → ℝ) (μ : ℝ)
    (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  trajectoryBarrierGrad b lb' (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) z

theorem timeOnlyTrajBarrierGrad_def {N N' : ℕ} (b : ℝ) (lb' : ℝ → ℝ) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyTrajBarrierGrad b lb' μ y z =
      trajectoryBarrierGrad b lb' (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) z := by
  unfold timeOnlyTrajBarrierGrad; rfl

/-- Unconditional Euclidean gradient identity for the quadratic time-only trajectory barrier. -/
theorem hasGradientAt_timeOnlyTrajQuadBarrier {N N' : ℕ} (b μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    HasGradientAt (timeOnlyTrajBarrier b (quadBarrier b) μ y)
      (timeOnlyTrajBarrierGrad b (quadBarrierDeriv b) μ y z) z := by
  have hfn : timeOnlyTrajBarrier b (quadBarrier b) μ y =
      trajectoryBarrier b (quadBarrier b) (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) :=
    funext fun z' ↦ timeOnlyTrajBarrier_def b (quadBarrier b) μ y z'
  rw [hfn, timeOnlyTrajBarrierGrad_def]
  exact hasGradientAt_trajectoryQuadBarrier b (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) z

/-- Euclidean gradient identity for the logarithmic time-only trajectory barrier when `0 < b` and
all horizon intensities are positive and away from the threshold `b`. -/
theorem hasGradientAt_timeOnlyTrajLogBarrier {N N' : ℕ} {b : ℝ} (hb : 0 < b) (μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hpos : ∀ t : Fin N, 0 < timeOnlyParamIntensity μ y z t)
    (hne : ∀ t : Fin N, timeOnlyParamIntensity μ y z t ≠ b) :
    HasGradientAt (timeOnlyTrajBarrier b (logBarrier b) μ y)
      (timeOnlyTrajBarrierGrad b (logBarrierDeriv b) μ y z) z := by
  have hfn : timeOnlyTrajBarrier b (logBarrier b) μ y =
      trajectoryBarrier b (logBarrier b) (fun _ : Fin N ↦ μ) (fun t ↦ timeOnlyEta t y) :=
    funext fun z' ↦ timeOnlyTrajBarrier_def b (logBarrier b) μ y z'
  rw [hfn, timeOnlyTrajBarrierGrad_def]
  exact hasGradientAt_trajectoryBarrier_of_ne
    (fun t ↦ by simpa only [← timeOnlyParamIntensity_def] using hne t)
    (fun t _ ↦ hasDerivAt_logBarrier hb (by simpa only [← timeOnlyParamIntensity_def] using hpos t))

/-- Linear map wrapping `psiMatrixOfParam` from `EuclideanSpace ℝ (Fin N × Fin N')` into
`Matrix (Fin (N + N')) (Fin N') ℝ`. -/
noncomputable def psiMatrixLinearMap (N N' : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin N') →ₗ[ℝ] Matrix (Fin (N + N')) (Fin N') ℝ where
  toFun := psiMatrixOfParam
  map_add' z₁ z₂ := by
    ext r l
    simp only [psiMatrixOfParam_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    ext r l
    simp only [psiMatrixOfParam_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp]
theorem psiMatrixLinearMap_apply (N N' : ℕ) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    psiMatrixLinearMap N N' z = psiMatrixOfParam z := by
  unfold psiMatrixLinearMap; rfl

/-- Discrete temporal and lag smoothness regularizer `S(z)` on the time-only kernel vector `z`. -/
noncomputable def timeOnlySmoothnessPenalty {N N' : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ :=
  matrixSmoothnessPenalty h (psiMatrixOfParam z)

theorem timeOnlySmoothnessPenalty_def {N N' : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlySmoothnessPenalty h z = matrixSmoothnessPenalty h (psiMatrixOfParam z) := by
  unfold timeOnlySmoothnessPenalty; rfl

/-- Euclidean gradient `∂_z S(z)` of `timeOnlySmoothnessPenalty`. -/
noncomputable def timeOnlySmoothnessGrad {N N' : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  smoothnessPenaltyGrad h (psiMatrixLinearMap N N') z

theorem timeOnlySmoothnessGrad_def {N N' : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlySmoothnessGrad h z = smoothnessPenaltyGrad h (psiMatrixLinearMap N N') z := by
  unfold timeOnlySmoothnessGrad; rfl

/-- Exact Euclidean gradient of `timeOnlySmoothnessPenalty` at every `z`. -/
theorem hasGradientAt_timeOnlySmoothnessPenalty {N N' : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    HasGradientAt (timeOnlySmoothnessPenalty (N := N) (N' := N') h)
      (timeOnlySmoothnessGrad h z) z := by
  have hfn : timeOnlySmoothnessPenalty (N := N) (N' := N') h =
      fun z' ↦ matrixSmoothnessPenalty h (psiMatrixLinearMap N N' z') :=
    funext fun z' ↦ by rw [timeOnlySmoothnessPenalty_def, psiMatrixLinearMap_apply]
  rw [hfn, timeOnlySmoothnessGrad_def]
  exact hasGradientAt_smoothnessPenalty h (psiMatrixLinearMap N N') z

/-- Predicate characterizing batch membership in `Y_{B, 1}`, i.e., existence of a horizon step `t`
with `timeOnlyParamIntensity μ y z t < b`. -/
def timeOnlyHasViolation {N N' : ℕ} (b μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : Prop :=
  ∃ t : Fin N, timeOnlyParamIntensity μ y z t < b

@[simp]
theorem timeOnlyHasViolation_iff {N N' : ℕ} (b μ : ℝ) (y : Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyHasViolation b μ y z ↔ ∃ t : Fin N, timeOnlyParamIntensity μ y z t < b := by
  unfold timeOnlyHasViolation; rfl

/-- Finite-horizon decidability instance for `timeOnlyHasViolation`. -/
noncomputable instance instDecidableTimeOnlyHasViolation {N N' : ℕ} (b μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    Decidable (timeOnlyHasViolation b μ y z) :=
  decidable_of_iff (∃ t : Fin N, timeOnlyParamIntensity μ y z t < b)
    (timeOnlyHasViolation_iff b μ y z).symm

/-- On a nonempty horizon (`0 < N`), the minimum intensity `min_{t < N} Λ_t(μ, z)` falls strictly
below `b` if and only if `timeOnlyHasViolation b μ y z` holds. -/
theorem min_timeOnlyParamIntensity_lt_iff {N N' : ℕ} (hN : 0 < N) (b μ : ℝ)
    (y : Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (timeOnlyParamIntensity μ y z) < b ↔ timeOnlyHasViolation b μ y z := by
  rw [Finset.inf'_lt_iff, timeOnlyHasViolation_iff]
  simp

/-- Batch search direction `g_B` combining the VI (`useVI = true`) or GD (`useVI = false`) field on
non-violating trajectories `Y_{B, 2}` with the `δ_b`-weighted barrier gradient on violating
trajectories `Y_{B, 1}`. -/
noncomputable def timeOnlyBatchDirection {N N' M_B : ℕ} (useVI : Bool) (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : ℝ) (batch : Fin M_B → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  ((1 / (M_B : ℝ)) • ∑ m : Fin M_B,
      if timeOnlyHasViolation b μ (batch m) z then 0
      else (if useVI then timeOnlyVIField h μ (batch m) z
            else timeOnlyGDField h μ (batch m) z)) +
    δ_b • ∑ m : Fin M_B,
      if timeOnlyHasViolation b μ (batch m) z then
        timeOnlyTrajBarrierGrad b lb' μ (batch m) z
      else 0

theorem timeOnlyBatchDirection_def {N N' M_B : ℕ} (useVI : Bool) (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : ℝ) (batch : Fin M_B → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyBatchDirection useVI h b δ_b lb' μ batch z =
      ((1 / (M_B : ℝ)) • ∑ m : Fin M_B,
          if timeOnlyHasViolation b μ (batch m) z then 0
          else (if useVI then timeOnlyVIField h μ (batch m) z
                else timeOnlyGDField h μ (batch m) z)) +
        δ_b • ∑ m : Fin M_B,
          if timeOnlyHasViolation b μ (batch m) z then
            timeOnlyTrajBarrierGrad b lb' μ (batch m) z
          else 0 := by
  unfold timeOnlyBatchDirection; rfl

/-- When no trajectory in the batch violates the lower bound `b`, `timeOnlyBatchDirection` in VI
mode coincides with `timeOnlyAvgVIField`. -/
theorem timeOnlyBatchDirection_vi_of_no_violation {N N' M_B : ℕ} (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : ℝ) (batch : Fin M_B → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hno : ∀ (m : Fin M_B) (t : Fin N), b ≤ timeOnlyParamIntensity μ (batch m) z t) :
    timeOnlyBatchDirection true h b δ_b lb' μ batch z = timeOnlyAvgVIField h μ batch z := by
  have hnot : ∀ (m : Fin M_B) (t : Fin N), ¬ timeOnlyParamIntensity μ (batch m) z t < b :=
    fun m t ↦ not_lt_of_ge (hno m t)
  rw [timeOnlyBatchDirection_def, timeOnlyAvgVIField_def]
  simp [hnot]

/-- When no trajectory in the batch violates the lower bound `b`, `timeOnlyBatchDirection` in GD
mode equals the empirical average of `timeOnlyGDField`. -/
theorem timeOnlyBatchDirection_gd_of_no_violation {N N' M_B : ℕ} (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : ℝ) (batch : Fin M_B → Fin (N' + N) → Bool)
    (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hno : ∀ (m : Fin M_B) (t : Fin N), b ≤ timeOnlyParamIntensity μ (batch m) z t) :
    timeOnlyBatchDirection false h b δ_b lb' μ batch z =
      (1 / (M_B : ℝ)) • ∑ m : Fin M_B, timeOnlyGDField h μ (batch m) z := by
  have hnot : ∀ (m : Fin M_B) (t : Fin N), ¬ timeOnlyParamIntensity μ (batch m) z t < b :=
    fun m t ↦ not_lt_of_ge (hno m t)
  rw [timeOnlyBatchDirection_def]
  simp [hnot]

/-- Under `0 < h`, `0 < b`, and no lower-bound violations on `batch`, the GD batch direction is the
exact Euclidean gradient of `-timeOnlyAvgLogLikelihood h μ batch` at `z`. -/
theorem hasGradientAt_timeOnlyBatchDirection_gd_of_no_violation {N N' M_B : ℕ}
    {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (δ_b : ℝ) (lb' : ℝ → ℝ) (μ : ℝ)
    (batch : Fin M_B → Fin (N' + N) → Bool) (z : EuclideanSpace ℝ (Fin N × Fin N'))
    (hno : ∀ (m : Fin M_B) (t : Fin N), b ≤ timeOnlyParamIntensity μ (batch m) z t) :
    HasGradientAt (fun z' ↦ -timeOnlyAvgLogLikelihood h μ batch z')
      (timeOnlyBatchDirection false h b δ_b lb' μ batch z) z := by
  rw [timeOnlyBatchDirection_gd_of_no_violation h b δ_b lb' μ batch z hno]
  exact hasGradientAt_neg_timeOnlyAvgLogLikelihood hh μ batch z
    (fun m t ↦ lt_of_lt_of_le hb (hno m t))

/-- Specialization of `convexBaselineUpdate` at moving-average weight `1 / 10`
(`0.9 * μ + 0.1 * μ̃`). -/
theorem convexBaselineUpdate_one_tenth (μ μTilde : ℝ) :
    convexBaselineUpdate (1 / 10) μ μTilde = 0.9 * μ + 0.1 * μTilde := by
  rw [convexBaselineUpdate_def]
  ring

/-- Single mini-batch update step for the time-only training procedure: updates `z` along
`timeOnlyBatchDirection`, solves for `μTilde` by `K_bisect` bisection steps on
`timeOnlyElimMuResidual` over `[L_mu, R_mu]`, and updates `μ` via `0.9 * μ + 0.1 * μTilde`. -/
noncomputable def timeOnlyBatchStep {N N' M_B : ℕ} (useVI : Bool)
    (h b δ_b γ L_mu R_mu : ℝ) (K_bisect : ℕ) (lb' : ℝ → ℝ)
    (batch : Fin M_B → Fin (N' + N) → Bool) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ × EuclideanSpace ℝ (Fin N × Fin N') :=
  let z' := z - γ • timeOnlyBatchDirection useVI h b δ_b lb' μ batch z
  let μTilde := bisectionApprox
    (timeOnlyElimMuResidual h (fun m t ↦ boolToReal (batch m (horizonIdx t)))
      (fun m t ↦ inner ℝ (timeOnlyEta t (batch m)) z')) L_mu R_mu K_bisect
  (convexBaselineUpdate (1 / 10) μ μTilde, z')

theorem timeOnlyBatchStep_def {N N' M_B : ℕ} (useVI : Bool)
    (h b δ_b γ L_mu R_mu : ℝ) (K_bisect : ℕ) (lb' : ℝ → ℝ)
    (batch : Fin M_B → Fin (N' + N) → Bool) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' batch μ z =
      (let z' := z - γ • timeOnlyBatchDirection useVI h b δ_b lb' μ batch z
       let μTilde := bisectionApprox
         (timeOnlyElimMuResidual h (fun m t ↦ boolToReal (batch m (horizonIdx t)))
           (fun m t ↦ inner ℝ (timeOnlyEta t (batch m)) z')) L_mu R_mu K_bisect
       (convexBaselineUpdate (1 / 10) μ μTilde, z')) := by
  unfold timeOnlyBatchStep; rfl

/-- Interval preservation for the baseline update in `timeOnlyBatchStep`: whenever `μ ∈ [b_lo, B]`
and the batch bisection iterate `μTilde` lies in `[b_lo, B]`, the updated baseline stays in
`[b_lo, B]`. -/
theorem timeOnlyBatchStep_mu_mem_Icc {N N' M_B : ℕ} (useVI : Bool)
    (h b δ_b γ L_mu R_mu : ℝ) (K_bisect : ℕ) (lb' : ℝ → ℝ)
    (batch : Fin M_B → Fin (N' + N) → Bool) {b_lo B μ : ℝ}
    {z : EuclideanSpace ℝ (Fin N × Fin N')} (hμ : μ ∈ Set.Icc b_lo B)
    (hμTilde :
      bisectionApprox
        (timeOnlyElimMuResidual h (fun m t ↦ boolToReal (batch m (horizonIdx t)))
          (fun m t ↦ inner ℝ (timeOnlyEta t (batch m))
            (z - γ • timeOnlyBatchDirection useVI h b δ_b lb' μ batch z)))
        L_mu R_mu K_bisect ∈ Set.Icc b_lo B) :
    (timeOnlyBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' batch μ z).1 ∈ Set.Icc b_lo B := by
  rw [timeOnlyBatchStep_def]
  exact convexBaselineUpdate_mem_Icc ⟨by norm_num, by norm_num⟩ hμ hμTilde

/-- Single epoch of time-only stochastic batch training: folds `timeOnlyBatchStep` across all
`numBatches` mini-batches and applies the optional end-of-epoch smoothness gradient step with weight
`δ_s`. -/
noncomputable def timeOnlyEpochStep {N N' M_B : ℕ} (useVI : Bool)
    (h b δ_b δ_s γ L_mu R_mu : ℝ) (K_bisect numBatches : ℕ) (lb' : ℝ → ℝ)
    (batches : Fin numBatches → Fin M_B → Fin (N' + N) → Bool)
    (μ : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N')) : ℝ × EuclideanSpace ℝ (Fin N × Fin N') :=
  let res := Fin.foldl numBatches
    (fun acc j ↦ timeOnlyBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' (batches j) acc.1 acc.2)
    (μ, z)
  (res.1, res.2 - (γ * δ_s) • timeOnlySmoothnessGrad h res.2)

/-- Setting `δ_s = 0` disables the end-of-epoch smoothness step in `timeOnlyEpochStep`. -/
@[simp]
theorem timeOnlyEpochStep_zero_smoothness {N N' M_B : ℕ} (useVI : Bool)
    (h b δ_b γ L_mu R_mu : ℝ) (K_bisect numBatches : ℕ) (lb' : ℝ → ℝ)
    (batches : Fin numBatches → Fin M_B → Fin (N' + N) → Bool)
    (μ : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlyEpochStep useVI h b δ_b 0 γ L_mu R_mu K_bisect numBatches lb' batches μ z =
      Fin.foldl numBatches
        (fun acc j ↦
          timeOnlyBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' (batches j) acc.1 acc.2)
        (μ, z) := by
  simp [timeOnlyEpochStep]

/-- Post-training low-rank SVD truncation of the time-only kernel vector `z` via right-singular
projection from `middleChunkSubmatrix hN' hNN' (psiMatrixOfParam z)`. -/
noncomputable def timeOnlySVDTruncate {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  let Ψ := psiMatrixOfParam z
  let Ψ' := middleChunkSubmatrix hN' hNN' Ψ
  paramOfPsiMatrix (submatrixSVDTruncate Ψ (Matrix.canonicalThinSVD Ψ') τ_SVD)

theorem timeOnlySVDTruncate_def {N N' : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    timeOnlySVDTruncate hN' hNN' τ_SVD z =
      paramOfPsiMatrix
        (submatrixSVDTruncate (psiMatrixOfParam z)
          (Matrix.canonicalThinSVD (middleChunkSubmatrix hN' hNN' (psiMatrixOfParam z)))
          τ_SVD) := by
  unfold timeOnlySVDTruncate; rfl

/-- Low-rank guarantee for the truncated rearranged lag matrix in `timeOnlySVDTruncate`. -/
theorem rank_submatrixSVDTruncate_psiMatrixOfParam_le {N N' : ℕ} (hN' : 0 < N')
    (hNN' : N' ≤ N) (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N')) :
    (submatrixSVDTruncate (psiMatrixOfParam z)
      (Matrix.canonicalThinSVD (middleChunkSubmatrix hN' hNN' (psiMatrixOfParam z)))
      τ_SVD).rank ≤
      svdActiveRank
        (Matrix.canonicalThinSVD (middleChunkSubmatrix hN' hNN' (psiMatrixOfParam z))) τ_SVD :=
  rank_submatrixSVDTruncate_le _ _ _

/-- Exact stationary recovery on middle-chunk rows: for any time-invariant kernel `ψ`, threshold
`τ_SVD ≤ 0` or `τ_SVD < √(N - N' + 1) * ‖ψ‖`, and causal index `(t, l)` whose rearranged row
`r = (N' + t.1) - (l.1 + 1)` lies in the middle chunk, `timeOnlySVDTruncate` recovers `ψ l`. -/
theorem timeOnlySVDTruncate_stationaryEmbed_middleChunk {N N' : ℕ} (hN' : 0 < N')
    (hNN' : N' ≤ N) (ψ : EuclideanSpace ℝ (Fin N')) {τ_SVD : ℝ}
    (hτ : τ_SVD ≤ 0 ∨ τ_SVD < Real.sqrt ((N - N' + 1 : ℕ) : ℝ) * ‖ψ‖)
    (t : Fin N) (l : Fin N')
    (hr_lo : N' ≤ ((N' + t.1) - (l.1 + 1)) + 1)
    (hr_hi : (N' + t.1) - (l.1 + 1) < N) :
    timeOnlySVDTruncate hN' hNN' τ_SVD (stationaryEmbed ψ) (t, l) = ψ l := by
  have hsub : middleChunkSubmatrix hN' hNN' (psiMatrixOfParam (stationaryEmbed (N := N) ψ)) =
      (fullStationaryPsi N (fun j ↦ ψ j)).submatrix (middleChunkRow hN' hNN') id := by
    ext i j
    rw [middleChunkSubmatrix_apply, Matrix.submatrix_apply, id_eq]
    exact psiMatrixOfParam_stationaryEmbed_middleChunk ψ (middleChunkRow hN' hNN' i)
      (by rw [middleChunkRow_val]; omega) (by rw [middleChunkRow_val]; have := i.2; omega) j
  let D := Matrix.canonicalThinSVD
    (middleChunkSubmatrix hN' hNN' (psiMatrixOfParam (stationaryEmbed (N := N) ψ)))
  have hD : D.IsOrderedThinSVD
      ((Matrix.vecMulVec (fun _ : Fin (N + N') ↦ (1 : ℝ)) (fun j ↦ ψ j)).submatrix
        (middleChunkRow hN' hNN') id) := by
    rw [← fullStationaryPsi_def, ← hsub]
    exact Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hlp : WithLp.toLp 2 (fun j ↦ ψ j) = ψ := by ext j; rfl
  have hτ' : τ_SVD ≤ 0 ∨ τ_SVD < Real.sqrt ((N - N' + 1 : ℕ) : ℝ) *
      ‖WithLp.toLp 2 (fun j ↦ ψ j)‖ := by rwa [hlp]
  have hΦ_eq : submatrixSVDTruncate (fullStationaryPsi N (fun j ↦ ψ j)) D τ_SVD =
      fullStationaryPsi N (fun j ↦ ψ j) := by
    rw [fullStationaryPsi_def]
    exact submatrixSVDTruncate_stationary_eq_self (Nat.succ_pos _) (fun j ↦ ψ j)
      (middleChunkRow hN' hNN') hD hτ'
  rw [timeOnlySVDTruncate_def, paramOfPsiMatrix_apply, submatrixSVDTruncate_def]
  let r : Fin (N + N') := ⟨(N' + t.1) - (l.1 + 1), by omega⟩
  have hrow : (psiMatrixOfParam (stationaryEmbed (N := N) ψ) * svdRightProjector D τ_SVD) r l =
      (fullStationaryPsi N (fun j ↦ ψ j) * svdRightProjector D τ_SVD) r l := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [psiMatrixOfParam_stationaryEmbed_middleChunk ψ r hr_lo hr_hi j]
  change (psiMatrixOfParam (stationaryEmbed (N := N) ψ) * svdRightProjector D τ_SVD) r l = ψ l
  rw [hrow, ← submatrixSVDTruncate_def, hΦ_eq, fullStationaryPsi_apply]

/-- Complete stochastic batch-based training algorithm for the time-only point process model,
running `k_max` epochs from `(μ₀, 0)` followed by optional middle-chunk SVD kernel truncation. -/
noncomputable def timeOnlyTrain {N N' M_B : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (useVI doSVD : Bool) (h b δ_b δ_s τ_SVD L_mu R_mu : ℝ)
    (K_bisect k_max numBatches : ℕ) (γ : Fin k_max → ℝ) (lb' : ℝ → ℝ)
    (epochBatches : Fin k_max → Fin numBatches → Fin M_B → Fin (N' + N) → Bool)
    (μ₀ : ℝ) : ℝ × EuclideanSpace ℝ (Fin N × Fin N') :=
  let final := Fin.foldl k_max
    (fun acc k ↦ timeOnlyEpochStep useVI h b δ_b δ_s (γ k) L_mu R_mu K_bisect numBatches lb'
      (epochBatches k) acc.1 acc.2)
    (μ₀, 0)
  (final.1, if doSVD then timeOnlySVDTruncate hN' hNN' τ_SVD final.2 else final.2)

end TimeOnlyTrainingAlgorithm

/-! ### 3. Network Baseline Gauss–Seidel Elimination and Stochastic Batch Training -/

section NetworkTrainingAlgorithm

/-- Empirical node-level baseline initialization `(∑ m, ∑ t, y_t^{(m)}(u)) / (M * N * h)` at
node `u : Fin V`. -/
noncomputable def networkInitMu {N N' V M : ℕ} (h : ℝ)
    (ys : Fin M → Fin (N' + N) → Option (Fin V)) (u : Fin V) : ℝ :=
  (∑ m : Fin M, ∑ t : Fin N, nodeIndicator (ys m ⟨N' + t.1, by omega⟩) u) /
    (((M * N : ℕ) : ℝ) * h)

theorem networkInitMu_def {N N' V M : ℕ} (h : ℝ)
    (ys : Fin M → Fin (N' + N) → Option (Fin V)) (u : Fin V) :
    networkInitMu h ys u =
      (∑ m : Fin M, ∑ t : Fin N, nodeIndicator (ys m ⟨N' + t.1, by omega⟩) u) /
        (((M * N : ℕ) : ℝ) * h) := by
  unfold networkInitMu; rfl

/-- Nonnegativity of `networkInitMu` for `0 ≤ h`. -/
theorem networkInitMu_nonneg {N N' V M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (ys : Fin M → Fin (N' + N) → Option (Fin V)) (u : Fin V) :
    0 ≤ networkInitMu h ys u := by
  rw [networkInitMu_def]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nodeIndicator_nonneg _ _)
    (by positivity)

/-- Strict positivity of `networkInitMu h ys u` whenever `0 < h` and at least one trajectory has an
event at node `u` on the horizon. -/
theorem networkInitMu_pos {N N' V M : ℕ} {h : ℝ} (hh : 0 < h)
    {ys : Fin M → Fin (N' + N) → Option (Fin V)} {u : Fin V}
    (hex : ∃ (m : Fin M) (t : Fin N), ys m ⟨N' + t.1, by omega⟩ = some u) :
    0 < networkInitMu h ys u := by
  obtain ⟨m₀, t₀, hm₀⟩ := hex
  have hden : 0 < ((M * N : ℕ) : ℝ) * h :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos m₀.pos t₀.pos)) hh
  have ht₀ : (1 : ℝ) ≤ ∑ t : Fin N, nodeIndicator (ys m₀ ⟨N' + t.1, by omega⟩) u := by
    have h1 : (1 : ℝ) = nodeIndicator (ys m₀ ⟨N' + t₀.1, by omega⟩) u := by simp [hm₀]
    rw [h1]
    exact Finset.single_le_sum
      (f := fun t : Fin N ↦ nodeIndicator (ys m₀ ⟨N' + t.1, by omega⟩) u)
      (fun _ _ ↦ nodeIndicator_nonneg _ _) (Finset.mem_univ t₀)
  have hm_sum : ∑ t : Fin N, nodeIndicator (ys m₀ ⟨N' + t.1, by omega⟩) u ≤
      ∑ m : Fin M, ∑ t : Fin N, nodeIndicator (ys m ⟨N' + t.1, by omega⟩) u :=
    Finset.single_le_sum
      (f := fun m : Fin M ↦ ∑ t : Fin N, nodeIndicator (ys m ⟨N' + t.1, by omega⟩) u)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ nodeIndicator_nonneg _ _)
      (Finset.mem_univ m₀)
  rw [networkInitMu_def]
  exact div_pos (lt_of_lt_of_le zero_lt_one (ht₀.trans hm_sum)) hden

/-- Partial derivative `∂ℓ[μ, z] / ∂μ(u)` of the single-trajectory network log-likelihood with
respect to node baseline `μ u`. -/
noncomputable def networkLogLikelihoodMuDeriv {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (u : Fin V) : ℝ :=
  ∑ t : Fin N,
    (h * (anyEventIndicator (y ⟨N' + t.1, by omega⟩) /
          (1 - Real.exp (-h * totalNetworkParamIntensity μ y z t)) - 1) -
      anyEventIndicator (y ⟨N' + t.1, by omega⟩) / totalNetworkParamIntensity μ y z t +
      nodeIndicator (y ⟨N' + t.1, by omega⟩) u / networkParamIntensity μ y z t u)

theorem networkLogLikelihoodMuDeriv_def {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (u : Fin V) :
    networkLogLikelihoodMuDeriv h μ y z u =
      ∑ t : Fin N,
        (h * (anyEventIndicator (y ⟨N' + t.1, by omega⟩) /
              (1 - Real.exp (-h * totalNetworkParamIntensity μ y z t)) - 1) -
          anyEventIndicator (y ⟨N' + t.1, by omega⟩) / totalNetworkParamIntensity μ y z t +
          nodeIndicator (y ⟨N' + t.1, by omega⟩) u / networkParamIntensity μ y z t u) := by
  unfold networkLogLikelihoodMuDeriv; rfl

private lemma hasDerivAt_networkParamIntensity_update {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (t : Fin N) (u v : Fin V) :
    HasDerivAt (fun μ_u ↦ networkParamIntensity (Function.update μ u μ_u) y z t v)
      (if v = u then 1 else 0) (μ u) := by
  by_cases hvu : v = u
  · subst hvu
    have hfn : (fun μ_u ↦ networkParamIntensity (Function.update μ v μ_u) y z t v) =
        fun μ_u ↦ μ_u + inner ℝ (networkEta t v y) z := by
      ext μ_u
      simp [networkParamIntensity_def]
    simp only [hfn, ↓reduceIte]
    exact (hasDerivAt_id (μ v)).add_const _
  · have hfn : (fun μ_u ↦ networkParamIntensity (Function.update μ u μ_u) y z t v) =
        fun _ ↦ μ v + inner ℝ (networkEta t v y) z := by
      ext μ_u
      simp [networkParamIntensity_def, hvu]
    simp only [hfn, hvu, ↓reduceIte]
    exact hasDerivAt_const (μ u) _

private lemma hasDerivAt_totalNetworkParamIntensity_update {N N' V : ℕ} (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (t : Fin N) (u : Fin V) :
    HasDerivAt (fun μ_u ↦ totalNetworkParamIntensity (Function.update μ u μ_u) y z t) 1 (μ u) := by
  have hfn : (fun μ_u ↦ totalNetworkParamIntensity (Function.update μ u μ_u) y z t) =
      fun μ_u ↦ ∑ v : Fin V, networkParamIntensity (Function.update μ u μ_u) y z t v :=
    funext fun μ_u ↦ totalNetworkParamIntensity_def _ y z t
  rw [hfn]
  exact (HasDerivAt.fun_sum fun v _ ↦
    hasDerivAt_networkParamIntensity_update μ y z t u v).congr_deriv (by simp)

/-- Exact coordinate derivative of `networkTrajectoryLogLikelihood` with respect to `μ u` when
`0 < h` and all horizon node intensities are strictly positive. -/
theorem hasDerivAt_networkTrajectoryLogLikelihood_mu {N N' V : ℕ} {h : ℝ} (hh : 0 < h)
    (μ : Fin V → ℝ) (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (u : Fin V)
    (hpos : ∀ (t : Fin N) (v : Fin V), 0 < networkParamIntensity μ y z t v) :
    HasDerivAt (fun μ_u ↦ networkTrajectoryLogLikelihood h (Function.update μ u μ_u) y z)
      (networkLogLikelihoodMuDeriv h μ y z u) (μ u) := by
  have hfn : (fun μ_u ↦ networkTrajectoryLogLikelihood h (Function.update μ u μ_u) y z) =
      fun μ_u ↦ ∑ t : Fin N,
        (anyEventIndicator (y ⟨N' + t.1, by omega⟩) *
            Real.log
              ((1 - Real.exp (-h * totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) *
                ∑ v : Fin V, nodeIndicator (y ⟨N' + t.1, by omega⟩) v *
                  (networkParamIntensity (Function.update μ u μ_u) y z t v /
                    totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) -
          (1 - anyEventIndicator (y ⟨N' + t.1, by omega⟩)) * h *
            totalNetworkParamIntensity (Function.update μ u μ_u) y z t) :=
    funext fun μ_u ↦ networkTrajectoryLogLikelihood_eq h _ y z
  rw [hfn, networkLogLikelihoodMuDeriv_def]
  refine HasDerivAt.fun_sum fun t _ ↦ ?_
  have hbar_deriv := hasDerivAt_totalNetworkParamIntensity_update μ y z t u
  cases hy : y ⟨N' + t.1, by omega⟩ with
  | none =>
    simp only [anyEventIndicator_none, nodeIndicator_none, zero_mul, zero_div, sub_zero, one_mul,
      zero_sub, add_zero, mul_neg, mul_one]
    exact (hbar_deriv.const_mul h).neg.congr_deriv (by ring)
  | some w =>
    have hbar_pos : 0 < totalNetworkParamIntensity μ y z t := by
      rw [totalNetworkParamIntensity_def]
      exact Finset.sum_pos (fun v _ ↦ hpos t v) ⟨u, Finset.mem_univ u⟩
    have hw_deriv := hasDerivAt_networkParamIntensity_update μ y z t u w
    have hbar_at : totalNetworkParamIntensity (Function.update μ u (μ u)) y z t =
        totalNetworkParamIntensity μ y z t := by rw [Function.update_eq_self]
    have hw_at : networkParamIntensity (Function.update μ u (μ u)) y z t w =
        networkParamIntensity μ y z t w := by rw [Function.update_eq_self]
    have hbar_pos_at : 0 < totalNetworkParamIntensity (Function.update μ u (μ u)) y z t := by
      rwa [hbar_at]
    have hw_pos_at : 0 < networkParamIntensity (Function.update μ u (μ u)) y z t w := by
      rw [hw_at]; exact hpos t w
    have hev_bar : ∀ᶠ μ_u in 𝓝 (μ u),
        0 < totalNetworkParamIntensity (Function.update μ u μ_u) y z t :=
      hbar_deriv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hbar_pos_at)
    have hev_w : ∀ᶠ μ_u in 𝓝 (μ u),
        0 < networkParamIntensity (Function.update μ u μ_u) y z t w :=
      hw_deriv.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hw_pos_at)
    have hev_eq :
        (fun μ_u ↦
          anyEventIndicator (some w) *
              Real.log
                ((1 - Real.exp (-h * totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) *
                  ∑ v : Fin V, nodeIndicator (some w) v *
                    (networkParamIntensity (Function.update μ u μ_u) y z t v /
                      totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) -
            (1 - anyEventIndicator (some w)) * h *
              totalNetworkParamIntensity (Function.update μ u μ_u) y z t) =ᶠ[𝓝 (μ u)]
        fun μ_u ↦
          Real.log
              (1 - Real.exp (-h * totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) -
            Real.log (totalNetworkParamIntensity (Function.update μ u μ_u) y z t) +
            Real.log (networkParamIntensity (Function.update μ u μ_u) y z t w) := by
      filter_upwards [hev_bar, hev_w] with μ_u hbar_μ hw_μ
      have hexp_μ : 0 <
          1 - Real.exp (-h * totalNetworkParamIntensity (Function.update μ u μ_u) y z t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hsum_w :
          (∑ v : Fin V, nodeIndicator (some w) v *
              (networkParamIntensity (Function.update μ u μ_u) y z t v /
                totalNetworkParamIntensity (Function.update μ u μ_u) y z t)) =
            networkParamIntensity (Function.update μ u μ_u) y z t w /
              totalNetworkParamIntensity (Function.update μ u μ_u) y z t := by
        simp only [nodeIndicator_some, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      simp only [anyEventIndicator_some, one_mul, sub_self, zero_mul, sub_zero, hsum_w]
      rw [Real.log_mul hexp_μ.ne' (div_pos hw_μ hbar_μ).ne',
        Real.log_div hw_μ.ne' hbar_μ.ne']
      ring
    have hexp_pos : 0 < 1 - Real.exp (-h * totalNetworkParamIntensity μ y z t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have h1exp : HasDerivAt
        (fun μ_u ↦ 1 - Real.exp (-h * totalNetworkParamIntensity (Function.update μ u μ_u) y z t))
        (h * Real.exp (-h * totalNetworkParamIntensity μ y z t)) (μ u) := by
      have hd := (hasDerivAt_const (μ u) (1 : ℝ)).sub (hbar_deriv.const_mul (-h)).exp
      rw [hbar_at] at hd
      exact hd.congr_deriv (by ring)
    have hd1 := h1exp.log (by rw [hbar_at]; exact hexp_pos.ne')
    have hd2 := hbar_deriv.log (by rw [hbar_at]; exact hbar_pos.ne')
    have hd3 := hw_deriv.log (by rw [hw_at]; exact (hpos t w).ne')
    have hd_comb := (hd1.fun_sub hd2).fun_add hd3
    refine (hd_comb.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    rw [hbar_at, hw_at]
    simp only [anyEventIndicator_some, nodeIndicator_some]
    have hnode_eq : (if w = u then (1 : ℝ) else 0) / networkParamIntensity μ y z t w =
        (if w = u then (1 : ℝ) else 0) / networkParamIntensity μ y z t u := by
      split_ifs with hwu
      · subst hwu; rfl
      · simp
    rw [hnode_eq]
    set E := Real.exp (-h * totalNetworkParamIntensity μ y z t)
    have hE_ne : 1 - E ≠ 0 := hexp_pos.ne'
    field_simp [hE_ne, hbar_pos.ne']
    ring

/-- Summing `networkLogLikelihoodMuDeriv` across a finite trajectory batch equals the decoupled
Gauss–Seidel residual `networkGaussSeidelResidual` evaluated at `μ u`. -/
theorem sum_networkLogLikelihoodMuDeriv_eq_gaussSeidelResidual {α : Type*} [Fintype α]
    {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ) (batch : α → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (u : Fin V) :
    ∑ m : α, networkLogLikelihoodMuDeriv h μ (batch m) z u =
      networkGaussSeidelResidual
        (networkGaussSeidelBatchConst h
          (fun m t ↦ anyEventIndicator (batch m ⟨N' + t.1, by omega⟩))
          (fun m t ↦ totalNetworkParamIntensity μ (batch m) z t))
        (fun m t ↦ nodeIndicator (batch m ⟨N' + t.1, by omega⟩) u)
        (fun m t ↦ inner ℝ (networkEta t u (batch m)) z)
        (μ u) := by
  rw [networkGaussSeidelResidual_def, networkGaussSeidelBatchConst_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [networkLogLikelihoodMuDeriv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [networkParamIntensity_def]

/-- A baseline vector `μ` is a fixed point of the decoupled Gauss–Seidel equations across all nodes
`u : Fin V` if and only if it satisfies exact batch `μ`-stationarity `∑ m, ∂_{μ(u)} ℓ^{(m)} = 0`. -/
theorem networkGaussSeidel_fixedPoint_iff_batchMuStationary {α : Type*} [Fintype α]
    {N N' V : ℕ} (h : ℝ) (μ : Fin V → ℝ) (batch : α → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    (∀ u : Fin V,
      networkGaussSeidelResidual
        (networkGaussSeidelBatchConst h
          (fun m t ↦ anyEventIndicator (batch m ⟨N' + t.1, by omega⟩))
          (fun m t ↦ totalNetworkParamIntensity μ (batch m) z t))
        (fun m t ↦ nodeIndicator (batch m ⟨N' + t.1, by omega⟩) u)
        (fun m t ↦ inner ℝ (networkEta t u (batch m)) z)
        (μ u) = 0) ↔
    (∀ u : Fin V, ∑ m : α, networkLogLikelihoodMuDeriv h μ (batch m) z u = 0) :=
  forall_congr' fun u ↦ by
    rw [sum_networkLogLikelihoodMuDeriv_eq_gaussSeidelResidual]

/-- Per-trajectory network lower-bound barrier `B^{(m)}[μ, z]` summing `l_b(Λ_t[μ, z](u))` across
all pairs `(t, u) : Fin N × Fin V` with `Λ_t[μ, z](u) < b`. -/
noncomputable def networkTrajBarrier {N N' V : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : ℝ :=
  trajectoryBarrier b lb (fun p : Fin N × Fin V ↦ μ p.2)
    (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) z

theorem networkTrajBarrier_def {N N' V : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTrajBarrier b lb μ y z =
      trajectoryBarrier b lb (fun p : Fin N × Fin V ↦ μ p.2)
        (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) z := by
  unfold networkTrajBarrier; rfl

/-- Kernel-parameter gradient `∂_z B^{(m)}[μ, z]` of `networkTrajBarrier`. -/
noncomputable def networkTrajBarrierGrad {N N' V : ℕ} (b : ℝ) (lb' : ℝ → ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  trajectoryBarrierGrad b lb' (fun p : Fin N × Fin V ↦ μ p.2)
    (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) z

theorem networkTrajBarrierGrad_def {N N' V : ℕ} (b : ℝ) (lb' : ℝ → ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTrajBarrierGrad b lb' μ y z =
      trajectoryBarrierGrad b lb' (fun p : Fin N × Fin V ↦ μ p.2)
        (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) z := by
  unfold networkTrajBarrierGrad; rfl

/-- Double-sum representation of `networkTrajBarrier` over horizon steps `t : Fin N` and nodes
`u : Fin V`. -/
theorem networkTrajBarrier_eq_double_sum {N N' V : ℕ} (b : ℝ) (lb : ℝ → ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTrajBarrier b lb μ y z =
      ∑ t : Fin N, ∑ u : Fin V,
        if networkParamIntensity μ y z t u < b then
          lb (networkParamIntensity μ y z t u)
        else 0 := by
  rw [networkTrajBarrier_def, trajectoryBarrier_prod_eq]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← networkParamIntensity_def]

/-- Unconditional Euclidean gradient identity for the quadratic network trajectory barrier. -/
theorem hasGradientAt_networkTrajQuadBarrier {N N' V : ℕ} (b : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    HasGradientAt (networkTrajBarrier b (quadBarrier b) μ y)
      (networkTrajBarrierGrad b (quadBarrierDeriv b) μ y z) z := by
  have hfn : networkTrajBarrier b (quadBarrier b) μ y =
      trajectoryBarrier b (quadBarrier b) (fun p : Fin N × Fin V ↦ μ p.2)
        (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) :=
    funext fun z' ↦ networkTrajBarrier_def b (quadBarrier b) μ y z'
  rw [hfn, networkTrajBarrierGrad_def]
  exact hasGradientAt_trajectoryQuadBarrier b (fun p : Fin N × Fin V ↦ μ p.2)
    (fun p : Fin N × Fin V ↦ networkEta p.1 p.2 y) z

/-- Linear map extracting the `(N + N') × N'` lag matrix `[Ψ_{r, l}(u', u)]_{r, l}` for a fixed
ordered pair of nodes `(u', u) : Fin V × Fin V`. -/
noncomputable def networkPairPsiLinearMap (N N' V : ℕ) (u' u : Fin V) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) →ₗ[ℝ]
      Matrix (Fin (N + N')) (Fin N') ℝ where
  toFun z := Matrix.of fun r l ↦ networkRearrangedPsi z r l u' u
  map_add' z₁ z₂ := by
    ext r l
    simp only [Matrix.of_apply, networkRearrangedPsi_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    ext r l
    simp only [Matrix.of_apply, networkRearrangedPsi_apply, RingHom.id_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp

@[simp]
theorem networkPairPsiLinearMap_apply (N N' V : ℕ) (u' u : Fin V)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) (r : Fin (N + N')) (l : Fin N') :
    networkPairPsiLinearMap N N' V u' u z r l = networkRearrangedPsi z r l u' u := by
  unfold networkPairPsiLinearMap; rfl

/-- Total spatial-temporal smoothness regularizer summing `matrixSmoothnessPenalty` across all
ordered node pairs `(u', u) : Fin V × Fin V`. -/
noncomputable def networkSmoothnessPenalty {N N' V : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : ℝ :=
  ∑ u' : Fin V, ∑ u : Fin V, matrixSmoothnessPenalty h (networkPairPsiLinearMap N N' V u' u z)

theorem networkSmoothnessPenalty_def {N N' V : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkSmoothnessPenalty h z =
      ∑ u' : Fin V, ∑ u : Fin V,
        matrixSmoothnessPenalty h (networkPairPsiLinearMap N N' V u' u z) := by
  unfold networkSmoothnessPenalty; rfl

/-- Euclidean gradient of `networkSmoothnessPenalty`. -/
noncomputable def networkSmoothnessGrad {N N' V : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  ∑ u' : Fin V, ∑ u : Fin V, smoothnessPenaltyGrad h (networkPairPsiLinearMap N N' V u' u) z

theorem networkSmoothnessGrad_def {N N' V : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkSmoothnessGrad h z =
      ∑ u' : Fin V, ∑ u : Fin V,
        smoothnessPenaltyGrad h (networkPairPsiLinearMap N N' V u' u) z := by
  unfold networkSmoothnessGrad; rfl

private lemma hasGradientAt_sum {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset α) {f : α → E → ℝ} {g : α → E} {z : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) z) :
    HasGradientAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, g i) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

/-- Exact Euclidean gradient of `networkSmoothnessPenalty` at every `z`. -/
theorem hasGradientAt_networkSmoothnessPenalty {N N' V : ℕ} (h : ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    HasGradientAt (networkSmoothnessPenalty (N := N) (N' := N') (V := V) h)
      (networkSmoothnessGrad h z) z := by
  rw [networkSmoothnessGrad_def]
  have hsum := hasGradientAt_sum Finset.univ fun u' _ ↦
    hasGradientAt_sum Finset.univ fun u _ ↦
      hasGradientAt_smoothnessPenalty h (networkPairPsiLinearMap N N' V u' u) z
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ networkSmoothnessPenalty_def ..)

/-- Predicate characterizing network batch membership in `Y_{B, 1}`, i.e., existence of `(t, u)`
with `networkParamIntensity μ y z t u < b`. -/
def networkHasViolation {N N' V : ℕ} (b : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) : Prop :=
  ∃ (t : Fin N) (u : Fin V), networkParamIntensity μ y z t u < b

@[simp]
theorem networkHasViolation_iff {N N' V : ℕ} (b : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkHasViolation b μ y z ↔
      ∃ (t : Fin N) (u : Fin V), networkParamIntensity μ y z t u < b := by
  unfold networkHasViolation; rfl

/-- Finite-horizon decidability instance for `networkHasViolation`. -/
noncomputable instance instDecidableNetworkHasViolation {N N' V : ℕ} (b : ℝ) (μ : Fin V → ℝ)
    (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    Decidable (networkHasViolation b μ y z) :=
  decidable_of_iff (∃ (t : Fin N) (u : Fin V), networkParamIntensity μ y z t u < b)
    (networkHasViolation_iff b μ y z).symm

/-- For `0 < N` and `0 < V`, `min_{t, u} Λ_t[μ, z](u) < b` holds iff `networkHasViolation b μ y z`.
-/
theorem min_networkParamIntensity_lt_iff {N N' V : ℕ} (hN : 0 < N) (hV : 0 < V)
    (b : ℝ) (μ : Fin V → ℝ) (y : Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    Finset.inf' (Finset.univ : Finset (Fin N × Fin V))
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hN⟩, ⟨0, hV⟩)⟩)
      (fun p ↦ networkParamIntensity μ y z p.1 p.2) < b ↔ networkHasViolation b μ y z := by
  rw [Finset.inf'_lt_iff, networkHasViolation_iff]
  simp [Prod.exists]

/-- Network batch search direction `g_B` combining VI (`useVI = true`) or GD (`useVI = false`)
updates on `Y_{B, 2}` with the `δ_b`-weighted barrier gradient on `Y_{B, 1}`. -/
noncomputable def networkBatchDirection {N N' V M_B : ℕ} (useVI : Bool) (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : Fin V → ℝ) (batch : Fin M_B → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  ((1 / (M_B : ℝ)) • ∑ m : Fin M_B,
      if networkHasViolation b μ (batch m) z then 0
      else (if useVI then networkVIField h μ (batch m) z
            else networkGDField h μ (batch m) z)) +
    δ_b • ∑ m : Fin M_B,
      if networkHasViolation b μ (batch m) z then
        networkTrajBarrierGrad b lb' μ (batch m) z
      else 0

theorem networkBatchDirection_def {N N' V M_B : ℕ} (useVI : Bool) (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : Fin V → ℝ) (batch : Fin M_B → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkBatchDirection useVI h b δ_b lb' μ batch z =
      ((1 / (M_B : ℝ)) • ∑ m : Fin M_B,
          if networkHasViolation b μ (batch m) z then 0
          else (if useVI then networkVIField h μ (batch m) z
                else networkGDField h μ (batch m) z)) +
        δ_b • ∑ m : Fin M_B,
          if networkHasViolation b μ (batch m) z then
            networkTrajBarrierGrad b lb' μ (batch m) z
          else 0 := by
  unfold networkBatchDirection; rfl

/-- Without lower-bound violations, `networkBatchDirection` in VI mode equals the batch average of
`networkVIField`. -/
theorem networkBatchDirection_vi_of_no_violation {N N' V M_B : ℕ} (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : Fin V → ℝ) (batch : Fin M_B → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hno : ∀ (m : Fin M_B) (t : Fin N) (u : Fin V),
      b ≤ networkParamIntensity μ (batch m) z t u) :
    networkBatchDirection true h b δ_b lb' μ batch z =
      (1 / (M_B : ℝ)) • ∑ m : Fin M_B, networkVIField h μ (batch m) z := by
  have hnot : ∀ (m : Fin M_B) (t : Fin N) (u : Fin V),
      ¬ networkParamIntensity μ (batch m) z t u < b :=
    fun m t u ↦ not_lt_of_ge (hno m t u)
  rw [networkBatchDirection_def]
  simp [hnot]

/-- Without lower-bound violations, `networkBatchDirection` in GD mode equals the batch average of
`networkGDField`. -/
theorem networkBatchDirection_gd_of_no_violation {N N' V M_B : ℕ} (h b δ_b : ℝ)
    (lb' : ℝ → ℝ) (μ : Fin V → ℝ) (batch : Fin M_B → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hno : ∀ (m : Fin M_B) (t : Fin N) (u : Fin V),
      b ≤ networkParamIntensity μ (batch m) z t u) :
    networkBatchDirection false h b δ_b lb' μ batch z =
      (1 / (M_B : ℝ)) • ∑ m : Fin M_B, networkGDField h μ (batch m) z := by
  have hnot : ∀ (m : Fin M_B) (t : Fin N) (u : Fin V),
      ¬ networkParamIntensity μ (batch m) z t u < b :=
    fun m t u ↦ not_lt_of_ge (hno m t u)
  rw [networkBatchDirection_def]
  simp [hnot]

/-- Under `0 < h`, `0 < b`, and no lower-bound violations on `batch`, the network GD batch direction
is the exact Euclidean gradient of `-networkAvgLogLikelihood h μ batch` at `z`. -/
theorem hasGradientAt_networkBatchDirection_gd_of_no_violation {N N' V M_B : ℕ}
    {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (δ_b : ℝ) (lb' : ℝ → ℝ) (μ : Fin V → ℝ)
    (batch : Fin M_B → Fin (N' + N) → Option (Fin V))
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V))
    (hno : ∀ (m : Fin M_B) (t : Fin N) (u : Fin V),
      b ≤ networkParamIntensity μ (batch m) z t u) :
    HasGradientAt (fun z' ↦ -networkAvgLogLikelihood h μ batch z')
      (networkBatchDirection false h b δ_b lb' μ batch z) z := by
  rw [networkBatchDirection_gd_of_no_violation h b δ_b lb' μ batch z hno]
  exact hasGradientAt_neg_networkAvgLogLikelihood hh μ batch z
    (fun m t u ↦ lt_of_lt_of_le hb (hno m t u))

/-- Single mini-batch update step for the network model: updates `z` along `networkBatchDirection`,
solves each decoupled node equation via `bisectionApprox` on `networkGaussSeidelResidual`, and
updates every node baseline via `0.9 * μ u + 0.1 * μTilde u`. -/
noncomputable def networkBatchStep {N N' V M_B : ℕ} (useVI : Bool) (h b δ_b γ : ℝ)
    (L_mu R_mu : Fin V → ℝ) (K_bisect : ℕ) (lb' : ℝ → ℝ)
    (batch : Fin M_B → Fin (N' + N) → Option (Fin V)) (μ : Fin V → ℝ)
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    (Fin V → ℝ) × EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  let z' := z - γ • networkBatchDirection useVI h b δ_b lb' μ batch z
  let C_batch := networkGaussSeidelBatchConst h
    (fun (m : Fin M_B) (t : Fin N) ↦ anyEventIndicator (batch m ⟨N' + t.1, by omega⟩))
    (fun (m : Fin M_B) (t : Fin N) ↦ totalNetworkParamIntensity μ (batch m) z' t)
  let μ' : Fin V → ℝ := fun u ↦
    convexBaselineUpdate (1 / 10) (μ u)
      (bisectionApprox
        (networkGaussSeidelResidual C_batch
          (fun m t ↦ nodeIndicator (batch m ⟨N' + t.1, by omega⟩) u)
          (fun m t ↦ inner ℝ (networkEta t u (batch m)) z'))
        (L_mu u) (R_mu u) K_bisect)
  (μ', z')

/-- Single epoch of network stochastic batch training: folds `networkBatchStep` across all
`numBatches` mini-batches and applies the end-of-epoch spatial-temporal smoothness step. -/
noncomputable def networkEpochStep {N N' V M_B : ℕ} (useVI : Bool) (h b δ_b δ_s γ : ℝ)
    (L_mu R_mu : Fin V → ℝ) (K_bisect numBatches : ℕ) (lb' : ℝ → ℝ)
    (batches : Fin numBatches → Fin M_B → Fin (N' + N) → Option (Fin V))
    (μ : Fin V → ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    (Fin V → ℝ) × EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  let res := Fin.foldl numBatches
    (fun acc j ↦ networkBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' (batches j) acc.1 acc.2)
    (μ, z)
  (res.1, res.2 - (γ * δ_s) • networkSmoothnessGrad h res.2)

/-- Setting `δ_s = 0` disables the end-of-epoch smoothness step in `networkEpochStep`. -/
@[simp]
theorem networkEpochStep_zero_smoothness {N N' V M_B : ℕ} (useVI : Bool) (h b δ_b γ : ℝ)
    (L_mu R_mu : Fin V → ℝ) (K_bisect numBatches : ℕ) (lb' : ℝ → ℝ)
    (batches : Fin numBatches → Fin M_B → Fin (N' + N) → Option (Fin V))
    (μ : Fin V → ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkEpochStep useVI h b δ_b 0 γ L_mu R_mu K_bisect numBatches lb' batches μ z =
      Fin.foldl numBatches
        (fun acc j ↦
          networkBatchStep useVI h b δ_b γ L_mu R_mu K_bisect lb' (batches j) acc.1 acc.2)
        (μ, z) := by
  simp [networkEpochStep]

/-- Reshapes a stacked `(M * V^2) × N'` concatenated lag matrix back into a four-way tensor
`Fin M → Fin N' → Fin V → Fin V → ℝ` by reading block row `r.1 + M * (u'.1 * V + u.1)`. -/
def tensorOfConcatPsi {M N' V : ℕ} (Φ : Matrix (Fin (M * (V * V))) (Fin N') ℝ)
    (r : Fin M) (l : Fin N') (u' u : Fin V) : ℝ :=
  Φ ⟨r.1 + M * (u'.1 * V + u.1), by
    have hpair : u'.1 * V + u.1 + 1 ≤ V * V := by nlinarith [u'.2, u.2]
    calc r.1 + M * (u'.1 * V + u.1)
        < M + M * (u'.1 * V + u.1) := by omega
      _ = M * (u'.1 * V + u.1 + 1) := by ring
      _ ≤ M * (V * V) := Nat.mul_le_mul_left M hpair⟩ l

/-- `tensorOfConcatPsi` is a left inverse to `networkConcatPsi`, recovering `networkRearrangedPsi z`
on all entries. -/
@[simp]
theorem tensorOfConcatPsi_networkConcatPsi {N N' V : ℕ}
    (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    tensorOfConcatPsi (networkConcatPsi z) = networkRearrangedPsi z := by
  ext r l u' u
  exact networkConcatPsi_block_apply z r l u' u

/-- Concatenated `((N + N') * V^2) × N'` lag matrix after projecting onto the active right-singular
subspace of `networkMiddleChunkPsi hN' hNN' z` at threshold `τ_SVD`. -/
noncomputable def networkTruncatedConcatPsi {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    Matrix (Fin ((N + N') * (V * V))) (Fin N') ℝ :=
  submatrixSVDTruncate (networkConcatPsi z)
    (Matrix.canonicalThinSVD (networkMiddleChunkPsi hN' hNN' z)) τ_SVD

theorem networkTruncatedConcatPsi_def {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkTruncatedConcatPsi hN' hNN' τ_SVD z =
      submatrixSVDTruncate (networkConcatPsi z)
        (Matrix.canonicalThinSVD (networkMiddleChunkPsi hN' hNN' z)) τ_SVD := by
  unfold networkTruncatedConcatPsi; rfl

/-- Low-rank guarantee: `networkTruncatedConcatPsi` has rank at most `svdActiveRank` of the
concatenated middle-chunk SVD. -/
theorem rank_networkTruncatedConcatPsi_le {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    (networkTruncatedConcatPsi hN' hNN' τ_SVD z).rank ≤
      svdActiveRank (Matrix.canonicalThinSVD (networkMiddleChunkPsi hN' hNN' z)) τ_SVD := by
  rw [networkTruncatedConcatPsi_def]
  exact rank_submatrixSVDTruncate_le _ _ _

/-- Post-training low-rank SVD truncation of the network kernel parameter vector `z`. -/
noncomputable def networkSVDTruncate {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  paramOfNetworkPsi (tensorOfConcatPsi (networkTruncatedConcatPsi hN' hNN' τ_SVD z))

theorem networkSVDTruncate_def {N N' V : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (τ_SVD : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V)) :
    networkSVDTruncate hN' hNN' τ_SVD z =
      paramOfNetworkPsi (tensorOfConcatPsi (networkTruncatedConcatPsi hN' hNN' τ_SVD z)) := by
  unfold networkSVDTruncate; rfl

/-- Exact stationary recovery on middle-chunk rows for the concatenated network SVD truncation:
when `τ_SVD ≤ 0` and `(t, l, u', u)` has causal row `r = (N' + t.1) - (l.1 + 1)` inside the middle
chunk, `networkSVDTruncate` applied to `stationaryNetworkKernelVec ψ` recovers `ψ l u' u`. -/
theorem networkSVDTruncate_stationary_middleChunk {N N' V : ℕ} (hN' : 0 < N')
    (hNN' : N' ≤ N) (ψ : Fin N' → Fin V → Fin V → ℝ) {τ_SVD : ℝ} (hτ : τ_SVD ≤ 0)
    (t : Fin N) (l : Fin N') (u' u : Fin V)
    (hr_lo : N' ≤ ((N' + t.1) - (l.1 + 1)) + 1)
    (hr_hi : (N' + t.1) - (l.1 + 1) < N) :
    networkSVDTruncate hN' hNN' τ_SVD (stationaryNetworkKernelVec ψ) (t, l, u', u) =
      ψ l u' u := by
  let z := stationaryNetworkKernelVec (N := N) ψ
  let D := Matrix.canonicalThinSVD (networkMiddleChunkPsi hN' hNN' z)
  have hD : D.IsOrderedThinSVD (networkMiddleChunkPsi hN' hNN' z) :=
    Matrix.isOrderedThinSVD_canonicalThinSVD _
  have hΨ'_eq : networkMiddleChunkPsi hN' hNN' z * svdRightProjector D τ_SVD =
      networkMiddleChunkPsi hN' hNN' z :=
    mul_svdRightProjector_eq_self hD fun _ hk ↦ lt_of_le_of_lt hτ hk
  have hV : 0 < V := u.pos
  have hpair : u'.1 * V + u.1 + 1 ≤ V * V := by nlinarith [u'.2, u.2]
  let M' := N - N' + 1
  have hM' : 0 < M' := Nat.succ_pos _
  let k₀ : Fin (M' * (V * V)) := ⟨M' * (u'.1 * V + u.1), by
    calc M' * (u'.1 * V + u.1) < M' * (u'.1 * V + u.1 + 1) := by nlinarith
      _ ≤ M' * (V * V) := Nat.mul_le_mul_left M' hpair⟩
  have hk₀_entry : ∀ j : Fin N', networkMiddleChunkPsi hN' hNN' z k₀ j = ψ j u' u := fun j ↦ by
    rw [networkMiddleChunkPsi_apply]
    have hmod : (M' * (u'.1 * V + u.1)) % M' = 0 := Nat.mul_mod_right _ _
    have hdiv : (M' * (u'.1 * V + u.1)) / M' = u'.1 * V + u.1 := Nat.mul_div_right _ hM'
    have htime : (networkMiddleChunkTimeRow hN' hNN' k₀).1 = N' - 1 := by
      rw [networkMiddleChunkTimeRow_val]
      change (N' - 1) + (M' * (u'.1 * V + u.1)) % M' = N' - 1
      rw [hmod, add_zero]
    have hsrc : networkConcatSourceNode k₀ = u' := Fin.ext (by
      rw [networkConcatSourceNode_val]
      change ((M' * (u'.1 * V + u.1)) / M') / V = u'.1
      rw [hdiv, add_comm, Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt u.2, zero_add])
    have hdst : networkConcatTargetNode k₀ = u := Fin.ext (by
      rw [networkConcatTargetNode_val]
      change ((M' * (u'.1 * V + u.1)) / M') % V = u.1
      rw [hdiv, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2])
    rw [hsrc, hdst]
    exact networkRearrangedPsi_stationaryNetworkKernelVec ψ
      (networkMiddleChunkTimeRow hN' hNN' k₀) j u' u (by omega) (by omega)
  let r : Fin (N + N') := ⟨(N' + t.1) - (l.1 + 1), by omega⟩
  have hr_val : r.1 = (N' + t.1) - (l.1 + 1) := rfl
  rw [networkSVDTruncate_def, paramOfNetworkPsi_apply, tensorOfConcatPsi,
    networkTruncatedConcatPsi_def, submatrixSVDTruncate_def]
  have hrow :
      (networkConcatPsi z * svdRightProjector D τ_SVD)
          ⟨r.1 + (N + N') * (u'.1 * V + u.1), by
            calc r.1 + (N + N') * (u'.1 * V + u.1)
                < (N + N') + (N + N') * (u'.1 * V + u.1) := by omega
              _ = (N + N') * (u'.1 * V + u.1 + 1) := by ring
              _ ≤ (N + N') * (V * V) := Nat.mul_le_mul_left (N + N') hpair⟩ l =
        (networkMiddleChunkPsi hN' hNN' z * svdRightProjector D τ_SVD) k₀ l := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [networkConcatPsi_block_apply z r j u' u,
      networkRearrangedPsi_stationaryNetworkKernelVec ψ r j u' u
        (by rw [hr_val]; omega) (by rw [hr_val]; omega),
      hk₀_entry j]
  rw [hrow, hΨ'_eq, hk₀_entry l]

/-- Complete stochastic batch-based training algorithm for the on-network point process model,
running `k_max` epochs from `(μ₀, 0)` followed by optional concatenated middle-chunk SVD kernel
truncation. -/
noncomputable def networkTrain {N N' V M_B : ℕ} (hN' : 0 < N') (hNN' : N' ≤ N)
    (useVI doSVD : Bool) (h b δ_b δ_s τ_SVD : ℝ) (L_mu R_mu : Fin V → ℝ)
    (K_bisect k_max numBatches : ℕ) (γ : Fin k_max → ℝ) (lb' : ℝ → ℝ)
    (epochBatches : Fin k_max → Fin numBatches → Fin M_B → Fin (N' + N) → Option (Fin V))
    (μ₀ : Fin V → ℝ) : (Fin V → ℝ) × EuclideanSpace ℝ (Fin N × Fin N' × Fin V × Fin V) :=
  let final := Fin.foldl k_max
    (fun acc k ↦ networkEpochStep useVI h b δ_b δ_s (γ k) L_mu R_mu K_bisect numBatches lb'
      (epochBatches k) acc.1 acc.2)
    (μ₀, 0)
  (final.1, if doSVD then networkSVDTruncate hN' hNN' τ_SVD final.2 else final.2)

end NetworkTrainingAlgorithm

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

section Witness

private lemma bisectionInterval_mem_Icc {f : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R) (K : ℕ) :
    L ≤ (bisectionInterval f L R K).1 ∧
      (bisectionInterval f L R K).1 ≤ (bisectionInterval f L R K).2 ∧
      (bisectionInterval f L R K).2 ≤ R := by
  induction K with
  | zero =>
    rw [bisectionInterval_zero]
    exact ⟨le_rfl, hLR, le_rfl⟩
  | succ K ih =>
    rcases ih with ⟨hLa, hab, hbR⟩
    rw [bisectionInterval_succ, bisectionStep_def]
    dsimp only
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma bisectionApprox_mem_Icc {f : ℝ → ℝ} {L R : ℝ} (hLR : L ≤ R) (K : ℕ) :
    bisectionApprox f L R K ∈ Set.Icc L R := by
  obtain ⟨hLa, hab, hbR⟩ := bisectionInterval_mem_Icc hLR K (f := f)
  rw [bisectionApprox_def]
  exact ⟨by linarith, by linarith⟩

/-- Concrete `N = 2, N' = 1, V = 2, M_B = 1` witness jointly demonstrating strictly positive
empirical baseline initializations, exact baseline log-likelihood derivatives, Euclidean smoothness
gradients, stationary middle-chunk SVD recovery, and end-to-end executions of `timeOnlyTrain` and
`networkTrain`. -/
theorem exists_algorithms_witness :
    ∃ (ysTime : Fin 1 → Fin (1 + 2) → Bool)
      (ysNet : Fin 1 → Fin (1 + 2) → Option (Fin 2))
      (ψTime : EuclideanSpace ℝ (Fin 1))
      (ψNet : Fin 1 → Fin 2 → Fin 2 → ℝ),
      let μ₀Time := timeOnlyInitMu 1 ysTime
      let μ₀Net := networkInitMu 1 ysNet
      let zTime := stationaryEmbed (N := 2) ψTime
      let zNet := stationaryNetworkKernelVec (N := 2) ψNet
      0 < μ₀Time ∧
      (∀ u : Fin 2, 0 < μ₀Net u) ∧
      HasDerivAt (fun μ' ↦ timeOnlyTrajLogLikelihood 1 μ' (ysTime 0) zTime)
        (timeOnlyLogLikelihoodMuDeriv 1 μ₀Time (ysTime 0) zTime) μ₀Time ∧
      (∀ u : Fin 2,
        HasDerivAt (fun μ_u ↦ networkTrajectoryLogLikelihood 1 (Function.update μ₀Net u μ_u)
            (ysNet 0) zNet)
          (networkLogLikelihoodMuDeriv 1 μ₀Net (ysNet 0) zNet u) (μ₀Net u)) ∧
      HasGradientAt (timeOnlySmoothnessPenalty (N := 2) (N' := 1) 1)
        (timeOnlySmoothnessGrad 1 zTime) zTime ∧
      HasGradientAt (networkSmoothnessPenalty (N := 2) (N' := 1) (V := 2) 1)
        (networkSmoothnessGrad 1 zNet) zNet ∧
      timeOnlySVDTruncate (by decide : 0 < 1) (by decide : 1 ≤ 2) (1 / 4) zTime (0, 0) =
        ψTime 0 ∧
      networkSVDTruncate (by decide : 0 < 1) (by decide : 1 ≤ 2) 0 zNet (0, 0, 0, 1) =
        ψNet 0 0 1 ∧
      (timeOnlyTrain (by decide : 0 < 1) (by decide : 1 ≤ 2) true true 1 (1 / 4) 1 (1 / 10)
        (1 / 4) (1 / 4) 2 2 1 1 (fun _ ↦ 1 / 10) (quadBarrierDeriv (1 / 4))
        (fun _ _ ↦ ysTime) μ₀Time).1 ∈ Set.Icc (1 / 4 : ℝ) 2 ∧
      (∀ u : Fin 2,
        (networkTrain (by decide : 0 < 1) (by decide : 1 ≤ 2) true true 1 (1 / 4) 1 (1 / 10) 0
          (fun _ ↦ 1 / 4) (fun _ ↦ 2) 2 1 1 (fun _ ↦ 1 / 10) (quadBarrierDeriv (1 / 4))
          (fun _ _ ↦ ysNet) μ₀Net).1 u ∈ Set.Icc (1 / 4 : ℝ) 2) := by
  let ysTime : Fin 1 → Fin (1 + 2) → Bool := fun _ i ↦ decide (i.1 = 1)
  let ysNet : Fin 1 → Fin (1 + 2) → Option (Fin 2) :=
    fun _ i ↦ if i.1 = 1 then some 0 else if i.1 = 2 then some 1 else none
  let ψTime : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let ψNet : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  refine ⟨ysTime, ysNet, ψTime, ψNet, ?_⟩
  dsimp only
  have hμTime_val : timeOnlyInitMu 1 ysTime = 1 / 2 := by
    rw [timeOnlyInitMu_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [ysTime, horizonIdx_val]
    norm_num
  have hμNet_val : ∀ u : Fin 2, networkInitMu 1 ysNet u = 1 / 2 := fun u ↦ by
    rw [networkInitMu_def, Fin.sum_univ_one, Fin.sum_univ_two]
    fin_cases u <;> norm_num [ysNet]
  have hpos_time : ∀ t : Fin 2,
      0 < timeOnlyParamIntensity (timeOnlyInitMu 1 ysTime) (ysTime 0)
        (stationaryEmbed (N := 2) ψTime) t := fun t ↦ by
    rw [timeOnlyParamIntensity_def, inner_timeOnlyEta_eq, hμTime_val]
    have hnn : 0 ≤ ∑ l : Fin 1,
        boolToReal (ysTime 0 (lagSourceIdx t l)) * stationaryEmbed (N := 2) ψTime (t, l) :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (boolToReal_nonneg _) (by simp [ψTime])
    linarith
  have hpos_net : ∀ (t : Fin 2) (v : Fin 2),
      0 < networkParamIntensity (networkInitMu 1 ysNet) (ysNet 0)
        (stationaryNetworkKernelVec (N := 2) ψNet) t v := fun t v ↦ by
    rw [networkParamIntensity_def, inner_networkEta_eq, hμNet_val v]
    have hnn : 0 ≤ ∑ l : Fin 1, ∑ u' : Fin 2,
        nodeIndicator (ysNet 0 ⟨(1 + t.1) - (l.1 + 1), by omega⟩) u' *
          stationaryNetworkKernelVec (N := 2) ψNet (t, l, u', v) :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun u' _ ↦
        mul_nonneg (nodeIndicator_nonneg _ _) (by simp [ψNet])
    linarith
  have hnorm_ψ : (1 / 4 : ℝ) < Real.sqrt ((2 - 1 + 1 : ℕ) : ℝ) * ‖ψTime‖ := by
    have h1 : ‖ψTime‖ = 1 := by
      have hsq : ‖ψTime‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; norm_num [ψTime]
      nlinarith [norm_nonneg ψTime]
    have h2 : ((2 - 1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [h1, h2, mul_one]; linarith
  refine ⟨timeOnlyInitMu_pos zero_lt_one ⟨0, 0, by simp [ysTime, horizonIdx_val]⟩,
    fun u ↦ by
      fin_cases u
      · exact networkInitMu_pos zero_lt_one ⟨0, 0, rfl⟩
      · exact networkInitMu_pos zero_lt_one ⟨0, 1, rfl⟩,
    hasDerivAt_timeOnlyTrajLogLikelihood_mu zero_lt_one _ _ _ hpos_time,
    fun u ↦ hasDerivAt_networkTrajectoryLogLikelihood_mu zero_lt_one _ _ _ u hpos_net,
    hasGradientAt_timeOnlySmoothnessPenalty 1 _,
    hasGradientAt_networkSmoothnessPenalty 1 _,
    timeOnlySVDTruncate_stationaryEmbed_middleChunk (by decide) (by decide) ψTime (Or.inr hnorm_ψ)
      0 0 (by decide) (by decide),
    networkSVDTruncate_stationary_middleChunk (by decide) (by decide) ψNet le_rfl 0 0 0 1
      (by decide) (by decide),
    ?_, ?_⟩
  · simp only [timeOnlyTrain, Fin.foldl_succ_last, Fin.foldl_zero, timeOnlyEpochStep]
    exact timeOnlyBatchStep_mu_mem_Icc _ _ _ _ _ _ _ _ _ _
      (by rw [hμTime_val]; exact ⟨by norm_num, by norm_num⟩)
      (bisectionApprox_mem_Icc (by norm_num) 2)
  · intro u
    simp only [networkTrain, Fin.foldl_succ_last, Fin.foldl_zero, networkEpochStep,
      networkBatchStep]
    exact convexBaselineUpdate_mem_Icc ⟨by norm_num, by norm_num⟩
      (by rw [hμNet_val u]; exact ⟨by norm_num, by norm_num⟩)
      (bisectionApprox_mem_Icc (by norm_num) 2)

end Witness

end Papers.arxiv_2411_02694
