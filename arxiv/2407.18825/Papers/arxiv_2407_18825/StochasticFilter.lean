module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time Implementation
   of Continuous-Time Linear-Quadratic Model Predictive Control", arXiv:2407.18825,
   https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Anders Hilmar Damm
   Christensen, Steen Hørsholt, John Bagterp Jørgensen, "Numerical Discrete-Time
   Implementation of Continuous-Time Linear-Quadratic Model Predictive Control",
   arXiv:2407.18825, https://arxiv.org/abs/2407.18825. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2407_18825/README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.SampledDataLQ.VanLoan
public import PaperLib.Probability.Filtering.KalmanRecursion

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists

/-!
# Stochastic Discretization, Stationary NS Kalman Filtering, and Multi-Step Prediction

Formalization of the stochastic discretization and Kalman filtering theory in Section 2.1 of
Zhanhao Zhang, Anders Hilmar Damm Christensen, Steen Hørsholt, and John Bagterp Jørgensen,
*"Numerical Discrete-Time Implementation of Continuous-Time Linear-Quadratic Model Predictive
Control"* (`arXiv:2407.18825`), under standard Lean axioms:

1. **$T_s$-scaled Van Loan process-noise covariance discretization**: exact representation
   $R_{ww} = \Phi_{22}(T_s)^\top \Phi_{12}(T_s)$ and positivity properties
   `ns_stochastic_discretization_vanLoan`, together with the explicit counterexample
   `ns_vanLoan_missing_samplingTime_counterexample` to the unscaled Van Loan formula printed in
   Section 2.1.
2. **Stationary Noise-Separation (NS) Kalman filter and DARE duality**: stochastic measurement
   residual `nsStochMeas`, innovation `nsInnovation` with deterministic cancellation
   `nsInnovation_cancel_deterministic`, posterior update `nsKalmanFilterUpdate`, repaired
   innovation covariance `nsInnovCov` ($R_e = C^s P^s (C^s)^\top + R_{vv}$), Kalman gain
   `nsKalmanGain` ($K_{fx} = P^s (C^s)^\top R_e^{-1}$), stationary DARE predicate
   `IsStationaryKalmanDARE`, exact transpose duality
   `isStationaryKalmanDARE_iff_isStabilizingDARE_transpose`, and existence/uniqueness
   `existsUnique_isStationaryKalmanDARE`.
3. **Multi-step open-loop stochastic prediction and swapped-covariance counterexample**:
   `nsStochStatePred`, `nsStochOutputPred`, `nsCombinedOutputPred`, second-moment innovation
   covariance identity `vecCov_nsInnovation_eq_nsInnovCov`, and full Gaussian/second-order
   counterexample `ns_swapped_kalman_cov_counterexample` to the swapped $(R_{ww}, R_{vv})$
   formulas printed in Section 2.1.

## Main declarations

- `Papers.arxiv_2407_18825.ns_stochastic_discretization_vanLoan`,
  `Papers.arxiv_2407_18825.ns_vanLoan_missing_samplingTime_counterexample`.
- `Papers.arxiv_2407_18825.nsStochMeas`, `Papers.arxiv_2407_18825.nsInnovation`,
  `Papers.arxiv_2407_18825.nsInnovation_cancel_deterministic`,
  `Papers.arxiv_2407_18825.nsKalmanFilterUpdate`, `Papers.arxiv_2407_18825.nsInnovCov`,
  `Papers.arxiv_2407_18825.nsKalmanGain`,
  `Papers.arxiv_2407_18825.riccatiStep_transpose_eq_kalmanCovarianceStep`,
  `Papers.arxiv_2407_18825.IsStationaryKalmanDARE`,
  `Papers.arxiv_2407_18825.isStationaryKalmanDARE_iff_isStabilizingDARE_transpose`,
  `Papers.arxiv_2407_18825.existsUnique_isStationaryKalmanDARE_of_transpose`,
  `Papers.arxiv_2407_18825.existsUnique_isStationaryKalmanDARE`,
  `Papers.arxiv_2407_18825.vecCov_nsInnovation_eq_nsInnovCov`.
- `Papers.arxiv_2407_18825.nsStochStatePred`, `Papers.arxiv_2407_18825.nsStochStatePred_succ`,
  `Papers.arxiv_2407_18825.nsStochOutputPred`, `Papers.arxiv_2407_18825.nsCombinedOutputPred`,
  `Papers.arxiv_2407_18825.ns_swapped_kalman_cov_counterexample`.

## Source correspondence

Compiled source in `arXiv:2407.18825` (`NumericalMethods_ZHAZ.tex`):
- `\label{eq:ns-StochasticModel}`, and Van Loan display (lines 109–113):
  `ns_stochastic_discretization_vanLoan`, `ns_vanLoan_missing_samplingTime_counterexample`.
- `\label{eq:NS-KalmanFilter}`, `\label{eq:ns-predictionProcess}`: `nsStochMeas`,
  `nsInnovation`, `nsInnovation_cancel_deterministic`, `nsKalmanFilterUpdate`, `nsInnovCov`,
  `nsKalmanGain`, `IsStationaryKalmanDARE`, `existsUnique_isStationaryKalmanDARE`,
  `nsStochStatePred`, `nsStochOutputPred`, `nsCombinedOutputPred`,
  `ns_swapped_kalman_cov_counterexample`.

## Formalization Notes

1. **Sampling-time factor in the Van Loan exponential** (`NumericalMethods_ZHAZ.tex`, lines
   110–113): omits $T_s$ (and prints $\Phi_{21}$ for $\Phi_{22}$). Repaired in
   `ns_stochastic_discretization_vanLoan`; refuted in
   `ns_vanLoan_missing_samplingTime_counterexample`.
2. **Transposed noise covariances $R_{ww}$ and $R_{vv}$ in the Kalman innovation covariance and
   DARE**: swaps process
   covariance $R_{ww}$ with measurement covariance $R_{vv}$. Repaired in `nsInnovCov` and
   `IsStationaryKalmanDARE`; refuted in `ns_swapped_kalman_cov_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18825

open MeasureTheory Filter Dynamics ProbabilityTheory PaperLib PaperLib.Dynamics
open scoped Matrix Topology

section StochasticVanLoan

/-- Repaired $T_s$-scaled Van Loan block-exponential representation and positivity of
$R_{ww} = \mathrm{sampledProcessCov}(A_c^s, B_c^s, T_s)$. -/
theorem ns_stochastic_discretization_vanLoan {ns nw : Type*}
    [Fintype ns] [DecidableEq ns] [Fintype nw]
    (Ac_s : Matrix ns ns ℝ) (Bc_s : Matrix ns nw ℝ) {Ts : ℝ} (hTs : 0 ≤ Ts) :
    (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) Ts).toBlocks₂₂ᵀ = zohStateMat Ac_s Ts ∧
      sampledProcessCov Ac_s Bc_s Ts =
        (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) Ts).toBlocks₂₂ᵀ *
          (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) Ts).toBlocks₁₂ ∧
      (sampledProcessCov Ac_s Bc_s Ts).IsSymm ∧ (sampledProcessCov Ac_s Bc_s Ts).PosSemidef ∧
      (Matrix.IsControllable Ac_s Bc_s → 0 < Ts → (sampledProcessCov Ac_s Bc_s Ts).PosDef) :=
  ⟨Matrix.transpose_vanLoanExp_toBlocks₂₂_eq_zohStateMat Ac_s (Bc_s * Bc_sᵀ) Ts,
    sampledProcessCov_eq_vanLoanExp Ac_s Bc_s Ts, isSymm_sampledProcessCov Ac_s Bc_s Ts,
    posSemidef_sampledProcessCov Ac_s Bc_s hTs,
    fun hctrl hpos ↦ posDef_sampledProcessCov_of_isControllable hctrl hpos⟩

/-- **Counterexample to the unscaled Van Loan display in Section 2.1**: on $A_c^s = -I_1$,
$B_c^s = I_1$, $C_c^s = I_1$ at $T_s = 2 > 0$, omitting $T_s$ fails to equal $R_{ww}$, whereas
scaling by $T_s$ holds for every $T_s \in \mathbb{R}$. -/
theorem ns_vanLoan_missing_samplingTime_counterexample :
    let Ac_s : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Bc_s : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cc_s : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ts : ℝ := 2
    0 < Ts ∧ (zohStateMat Ac_s Ts).IsSchurStable ∧ Matrix.IsControllable Ac_s Bc_s ∧
      Matrix.IsObservable Ac_s Cc_s ∧ (sampledProcessCov Ac_s Bc_s Ts).PosDef ∧
      (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) 1).toBlocks₂₂ᵀ *
          (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) 1).toBlocks₁₂ ≠
        sampledProcessCov Ac_s Bc_s Ts ∧
      ∀ h : ℝ, (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) h).toBlocks₂₂ᵀ *
          (Matrix.vanLoanExp Ac_s (Bc_s * Bc_sᵀ) h).toBlocks₁₂ =
        sampledProcessCov Ac_s Bc_s h := by
  intro Ac_s Bc_s Cc_s Ts
  have hTs_pos : (0 : ℝ) < Ts := by norm_num [Ts]
  have hAd_eq : zohStateMat Ac_s Ts = Real.exp (-2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h1 := zohStateMat_fin_one_neg_smul 1 2
    ext i j; fin_cases i; fin_cases j; simpa [Ac_s, Ts] using congr_fun (congr_fun h1 0) 0
  have hschur : (zohStateMat Ac_s Ts).IsSchurStable := by
    rw [hAd_eq]; refine Matrix.isSchurStable_smul_one ?_
    rw [abs_of_pos (Real.exp_pos (-2)), Real.exp_lt_one_iff]; norm_num
  have hctrl : Matrix.IsControllable Ac_s Bc_s :=
    Matrix.isControllable_iff_forall_exists_control.mpr fun x₀ xf ↦
      ⟨1, fun _ ↦ xf - Ac_s *ᵥ x₀, by simp [Bc_s]⟩
  have hobs : Matrix.IsObservable Ac_s Cc_s :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun _ hx ↦ by simpa [Cc_s] using hx 0
  have hB_ne : Bc_s ≠ 0 := fun h0 ↦ by
    have h00 : Bc_s 0 0 = 0 := by rw [h0]; rfl
    simp [Bc_s] at h00
  exact ⟨hTs_pos, hschur, hctrl, hobs, posDef_sampledProcessCov_of_isControllable hctrl hTs_pos,
    vanLoanExp_one_ne_sampledProcessCov_of_ne_one hB_ne (by norm_num [Ts]),
    fun h ↦ (sampledProcessCov_eq_vanLoanExp Ac_s Bc_s h).symm⟩

end StochasticVanLoan

section NSKalmanFilter

/-- Stochastic measurement residual $y^s_k = y_k - \hat z^d_k$. -/
def nsStochMeas {nz : Type*} (y zHat_d : nz → ℝ) : nz → ℝ := y - zHat_d

lemma nsStochMeas_def {nz : Type*} (y zHat_d : nz → ℝ) : nsStochMeas y zHat_d = y - zHat_d := rfl

@[simp, grind =] lemma nsStochMeas_apply {nz : Type*} (y zHat_d : nz → ℝ) (i : nz) :
    nsStochMeas y zHat_d i = y i - zHat_d i := rfl

@[simp, grind =] lemma nsStochMeas_self {nz : Type*} (z : nz → ℝ) : nsStochMeas z z = 0 :=
  sub_self z

/-- Noise-separated Kalman innovation $e_k = y^s_k - C^s \hat x^s_{k|k-1}$. -/
def nsInnovation {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (xHat_prior : ns → ℝ) (y_s : nz → ℝ) : nz → ℝ := y_s - Cs *ᵥ xHat_prior

lemma nsInnovation_def {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (xHat_prior : ns → ℝ) (y_s : nz → ℝ) :
    nsInnovation Cs xHat_prior y_s = y_s - Cs *ᵥ xHat_prior := rfl

@[simp, grind =] lemma nsInnovation_apply {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (xHat_prior : ns → ℝ) (y_s : nz → ℝ) (i : nz) :
    nsInnovation Cs xHat_prior y_s i = y_s i - (Cs *ᵥ xHat_prior) i := rfl

/-- **Deterministic cancellation in `nsInnovation`**: subtracting $z^d_k$ from
$y_k = z^d_k + C^s x^s_k + v_k$ leaves $C^s(x^s_k - \hat x^s_{k|k-1}) + v_k$. -/
theorem nsInnovation_cancel_deterministic {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (z_d v : nz → ℝ) (x_s xHat_prior : ns → ℝ) :
    nsInnovation Cs xHat_prior (nsStochMeas (z_d + Cs *ᵥ x_s + v) z_d) =
      Cs *ᵥ (x_s - xHat_prior) + v := by
  ext i
  simp only [nsInnovation_apply, nsStochMeas_apply, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
  ring

/-- Posterior stochastic state estimate update $\hat x^s_{k|k} = \hat x^s_{k|k-1} + K_{fx} e_k$. -/
def nsKalmanFilterUpdate {ns nz : Type*} [Fintype nz]
    (xHat_prior : ns → ℝ) (Kfx : Matrix ns nz ℝ) (e : nz → ℝ) : ns → ℝ := xHat_prior + Kfx *ᵥ e

lemma nsKalmanFilterUpdate_def {ns nz : Type*} [Fintype nz]
    (xHat_prior : ns → ℝ) (Kfx : Matrix ns nz ℝ) (e : nz → ℝ) :
    nsKalmanFilterUpdate xHat_prior Kfx e = xHat_prior + Kfx *ᵥ e := rfl

@[simp, grind =] lemma nsKalmanFilterUpdate_apply {ns nz : Type*} [Fintype nz]
    (xHat_prior : ns → ℝ) (Kfx : Matrix ns nz ℝ) (e : nz → ℝ) (i : ns) :
    nsKalmanFilterUpdate xHat_prior Kfx e i = xHat_prior i + (Kfx *ᵥ e) i := rfl

@[simp, grind =] lemma nsKalmanFilterUpdate_zero_innov {ns nz : Type*} [Fintype nz]
    (xHat_prior : ns → ℝ) (Kfx : Matrix ns nz ℝ) :
    nsKalmanFilterUpdate xHat_prior Kfx 0 = xHat_prior := by simp [nsKalmanFilterUpdate]

/-- Repaired stationary NS innovation covariance $R_e = C^s P^s (C^s)^\top + R_{vv}$. -/
def nsInnovCov {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) : Matrix nz nz ℝ :=
  kalmanInnovCov Cs Rvv Ps

lemma nsInnovCov_def {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) :
    nsInnovCov Cs Rvv Ps = kalmanInnovCov Cs Rvv Ps := rfl

@[simp, grind =] lemma nsInnovCov_apply {ns nz : Type*} [Fintype ns]
    (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) (i j : nz) :
    nsInnovCov Cs Rvv Ps i j = (Cs * Ps * Csᵀ + Rvv) i j := rfl

section GainAndDARE
variable {ns nz : Type*} [Fintype ns] [Fintype nz] [DecidableEq nz]

/-- Repaired stationary NS Kalman filter gain $K_{fx} = P^s (C^s)^\top R_e^{-1}$. -/
noncomputable def nsKalmanGain
    (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) : Matrix ns nz ℝ :=
  kalmanFilterGain Cs Rvv Ps

lemma nsKalmanGain_def (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) :
    nsKalmanGain Cs Rvv Ps = kalmanFilterGain Cs Rvv Ps := rfl

@[simp, grind =] lemma nsKalmanGain_apply
    (Cs : Matrix nz ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) (i : ns) (j : nz) :
    nsKalmanGain Cs Rvv Ps i j = (Ps * Csᵀ * (Cs * Ps * Csᵀ + Rvv)⁻¹) i j := rfl

/-- Kalman–LQR operator duality between `Matrix.riccatiStep` and `kalmanCovarianceStep`. -/
theorem riccatiStep_transpose_eq_kalmanCovarianceStep (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (Rww : Matrix ns ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) :
    Matrix.riccatiStep Asᵀ Csᵀ Rww Rvv Ps = kalmanCovarianceStep As Cs Rww Rvv Ps := by
  rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, kalmanCovarianceStep_def,
    Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm Rww, add_comm Rvv]
  simp only [Matrix.mul_assoc]

end GainAndDARE

section StationaryDARE
variable {ns nz : Type*} [Fintype ns] [DecidableEq ns] [Fintype nz] [DecidableEq nz]

/-- **Stationary stabilizing NS Kalman DARE predicate**: $P^s \succeq 0$ solves
`kalmanCovarianceStep As Cs Rww Rvv Ps = Ps` with Schur-stable $A^s - A^s K_{fx} C^s$. -/
def IsStationaryKalmanDARE (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (Rww : Matrix ns ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) : Prop :=
  Ps.PosSemidef ∧ (As - As * nsKalmanGain Cs Rvv Ps * Cs).IsSchurStable ∧
    kalmanCovarianceStep As Cs Rww Rvv Ps = Ps

lemma isStationaryKalmanDARE_def (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (Rww : Matrix ns ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) :
    IsStationaryKalmanDARE As Cs Rww Rvv Ps =
      (Ps.PosSemidef ∧ (As - As * nsKalmanGain Cs Rvv Ps * Cs).IsSchurStable ∧
        kalmanCovarianceStep As Cs Rww Rvv Ps = Ps) := rfl

@[simp, grind =] lemma isStationaryKalmanDARE_iff (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (Rww : Matrix ns ns ℝ) (Rvv : Matrix nz nz ℝ) (Ps : Matrix ns ns ℝ) :
    IsStationaryKalmanDARE As Cs Rww Rvv Ps ↔
      Ps.PosSemidef ∧ (As - As * nsKalmanGain Cs Rvv Ps * Cs).IsSchurStable ∧
        kalmanCovarianceStep As Cs Rww Rvv Ps = Ps := Iff.rfl

/-- Exact transpose duality between `IsStationaryKalmanDARE` and `Matrix.IsStabilizingDARE`. -/
theorem isStationaryKalmanDARE_iff_isStabilizingDARE_transpose
    (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ) (Rww : Matrix ns ns ℝ)
    {Rvv : Matrix nz nz ℝ} (hRvv : Rvv.IsSymm) (Ps : Matrix ns ns ℝ) :
    IsStationaryKalmanDARE As Cs Rww Rvv Ps ↔
      Matrix.IsStabilizingDARE Asᵀ Csᵀ Rww Rvv Ps := by
  have hcl_of_psd : Ps.PosSemidef →
      (Asᵀ - Csᵀ * Matrix.lqrGain Asᵀ Csᵀ Rvv Ps)ᵀ = As - As * nsKalmanGain Cs Rvv Ps * Cs :=
    fun hPs ↦ by
      have hPs_symm : Ps.IsSymm := hPs.isHermitian.isSymm
      have hS_symm : (Cs * Ps * Csᵀ + Rvv).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hPs_symm.eq, hRvv.eq, Matrix.mul_assoc]
      have hgainT : (Matrix.lqrGain Asᵀ Csᵀ Rvv Ps)ᵀ = As * nsKalmanGain Cs Rvv Ps := by
        rw [Matrix.lqrGain_def, Matrix.lqrControlHessian_def, nsKalmanGain_def,
          kalmanFilterGain_def, Matrix.transpose_transpose, add_comm Rvv, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPs_symm.eq,
          Matrix.transpose_nonsing_inv, hS_symm.eq]
        simp only [Matrix.mul_assoc]
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hgainT]
  rw [isStationaryKalmanDARE_iff, Matrix.isStabilizingDARE_iff,
    riccatiStep_transpose_eq_kalmanCovarianceStep]
  refine ⟨fun ⟨hPs, hschur, hdare⟩ ↦ ⟨hPs, hdare, ?_⟩,
    fun ⟨hPs, hdare, hschur⟩ ↦ ⟨hPs, ?_, hdare⟩⟩
  · rwa [← Matrix.isSchurStable_transpose_iff, hcl_of_psd hPs]
  · rwa [← hcl_of_psd hPs, Matrix.isSchurStable_transpose_iff]

/-- **Existence and uniqueness of the stationary stabilizing Kalman covariance (dual form)**. -/
theorem existsUnique_isStationaryKalmanDARE_of_transpose {nw : Type*} [Fintype nw]
    {As : Matrix ns ns ℝ} {Cs : Matrix nz ns ℝ} {Ww : Matrix nw ns ℝ} {Rvv : Matrix nz nz ℝ}
    (hRvv : Rvv.PosDef) (hstab : Matrix.IsStabilizable Asᵀ Csᵀ)
    (hdet : Matrix.IsDetectable Asᵀ Ww) :
    ∃! Ps : Matrix ns ns ℝ, IsStationaryKalmanDARE As Cs (Wwᵀ * Ww) Rvv Ps := by
  simp_rw [isStationaryKalmanDARE_iff_isStabilizingDARE_transpose As Cs (Wwᵀ * Ww)
    hRvv.isHermitian.isSymm]
  exact Matrix.existsUnique_isStabilizingDARE hRvv hstab hdet

/-- **Existence and uniqueness of the stationary stabilizing Kalman covariance (primal form)** when
$R_{vv} \succ 0$, $(A^s, C^s)$ is detectable, and $(A^s, G_w)$ is stabilizable. -/
theorem existsUnique_isStationaryKalmanDARE {nw : Type*} [Fintype nw]
    {As : Matrix ns ns ℝ} {Cs : Matrix nz ns ℝ} {Gw : Matrix ns nw ℝ} {Rvv : Matrix nz nz ℝ}
    (hRvv : Rvv.PosDef) (hdet : Matrix.IsDetectable As Cs) (hstab : Matrix.IsStabilizable As Gw) :
    ∃! Ps : Matrix ns ns ℝ, IsStationaryKalmanDARE As Cs (Gw * Gwᵀ) Rvv Ps := by
  have hstab' : Matrix.IsStabilizable Asᵀ Csᵀ :=
    Matrix.isStabilizable_iff_isDetectable_transpose.mpr
      (by simpa [Matrix.transpose_transpose] using hdet)
  have hdet' : Matrix.IsDetectable Asᵀ Gwᵀ :=
    Matrix.isDetectable_iff_isStabilizable_transpose.mpr
      (by simpa [Matrix.transpose_transpose] using hstab)
  simpa [Matrix.transpose_transpose] using
    existsUnique_isStationaryKalmanDARE_of_transpose hRvv hstab' hdet'

end StationaryDARE

/-- Second-moment identity for `nsInnovCov` on uncorrelated $L^2(P)$ vectors. -/
theorem vecCov_nsInnovation_eq_nsInnovCov {Ω ns nz : Type*} [MeasurableSpace Ω]
    [Fintype ns] {P : Measure Ω} [IsFiniteMeasure P] (Cs : Matrix nz ns ℝ)
    {err : Ω → ns → ℝ} {v : Ω → nz → ℝ} (herr : ∀ i, MemLp (fun ω ↦ err ω i) 2 P)
    (hv : ∀ j, MemLp (fun ω ↦ v ω j) 2 P) (huncorr : IsVecUncorrelated P err v) :
    vecCov P (fun ω ↦ Cs *ᵥ err ω + v ω) = nsInnovCov Cs (vecCov P v) (vecCov P err) := by
  rw [vecCov_add_of_isVecUncorrelated (memLp_mulVec Cs herr) hv
    (isVecUncorrelated_mulVec_left herr hv huncorr Cs), vecCov_mulVec Cs herr,
    nsInnovCov_def, kalmanInnovCov_def]

section Prediction
variable {ns nz : Type*} [Fintype ns] [DecidableEq ns]

/-- Multi-step open-loop stochastic state prediction $\hat x^s_{k+j|k} = (A^s)^j \hat x^s_{k|k}$. -/
def nsStochStatePred (As : Matrix ns ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) : ns → ℝ :=
  (As ^ j) *ᵥ xHat_post

lemma nsStochStatePred_def (As : Matrix ns ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) :
    nsStochStatePred As xHat_post j = (As ^ j) *ᵥ xHat_post := rfl

@[simp, grind =] lemma nsStochStatePred_zero (As : Matrix ns ns ℝ) (xHat_post : ns → ℝ) :
    nsStochStatePred As xHat_post 0 = xHat_post := by simp [nsStochStatePred]

/-- One-step prediction recurrence $\hat x^s_{k+j+1|k} = A^s \hat x^s_{k+j|k}$. -/
@[simp, grind =] theorem nsStochStatePred_succ
    (As : Matrix ns ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) :
    nsStochStatePred As xHat_post (j + 1) = As *ᵥ nsStochStatePred As xHat_post j := by
  rw [nsStochStatePred_def, nsStochStatePred_def, pow_succ', Matrix.mulVec_mulVec]

/-- Multi-step stochastic output prediction $\hat z^s_{k+j|k} = C^s \hat x^s_{k+j|k}$. -/
def nsStochOutputPred (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) :
    nz → ℝ := Cs *ᵥ nsStochStatePred As xHat_post j

lemma nsStochOutputPred_def
    (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) :
    nsStochOutputPred As Cs xHat_post j = Cs *ᵥ nsStochStatePred As xHat_post j := rfl

@[simp, grind =] lemma nsStochOutputPred_zero
    (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ) (xHat_post : ns → ℝ) :
    nsStochOutputPred As Cs xHat_post 0 = Cs *ᵥ xHat_post := by simp [nsStochOutputPred]

/-- Combined NS multi-step output prediction $\hat z_{k+j|k} = \hat z^d_{k+j|k} + \hat z^s_{k+j|k}$.
-/
def nsCombinedOutputPred (zHat_d : ℕ → nz → ℝ) (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (xHat_post : ns → ℝ) (j : ℕ) : nz → ℝ :=
  zHat_d j + nsStochOutputPred As Cs xHat_post j

lemma nsCombinedOutputPred_def (zHat_d : ℕ → nz → ℝ) (As : Matrix ns ns ℝ) (Cs : Matrix nz ns ℝ)
    (xHat_post : ns → ℝ) (j : ℕ) : nsCombinedOutputPred zHat_d As Cs xHat_post j =
      zHat_d j + nsStochOutputPred As Cs xHat_post j := rfl

@[simp, grind =] lemma nsCombinedOutputPred_apply (zHat_d : ℕ → nz → ℝ) (As : Matrix ns ns ℝ)
    (Cs : Matrix nz ns ℝ) (xHat_post : ns → ℝ) (j : ℕ) (i : nz) :
    nsCombinedOutputPred zHat_d As Cs xHat_post j i =
      zHat_d j i + nsStochOutputPred As Cs xHat_post j i := rfl

end Prediction

end NSKalmanFilter

section SwappedKalmanCounterexample

private lemma fin1_inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul (1 : Matrix (Fin 1) (Fin 1) ℝ) c (by simp), inv_one, invOf_eq_inv]

/-- **Counterexample to the transposed $(R_{ww}, R_{vv})$ Kalman formulas in Section 2.1**: on
`Fin 1` with Schur-stable $A^s = \frac{1}{2} I_1$, observable $C^s = I_1$, $R_{ww} = I_1 \succ 0$,
and $R_{vv} = 4 I_1 \succ 0$, there exist a probability space $(\Omega, P)$, a Gaussian and
second-order realization $(e_{\mathrm{prior}}, w, v)$, and the unique stationary stabilizing
covariance $P^s = (\sqrt{5} - 1) I_1$ refuting both literal swapped equations and demonstrating
strict posterior trace suboptimality of $K_{\mathrm{swap}}$. -/
theorem ns_swapped_kalman_cov_counterexample :
    let As : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Rww : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Rvv : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Ps : Matrix (Fin 1) (Fin 1) ℝ := (√5 - 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let K_swap : Matrix (Fin 1) (Fin 1) ℝ := kalmanFilterGain Cs Rww Ps
    As.IsSchurStable ∧ Matrix.IsObservable As Cs ∧ Rww.PosDef ∧ Rvv.PosDef ∧
      IsStationaryKalmanDARE As Cs Rww Rvv Ps ∧
      (∀ Q : Matrix (Fin 1) (Fin 1) ℝ, IsStationaryKalmanDARE As Cs Rww Rvv Q → Q = Ps) ∧
      Ps ≠ As * Ps * Asᵀ - As * Ps * Csᵀ * (Cs * Ps * Csᵀ + Rww)⁻¹ * Cs * Ps * Asᵀ + Rvv ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (err : Ω → Fin 1 → ℝ) (w v : ℕ → Ω → Fin 1 → ℝ),
        IsGaussianRealization 0 Ps (fun _ ↦ Rww) (fun _ ↦ Rvv) P err w v ∧
        IsSecondOrderRealization 0 Ps (fun _ ↦ Rww) (fun _ ↦ Rvv) P err w v ∧
        vecCov P (fun ω ↦ Cs *ᵥ err ω + v 0 ω) = Cs * vecCov P err * Csᵀ + Rvv ∧
        vecCov P (fun ω ↦ Cs *ᵥ err ω + v 0 ω) ≠ Cs * vecCov P err * Csᵀ + Rww ∧
        (vecCov P (fun ω ↦
            (1 - nsKalmanGain Cs Rvv Ps * Cs) *ᵥ err ω - nsKalmanGain Cs Rvv Ps *ᵥ v 0 ω)).trace <
          (vecCov P (fun ω ↦
            (1 - K_swap * Cs) *ᵥ err ω - K_swap *ᵥ v 0 ω)).trace := by
  intro As Cs Rww Rvv Ps K_swap
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  set p : ℝ := √5 - 1
  have hsqrt_gt2 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt3 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_sq : p ^ 2 = 4 - 2 * p := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hAs_schur : As.IsSchurStable := Matrix.isSchurStable_smul_one (by norm_num)
  have hobs : Matrix.IsObservable As Cs :=
    Matrix.isObservable_iff_forall_eq_zero.mpr fun _ hx ↦ by simpa [Cs] using hx 0
  have hRww_pd : Rww.PosDef := Matrix.PosDef.one
  have hRvv_pd : Rvv.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hPs_pd : Ps.PosDef := Matrix.PosDef.one.smul hp_pos
  have hp4_ne : p + 4 ≠ 0 := by dsimp [p]; linarith
  have hp1_ne : p + 1 ≠ 0 := by dsimp [p]; linarith
  have hPs_eq : Ps = p • I1 := rfl
  have hRe_eq : Cs * Ps * Csᵀ + Rvv = (p + 4) • I1 := by simp [Cs, Rvv, hPs_eq, I1, add_smul]
  have hRe_swap_eq : Cs * Ps * Csᵀ + Rww = (p + 1) • I1 := by
    rw [show Rww = (1 : ℝ) • I1 by simp [Rww, I1]]; simp [Cs, hPs_eq, I1, add_smul]
  have hdare_eq : kalmanCovarianceStep As Cs Rww Rvv Ps = Ps := by
    rw [kalmanCovarianceStep_def, hRe_eq, fin1_inv_smul_one hp4_ne,
      show Rww = (1 : ℝ) • I1 by simp [Rww, I1]]
    simp only [As, Cs, hPs_eq, I1, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, ← add_smul, ← sub_smul]
    congr 1; field_simp [hp4_ne]; nlinarith [hp_sq]
  have hcl_eq : As - As * nsKalmanGain Cs Rvv Ps * Cs = (2 / (p + 4) : ℝ) • I1 := by
    rw [nsKalmanGain_def, kalmanFilterGain_def, hRe_eq, fin1_inv_smul_one hp4_ne]
    simp only [As, Cs, hPs_eq, I1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
      smul_smul, ← sub_smul]; congr 1; field_simp [hp4_ne]; ring
  have hcl_schur : (As - As * nsKalmanGain Cs Rvv Ps * Cs).IsSchurStable := by
    rw [hcl_eq]; refine Matrix.isSchurStable_smul_one ?_
    rw [abs_of_pos (by dsimp [p]; positivity), div_lt_one (by dsimp [p]; linarith)]
    dsimp [p]; linarith
  have hdare : IsStationaryKalmanDARE As Cs Rww Rvv Ps :=
    (isStationaryKalmanDARE_iff As Cs Rww Rvv Ps).mpr ⟨hPs_pd.posSemidef, hcl_schur, hdare_eq⟩
  have huniq_ex := existsUnique_isStationaryKalmanDARE hRvv_pd hobs.isDetectable
    (hAs_schur.isStabilizable I1)
  rw [show I1 * I1ᵀ = Rww by simp [I1, Rww]] at huniq_ex
  have huniq : ∀ Q : Matrix (Fin 1) (Fin 1) ℝ, IsStationaryKalmanDARE As Cs Rww Rvv Q → Q = Ps :=
    fun Q hQ ↦ huniq_ex.unique hQ hdare
  have hswap_dare_ne :
      Ps ≠ As * Ps * Asᵀ - As * Ps * Csᵀ * (Cs * Ps * Csᵀ + Rww)⁻¹ * Cs * Ps * Asᵀ + Rvv :=
    fun heq ↦ by
      have hmat : As * Ps * Asᵀ - As * Ps * Csᵀ * (Cs * Ps * Csᵀ + Rww)⁻¹ * Cs * Ps * Asᵀ + Rvv =
          ((1 / 4 : ℝ) * p * (p + 1)⁻¹ + 4) • I1 := by
        rw [hRe_swap_eq, fin1_inv_smul_one hp1_ne]
        simp only [As, Cs, Rvv, hPs_eq, I1, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.mul_one, Matrix.mul_smul, smul_smul, ← sub_smul, ← add_smul]
        congr 1; field_simp [hp1_ne]; ring
      have htr := congrArg Matrix.trace (hPs_eq ▸ heq.trans hmat)
      simp only [I1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
        smul_eq_mul, mul_one] at htr
      have hnn : 0 ≤ (1 / 4 : ℝ) * p * (p + 1)⁻¹ := by positivity
      dsimp [p] at htr; linarith
  have hCov : IsWellPosedStateSpaceCov Ps (fun _ ↦ Rww) (fun _ ↦ Rvv) :=
    (isWellPosedStateSpaceCov_iff Ps (fun _ ↦ Rww) (fun _ ↦ Rvv)).mpr
      ⟨hPs_pd.posSemidef, fun _ ↦ hRww_pd.posSemidef, fun _ ↦ hRvv_pd⟩
  let μFam : Unit ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 1))
    | Sum.inl () => multivariateGaussian 0 Ps | Sum.inr (Sum.inl _) => multivariateGaussian 0 Rww
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 Rvv
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, _, hX_law, hX_ind, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ EuclideanSpace ℝ (Fin 1)) μFam
  let err : Ω → Fin 1 → ℝ := fun ω ↦ (X (Sum.inl ()) ω).ofLp
  let w : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inl k)) ω).ofLp
  let v : ℕ → Ω → Fin 1 → ℝ := fun k ω ↦ (X (Sum.inr (Sum.inr k)) ω).ofLp
  have hGauss : IsGaussianRealization 0 Ps (fun _ ↦ Rww) (fun _ ↦ Rvv) P err w v := by
    rw [isGaussianRealization_iff]
    refine ⟨by simpa [err, μFam] using hX_law (Sum.inl ()),
      fun k ↦ by simpa [w, μFam] using hX_law (Sum.inr (Sum.inl k)),
      fun k ↦ by simpa [v, μFam] using hX_law (Sum.inr (Sum.inr k)), ?_⟩
    let g : (idx : Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 1) → ShockSpace (Fin 1) (Fin 1) (Fin 1) idx
      | Sum.inl _ => WithLp.ofLp | Sum.inr (Sum.inl _) => WithLp.ofLp
      | Sum.inr (Sum.inr _) => WithLp.ofLp
    have hg_meas : ∀ idx, Measurable (g idx) := by
      rintro (_ | _ | _) <;> exact (PiLp.continuous_ofLp 2 _).measurable
    convert hX_ind.comp g hg_meas using 1; ext idx; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  have hSec := hGauss.isSecondOrderRealization hCov
  obtain ⟨herr_lp, _, hv_lp, _, _, _, herr_cov, _, hv_cov, _, h_ev, _, _, _⟩ :=
    (isSecondOrderRealization_iff 0 Ps (fun _ ↦ Rww) (fun _ ↦ Rvv) P err w v).mp hSec
  have hinnov_cov : vecCov P (fun ω ↦ Cs *ᵥ err ω + v 0 ω) = Cs * vecCov P err * Csᵀ + Rvv := by
    rw [vecCov_nsInnovation_eq_nsInnovCov Cs herr_lp (hv_lp 0) (h_ev 0), hv_cov 0,
      nsInnovCov_def, kalmanInnovCov_def]
  have hinnov_ne : vecCov P (fun ω ↦ Cs *ᵥ err ω + v 0 ω) ≠ Cs * vecCov P err * Csᵀ + Rww :=
    fun heq ↦ by
      have h00 := congr_fun (congr_fun (hinnov_cov.symm.trans heq) 0) 0
      simp [Matrix.add_apply, Rvv, Rww] at h00
  have hpost_cov : ∀ L : Matrix (Fin 1) (Fin 1) ℝ,
      vecCov P (fun ω ↦ (1 - L * Cs) *ᵥ err ω - L *ᵥ v 0 ω) =
        (1 - L * Cs) * Ps * (1 - L * Cs)ᵀ + L * Rvv * Lᵀ := fun L ↦ by
    have he1 := memLp_mulVec (1 - L * Cs) herr_lp
    have he2 : ∀ i, MemLp (fun ω ↦ ((-L) *ᵥ v 0 ω) i) 2 P := memLp_mulVec (-L) (hv_lp 0)
    have huncorr := isVecUncorrelated_mulVec_right he1 (hv_lp 0)
      (isVecUncorrelated_mulVec_left herr_lp (hv_lp 0) (h_ev 0) (1 - L * Cs)) (-L)
    rw [show (fun ω ↦ (1 - L * Cs) *ᵥ err ω - L *ᵥ v 0 ω) =
        fun ω ↦ (1 - L * Cs) *ᵥ err ω + (-L) *ᵥ v 0 ω by
      funext ω; rw [Matrix.neg_mulVec, sub_eq_add_neg],
      vecCov_add_of_isVecUncorrelated he1 he2 huncorr, vecCov_mulVec (1 - L * Cs) herr_lp,
      vecCov_mulVec (-L) (hv_lp 0), herr_cov, hv_cov 0, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hmse_lt :
      (vecCov P (fun ω ↦
          (1 - nsKalmanGain Cs Rvv Ps * Cs) *ᵥ err ω - nsKalmanGain Cs Rvv Ps *ᵥ v 0 ω)).trace <
        (vecCov P (fun ω ↦ (1 - K_swap * Cs) *ᵥ err ω - K_swap *ᵥ v 0 ω)).trace := by
    rw [hpost_cov (nsKalmanGain Cs Rvv Ps), hpost_cov K_swap, nsKalmanGain_def,
      ← kalmanMeasUpdateCov_eq_joseph Cs hPs_pd.posSemidef hRvv_pd,
      joseph_completion_of_squares Cs hPs_pd.posSemidef hRvv_pd K_swap]
    have hdiff_eq : K_swap - kalmanFilterGain Cs Rvv Ps =
        (p * (p + 1)⁻¹ - p * (p + 4)⁻¹) • I1 := by
      dsimp only [K_swap]
      rw [kalmanFilterGain_def, kalmanFilterGain_def, hRe_swap_eq, hRe_eq,
        fin1_inv_smul_one hp1_ne, fin1_inv_smul_one hp4_ne]
      simp only [Cs, hPs_eq, I1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
        smul_smul, ← sub_smul]; congr 1; ring
    have hd_ne : p * (p + 1)⁻¹ - p * (p + 4)⁻¹ ≠ 0 := fun h0 ↦ by
      field_simp [hp1_ne, hp4_ne] at h0; nlinarith [hp_pos]
    rw [Matrix.trace_add, lt_add_iff_pos_right, kalmanInnovCov_def, hRe_eq, hdiff_eq]
    simp only [I1, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
    nlinarith [sq_pos_of_ne_zero hd_ne, hp_pos]
  exact ⟨hAs_schur, hobs, hRww_pd, hRvv_pd, hdare, huniq, hswap_dare_ne,
    Ω, mΩ, P, hP, err, w, v, hGauss, hSec, hinnov_cov, hinnov_ne, hmse_lt⟩

end SwappedKalmanCounterexample

end Papers.arxiv_2407_18825
