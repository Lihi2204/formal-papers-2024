module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rand Asswad, Eugenio Cinquemani, Jean-Luc
   Gouzé, "Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent
   reporter measurements", arXiv:2404.16649, https://arxiv.org/abs/2404.16649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16649.MonodAndEquilibria
public import PaperLib.Optimization.Control.ZeroOrderHold
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.Filtering.InnovationLikelihood

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservation Kalman Filter (CKF) Pipeline, LTV Reformulation, and Discretization

This module formalizes Subsections 3.2–3.3 and Subsections 4.1–4.2 of Asswad, Cinquemani, and
Gouzé (`arXiv:2404.16649`):

1. **Discrete Kalman update and Maximum Likelihood objective (`\eqref{eq:ML_pb}`,
   `\eqref{eq:kalman_discrete}`)**: `kfInnovation`, `kfInnovationCov`, `kfGain`,
   `kfPredictState`, `mlLogLikelihood`, `mlNegLogLikelihood`, and nonnegativity of the Mahalanobis
   quadratic form for positive-definite innovation covariance, built directly on the canonical
   `ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`, and
   `ProbabilityTheory.gaussianInnovLogLikelihood` operators.
2. **Open-loop conservation detector (`\eqref{eq:sig1}`) and pre-smoothing
   (`\eqref{eq:presmooth}`)**: `sigma1Detector`, exponential convergence to `s_{\mathrm{in}}`,
   exact tracking error decay `sigma1Detector_sub_conservation`, double-integrator matrices
   `presmoothDriftMat`, `presmoothNoiseVec`, nilpotency `presmoothDriftMat_sq`, and closed-form
   exponential.
3. **Growth-rate pre-estimation, LTV reformulation (`\eqref{eq:sigma_model}`), and `Q(t)` tuning
   (`\eqref{eq:lin_approx}`)**: `substratePreEstimate`, `growthPreEstimate`, exact algebraic
   decomposition `fluoRhs_eq_ckfLtv`, Taylor remainder bound `monodRate_linearization_bound`, and
   equilibrium process-noise variance `ckfProcessNoiseCov`.
4. **Asymptotic LTI matrix `A`, nilpotent-like algebra, and matrix exponential
   `F(\tau) = e^{A\tau}`**: `ckfAsympMat` (`A`), left-annihilation
   `ckfAsympMat_mul_fluoStoichMat` (`A N = 0`), quadratic relation `ckfAsympMat_sq` (`A^2 = -d A`),
   closed-form exponential `exp_smul_ckfAsympMat` (`e^{A\tau} = I + \frac{1 - e^{-d\tau}}{d} A`),
   stoichiometric invariance `exp_smul_ckfAsympMat_mul_fluoStoichMat` (`e^{A\tau} N = N`), and
   explicit entrywise state-transition matrix `ckfTransitionMat`.

## Main declarations

- `Papers.arxiv_2404_16649.kfInnovation`, `Papers.arxiv_2404_16649.kfInnovationCov`,
  `Papers.arxiv_2404_16649.kfGain`, `Papers.arxiv_2404_16649.kfPredictState`,
  `Papers.arxiv_2404_16649.mlLogLikelihood`, `Papers.arxiv_2404_16649.mlNegLogLikelihood`,
  `Papers.arxiv_2404_16649.mlNegLogLikelihood_eq_of_posDef`.
- `Papers.arxiv_2404_16649.sigma1Detector`,
  `Papers.arxiv_2404_16649.tendsto_sigma1Detector`,
  `Papers.arxiv_2404_16649.sigma1Detector_sub_conservation`,
  `Papers.arxiv_2404_16649.presmoothDriftMat`,
  `Papers.arxiv_2404_16649.exp_smul_presmoothDriftMat`.
- `Papers.arxiv_2404_16649.substratePreEstimate`,
  `Papers.arxiv_2404_16649.growthPreEstimate`,
  `Papers.arxiv_2404_16649.ckfLtvMat`,
  `Papers.arxiv_2404_16649.ckfInflowVec`,
  `Papers.arxiv_2404_16649.fluoRhs_eq_ckfLtv`,
  `Papers.arxiv_2404_16649.ckfProcessNoiseCov`.
- `Papers.arxiv_2404_16649.ckfAsympMat`,
  `Papers.arxiv_2404_16649.ckfAsympMat_mul_fluoStoichMat`,
  `Papers.arxiv_2404_16649.ckfAsympMat_sq`,
  `Papers.arxiv_2404_16649.exp_smul_ckfAsympMat`,
  `Papers.arxiv_2404_16649.exp_smul_ckfAsympMat_mul_fluoStoichMat`,
  `Papers.arxiv_2404_16649.ckfTransitionMat`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2404.16649`):
- : `kfInnovation`, `kfInnovationCov`, `mlLogLikelihood`, `mlNegLogLikelihood`.
- , : `sigma1Detector`, `presmoothDriftMat`,
  `presmoothNoiseVec`, `presmoothOutputMat`.
- , : `ckfLtvMat`, `ckfInflowVec`,
  `fluoRhs_eq_ckfLtv`, `ckfProcessNoiseGain`, `ckfProcessNoiseCov`.
- Subsection 4.3 (`main.tex:558–582`): `ckfAsympMat`, `ckfAsympMat_mul_fluoStoichMat`,
  `ckfAsympMat_sq`, `exp_smul_ckfAsympMat`, `exp_smul_ckfAsympMat_mul_fluoStoichMat`,
  `ckfTransitionMat`.

## Notation note

Note that in `main.tex:578`, the integral formula for `b_k` prints `t_k` instead of `t` inside
`\int_{\mathcal{T}_k} \exp(A(t_{k+1} - t_k))\,dt\,b` (cf. `main.tex:569`, which has the
correct `\int_{\mathcal{T}_k} e^{A(t_{k+1} - t)} b\,dt`). Here we use the standard ZOH input
integral `Dynamics.zohInputMat` from `PaperLib.Optimization.Control.ZeroOrderHold`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2404_16649

noncomputable section

/-! ### 1. Discrete Kalman Recursion and Maximum Likelihood Objective (`\eqref{eq:ML_pb}`) -/

section KalmanML

/-- Measurement innovation residual `e_k = y_k - C_k \hat{x}_{k|k-1}`. -/
def kfInnovation {n p : ℕ} (yk : Fin p → ℝ) (Ck : Matrix (Fin p) (Fin n) ℝ)
    (xhat : Fin n → ℝ) : Fin p → ℝ :=
  yk - Ck *ᵥ xhat

/-- Innovation covariance matrix `S_k = C_k P_{k|k-1} C_kᵀ + R_k`, instantiated via
`ProbabilityTheory.kalmanInnovCov`. -/
def kfInnovationCov {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Ck : Matrix (Fin p) (Fin n) ℝ) (Rk : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ProbabilityTheory.kalmanInnovCov Ck Rk P

/-- Definitional formula for `kfInnovationCov`. -/
theorem kfInnovationCov_def {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Ck : Matrix (Fin p) (Fin n) ℝ) (Rk : Matrix (Fin p) (Fin p) ℝ) :
    kfInnovationCov P Ck Rk = Ck * P * Ckᵀ + Rk := rfl

/-- Discrete-time Kalman predictor gain `K_k = F_k P_{k|k-1} C_kᵀ S_k⁻¹` (`main.tex:594`),
expressed via the canonical filter gain `ProbabilityTheory.kalmanFilterGain`. -/
def kfGain {n p : ℕ} (Fk : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Ck : Matrix (Fin p) (Fin n) ℝ) (Rk : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Fk * ProbabilityTheory.kalmanFilterGain Ck Rk P

/-- Matrix-product expansion of `kfGain`. -/
theorem kfGain_def {n p : ℕ} (Fk : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Ck : Matrix (Fin p) (Fin n) ℝ) (Rk : Matrix (Fin p) (Fin p) ℝ) :
    kfGain Fk P Ck Rk = Fk * P * Ckᵀ * (kfInnovationCov P Ck Rk)⁻¹ := by
  rw [kfGain, ProbabilityTheory.kalmanFilterGain_def, kfInnovationCov_def]
  simp only [Matrix.mul_assoc]

/-- One-step discrete Kalman filter state prediction (`\eqref{eq:kalman_discrete}`):
`\hat{x}_{k+1|k} = (F_k - K_k C_k) \hat{x}_{k|k-1} + K_k y_k + b_k`. -/
def kfPredictState {n p : ℕ} (Fk : Matrix (Fin n) (Fin n) ℝ)
    (Kk : Matrix (Fin n) (Fin p) ℝ) (Ck : Matrix (Fin p) (Fin n) ℝ)
    (bk : Fin n → ℝ) (xhat : Fin n → ℝ) (yk : Fin p → ℝ) : Fin n → ℝ :=
  (Fk - Kk * Ck) *ᵥ xhat + Kk *ᵥ yk + bk

/-- Equivalent innovation form of `kfPredictState`:
`\hat{x}_{k+1|k} = F_k \hat{x}_{k|k-1} + b_k + K_k (y_k - C_k \hat{x}_{k|k-1})`. -/
theorem kfPredictState_eq_innovation {n p : ℕ} (Fk : Matrix (Fin n) (Fin n) ℝ)
    (Kk : Matrix (Fin n) (Fin p) ℝ) (Ck : Matrix (Fin p) (Fin n) ℝ)
    (bk : Fin n → ℝ) (xhat : Fin n → ℝ) (yk : Fin p → ℝ) :
    kfPredictState Fk Kk Ck bk xhat yk =
      Fk *ᵥ xhat + bk + Kk *ᵥ kfInnovation yk Ck xhat := by
  simp only [kfPredictState, kfInnovation, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  abel

/-- Gaussian log-likelihood objective (`\eqref{eq:ML_pb}`) over observations `y_0, \ldots, y_M`,
instantiated via `ProbabilityTheory.gaussianInnovLogLikelihood`. -/
def mlLogLikelihood {p M : ℕ} (S : Fin (M + 1) → Matrix (Fin p) (Fin p) ℝ)
    (err : Fin (M + 1) → Fin p → ℝ) : ℝ :=
  ProbabilityTheory.gaussianInnovLogLikelihood (M + 1)
    (fun k ↦ if hk : k < M + 1 then S ⟨k, hk⟩ else 1)
    (fun k ↦ if hk : k < M + 1 then err ⟨k, hk⟩ else 0)

/-- Negative log-likelihood objective minimized in (`\eqref{eq:ML_pb}`). -/
def mlNegLogLikelihood {p M : ℕ} (S : Fin (M + 1) → Matrix (Fin p) (Fin p) ℝ)
    (err : Fin (M + 1) → Fin p → ℝ) : ℝ :=
  -mlLogLikelihood S err

/-- For positive-definite innovation covariances `S_k \succ 0` (so `\det S_k > 0`),
`mlNegLogLikelihood` equals `\frac{1}{2} \sum_{k=0}^M (p\log(2\pi) + \log|\det S_k| +
e_kᵀ S_k^{-1} e_k)` (`\eqref{eq:ML_pb}`). -/
theorem mlNegLogLikelihood_eq_of_posDef {p M : ℕ}
    {S : Fin (M + 1) → Matrix (Fin p) (Fin p) ℝ} (hS : ∀ k, (S k).PosDef)
    (err : Fin (M + 1) → Fin p → ℝ) :
    mlNegLogLikelihood S err =
      (1 / 2) * ∑ k : Fin (M + 1),
        ((p : ℝ) * Real.log (2 * Real.pi) + Real.log |(S k).det| +
          star (err k) ⬝ᵥ ((S k)⁻¹ *ᵥ err k)) := by
  rw [mlNegLogLikelihood, mlLogLikelihood, ProbabilityTheory.gaussianInnovLogLikelihood_def,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdet : |(S k).det| = (S k).det := abs_of_pos (hS k).det_pos
  simp [ProbabilityTheory.gaussianInnovLogLikelihoodStep_def, k.isLt, hdet]

/-- For a positive-definite innovation covariance matrix `S`, the Mahalanobis innovation
quadratic term `eᵀ S^{-1} e` is nonnegative. -/
theorem quadForm_inv_nonneg_of_posDef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (e : Fin p → ℝ) :
    0 ≤ star e ⬝ᵥ (S⁻¹ *ᵥ e) :=
  hS.inv.posSemidef.dotProduct_mulVec_nonneg e

end KalmanML

/-! ### 2. Open-Loop Conservation Detector (`\eqref{eq:sig1}`) and Pre-Smoothing
(`\eqref{eq:presmooth}`) -/

section DetectorAndPresmooth

/-- Open-loop conservation detector (`\eqref{eq:sig1}`):
`\hat{\sigma}_1(t) = s_{\mathrm{in}} + e^{-d(t - t_0)}(\hat{\sigma}_1(t_0) - s_{\mathrm{in}})`. -/
def sigma1Detector (sin d t₀ sigma1_0 t : ℝ) : ℝ :=
  sin + Real.exp (-d * (t - t₀)) * (sigma1_0 - sin)

/-- Initial value `\hat{\sigma}_1(t_0) = \hat{\sigma}_{1,0}`. -/
@[simp, grind =]
lemma sigma1Detector_self (sin d t₀ sigma1_0 : ℝ) :
    sigma1Detector sin d t₀ sigma1_0 t₀ = sigma1_0 := by
  simp [sigma1Detector]

/-- `sigma1Detector` solves the conservation ODE `\dot{\hat{\sigma}}_1(t) = d(s_{\mathrm{in}} -
\hat{\sigma}_1(t))`. -/
theorem hasDerivAt_sigma1Detector (sin d t₀ sigma1_0 t : ℝ) :
    HasDerivAt (sigma1Detector sin d t₀ sigma1_0)
      (d * (sin - sigma1Detector sin d t₀ sigma1_0 t)) t := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (-d * (u - t₀)))
      (Real.exp (-d * (t - t₀)) * (-d)) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul (-d)).exp
  have hd : HasDerivAt (sigma1Detector sin d t₀ sigma1_0)
      (0 + Real.exp (-d * (t - t₀)) * (-d) * (sigma1_0 - sin)) t :=
    (hasDerivAt_const t sin).add (hexp.mul_const (sigma1_0 - sin))
  convert hd using 1
  dsimp [sigma1Detector]
  ring

/-- For `d > 0`, `\hat{\sigma}_1(t) \to s_{\mathrm{in}}` exponentially as `t \to \infty`. -/
theorem tendsto_sigma1Detector {sin d t₀ sigma1_0 : ℝ} (hd : 0 < d) :
    Tendsto (sigma1Detector sin d t₀ sigma1_0) atTop (𝓝 sin) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-d * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
  have hlim : Tendsto (sigma1Detector sin d t₀ sigma1_0) atTop
      (𝓝 (sin + 0 * (sigma1_0 - sin))) :=
    tendsto_const_nhds.add (hexp.mul_const (sigma1_0 - sin))
  simpa using hlim

/-- **Exact detector error decay**: along any solution `x` of (`\eqref{eq:fluo}`) on
`Set.Ici t₀`, `\sigma_1(t) - \hat{\sigma}_1(t) = e^{-d(t - t_0)}(\sigma_1(t_0) -
\hat{\sigma}_1(t_0))`. -/
theorem sigma1Detector_sub_conservation {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ sigma1_0 : ℝ} (halpha : alpha ≠ 0) (hgamma : gamma ≠ 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    {t : ℝ} (ht : t₀ ≤ t) :
    (x t 0 + (1 / (alpha * gamma)) * x t 2) - sigma1Detector sin d t₀ sigma1_0 t =
      Real.exp (-d * (t - t₀)) * ((x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2) - sigma1_0) := by
  have hcons := (fluoSolution_conservation_components halpha hgamma hx ht).1
  dsimp [sigma1Detector]
  linarith

/-- Pre-smoothing double-integrator drift matrix `A_y = \begin{pmatrix} 0 & 1 \\ 0 & 0
\end{pmatrix}` (`\eqref{eq:presmooth}`). -/
def presmoothDriftMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Pre-smoothing process noise input matrix `G_y = \begin{pmatrix} 0 \\ \beta \end{pmatrix}`
(`\eqref{eq:presmooth}`). -/
def presmoothNoiseVec (beta : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; beta]

/-- Pre-smoothing observation matrix `C_y = \begin{pmatrix} 1 & 0 \end{pmatrix}`
(`\eqref{eq:presmooth}`). -/
def presmoothOutputMat : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 0]

/-- Nilpotency `presmoothDriftMat ^ 2 = 0`. -/
theorem presmoothDriftMat_sq : presmoothDriftMat ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [presmoothDriftMat, Matrix.mul_apply]

/-- Closed-form transition matrix `\exp(\tau A_y) = \begin{pmatrix} 1 & \tau \\ 0 & 1
\end{pmatrix}` for the pre-smoothing double integrator. -/
theorem exp_smul_presmoothDriftMat (τ : ℝ) :
    NormedSpace.exp (τ • presmoothDriftMat) = !![1, τ; 0, 1] := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hzero : ∀ k ≥ 2, ((τ • presmoothDriftMat) ^ k) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, smul_pow, presmoothDriftMat_sq, smul_zero, zero_mul]
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    simp only [Finset.mem_range, not_lt] at hk
    rw [hzero k hk, smul_zero]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [presmoothDriftMat]

end DetectorAndPresmooth

/-! ### 3. Pre-Estimates, LTV Reformulation (`\eqref{eq:sigma_model}`), and `Q(t)` Tuning -/

section LtvReformulation

/-- Substrate concentration pre-estimate `\hat{s}_\sigma = \hat{\sigma}_1 - \frac{1}{\alpha\gamma}
\hat{y}` (`main.tex:446`). -/
def substratePreEstimate (alpha gamma sigma1hat yhat : ℝ) : ℝ :=
  sigma1hat - (1 / (alpha * gamma)) * yhat

/-- Specific growth rate pre-estimate `\hat{\mu} = \mu(\hat{s}_\sigma)` (`main.tex:445`). -/
def growthPreEstimate (mumax ks alpha gamma sigma1hat yhat : ℝ) : ℝ :=
  monodRate mumax ks (substratePreEstimate alpha gamma sigma1hat yhat)

/-- Exact substrate pre-estimation error identity:
`s(t) - \hat{s}_\sigma(t) = e^{-d(t - t_0)}(\sigma_1(t_0) - \hat{\sigma}_1(t_0)) -
\frac{1}{\alpha\gamma}(f(t) - \hat{y}(t))`. -/
theorem substratePreEstimate_error {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ sigma1_0 yhat : ℝ} (halpha : alpha ≠ 0) (hgamma : gamma ≠ 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t 0 - substratePreEstimate alpha gamma (sigma1Detector sin d t₀ sigma1_0 t) yhat =
      Real.exp (-d * (t - t₀)) * ((x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2) - sigma1_0) -
        (1 / (alpha * gamma)) * (x t 2 - yhat) := by
  have hsig := sigma1Detector_sub_conservation (sigma1_0 := sigma1_0) halpha hgamma hx ht
  dsimp [substratePreEstimate]
  linarith

/-- Linear time-varying system matrix `A_\sigma(t)` (`\eqref{eq:sigma_model}`, `main.tex:458`):
`A_\sigma = \begin{pmatrix} -d & -\hat{\mu}/\gamma & 0 \\ 0 & (1-\alpha)\hat{\mu} - d & 0 \\
0 & \alpha\hat{\mu} & -d \end{pmatrix}`. -/
def ckfLtvMat (alpha gamma d muhat : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-d, -muhat / gamma, 0;
     0, (1 - alpha) * muhat - d, 0;
     0, alpha * muhat, -d]

/-- Constant inflow vector `b = (d \cdot s_{\mathrm{in}}, 0, 0)ᵀ` (`\eqref{eq:sigma_model}`,
`main.tex:462`). -/
def ckfInflowVec (sin d : ℝ) : Fin 3 → ℝ :=
  ![d * sin, 0, 0]

/-- **Exact LTV reformulation (`\eqref{eq:sigma_model}`)**: for any state `x`, true growth rate
`\mu`, and pre-estimate `\hat{\mu}`,
`f_{\mathrm{fluo}}(x, t) = A_\sigma(\hat{\mu}) x + b + N \bigl((\mu(x, t) - \hat{\mu}) e\bigr)`. -/
theorem fluoRhs_eq_ckfLtv (mu : (Fin 3 → ℝ) → ℝ → ℝ)
    (alpha sin gamma d muhat : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t =
      ckfLtvMat alpha gamma d muhat *ᵥ x + ckfInflowVec sin d +
        fluoStoichMat alpha gamma *ᵥ ![(mu x t - muhat) * x 1] := by
  ext i
  fin_cases i <;>
    simp [ckfLtvMat, ckfInflowVec, fluoStoichMat_def, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Equilibrium linearization gain `\frac{\mu'(s^*) e^*}{\alpha\gamma}` relating measurement
noise `v_k` to process noise `w(t)` (`main.tex:534`). -/
def ckfProcessNoiseGain (mumax ks alpha sin gamma d : ℝ) : ℝ :=
  let sStar := coexistenceSubstrate mumax ks alpha d
  let eStar := coexistenceEquilibrium mumax ks alpha sin gamma d 1
  monodDeriv mumax ks sStar * eStar / (alpha * gamma)

/-- Piecewise-constant process noise spectral density
`Q(t) = \bigl(\frac{\mu'(s^*) e^*}{\alpha\gamma}\bigr)^2 R_k (t_{k+1} - t_k)` (`main.tex:539`). -/
def ckfProcessNoiseCov (mumax ks alpha sin gamma d Rk dt : ℝ) : ℝ :=
  (ckfProcessNoiseGain mumax ks alpha sin gamma d) ^ 2 * Rk * dt

/-- **First-order Monod linearization remainder bound (`\eqref{eq:lin_approx}`)**:
on `s, \hat{s} \ge 0`,
`|\mu(s) - \mu(\hat{s}) - \mu'(s)(s - \hat{s})| \le \frac{\mu_{\max}}{k_s^2} |s - \hat{s}|^2`. -/
theorem monodRate_linearization_bound {mumax ks s shat : ℝ}
    (hmumax : 0 ≤ mumax) (hks : 0 < ks) (hs : 0 ≤ s) (hshat : 0 ≤ shat) :
    |monodRate mumax ks s - monodRate mumax ks shat - monodDeriv mumax ks s * (s - shat)| ≤
      (mumax / ks ^ 2) * |s - shat| ^ 2 := by
  have h1 : 0 < ks + s := by linarith
  have h2 : 0 < ks + shat := by linarith
  have hrem : monodRate mumax ks s - monodRate mumax ks shat - monodDeriv mumax ks s * (s - shat) =
      (mumax * ks / ((ks + s) ^ 2 * (ks + shat))) * (s - shat) ^ 2 := by
    rw [monodRate_def, monodRate_def, monodDeriv_def]
    field_simp [h1.ne', h2.ne']
    ring
  rw [hrem, abs_mul, abs_pow]
  have hcoeff_nn : 0 ≤ mumax * ks / ((ks + s) ^ 2 * (ks + shat)) :=
    div_nonneg (mul_nonneg hmumax hks.le) (mul_pos (sq_pos_of_pos h1) h2).le
  rw [abs_of_nonneg hcoeff_nn]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hden_ge : ks ^ 3 ≤ (ks + s) ^ 2 * (ks + shat) := by
    have : 0 ≤ (2 * ks * s + s ^ 2) * (ks + shat) + ks ^ 2 * shat := by positivity
    linarith [show (ks + s) ^ 2 * (ks + shat) =
      ks ^ 3 + ((2 * ks * s + s ^ 2) * (ks + shat) + ks ^ 2 * shat) by ring]
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos h1) h2) (sq_pos_of_pos hks)]
  nlinarith

end LtvReformulation

/-! ### 4. Asymptotic Matrix `A`, Exponential `F(\tau) = e^{A\tau}`, and Discretization -/

section AsymptoticDiscretization

/-- Asymptotic LTI state matrix `A` obtained at `\mu^* = d / (1 - \alpha)` (`main.tex:559`):
`A = \begin{pmatrix} -d & -\frac{d}{\gamma(1-\alpha)} & 0 \\ 0 & 0 & 0 \\
0 & \frac{\alpha d}{1-\alpha} & -d \end{pmatrix}`. -/
def ckfAsympMat (alpha gamma d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ckfLtvMat alpha gamma d (d / (1 - alpha))

/-- **Left-nullspace annihilator identity**: `A N = 0` (`main.tex:572`). -/
theorem ckfAsympMat_mul_fluoStoichMat {alpha gamma d : ℝ}
    (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) :
    ckfAsympMat alpha gamma d * fluoStoichMat alpha gamma = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ckfAsympMat, ckfLtvMat, fluoStoichMat_def, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [halpha1, hgamma]
    ring
  · simp [ckfAsympMat, ckfLtvMat, fluoStoichMat_def, Matrix.mul_apply, Fin.sum_univ_three,
      mul_div_cancel₀ _ halpha1]
  · simp [ckfAsympMat, ckfLtvMat, fluoStoichMat_def, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [halpha1]
    ring

/-- **Quadratic minimal-polynomial identity**: `A^2 = -d A`. -/
theorem ckfAsympMat_sq (alpha gamma d : ℝ) :
    ckfAsympMat alpha gamma d ^ 2 = (-d) • ckfAsympMat alpha gamma d := by
  rw [sq]
  ext i j
  by_cases h1a : 1 - alpha = 0
  · fin_cases i <;> fin_cases j <;>
      simp [ckfAsympMat, ckfLtvMat, Matrix.mul_apply, Fin.sum_univ_three, h1a]
  · fin_cases i <;> fin_cases j <;>
      simp [ckfAsympMat, ckfLtvMat, Matrix.mul_apply, Fin.sum_univ_three,
        mul_div_cancel₀ _ h1a]

/-- Inductive power identity `A^{m + 1} = (-d)^m A` for all `m : ℕ`. -/
theorem ckfAsympMat_pow_succ (alpha gamma d : ℝ) (m : ℕ) :
    ckfAsympMat alpha gamma d ^ (m + 1) = ((-d) ^ m) • ckfAsympMat alpha gamma d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← sq, ckfAsympMat_sq, smul_smul, pow_succ]

/-- **Closed-form matrix exponential `e^{A\tau}`**: for `d \neq 0` and all `\tau \in \mathbb{R}`,
`e^{A\tau} = I + \frac{1 - e^{-d\tau}}{d} A`. -/
theorem exp_smul_ckfAsympMat {alpha gamma d : ℝ} (hd : d ≠ 0) (τ : ℝ) :
    NormedSpace.exp (τ • ckfAsympMat alpha gamma d) =
      1 + ((1 - Real.exp (-d * τ)) / d) • ckfAsympMat alpha gamma d := by
  let A := ckfAsympMat alpha gamma d
  have hterm : ∀ m : ℕ,
      (((m + 1).factorial : ℝ)⁻¹) • ((τ • A) ^ (m + 1)) =
        (((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m)) • A := by
    intro m
    dsimp only [A]
    rw [smul_pow, ckfAsympMat_pow_succ, smul_smul, smul_smul, mul_assoc]
  have hfull : Summable (fun k : ℕ ↦ (-d * τ) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (-d * τ)
  have hscalar_sum : Summable
      (fun m : ℕ ↦ ((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m)) := by
    have h2 := ((summable_nat_add_iff 1).mpr hfull).mul_left (-d)⁻¹
    refine h2.congr fun m ↦ ?_
    have hpow : (-d * τ) ^ (m + 1) = (-d) * (τ ^ (m + 1) * (-d) ^ m) := by
      rw [mul_pow, pow_succ']
      ring
    rw [hpow]
    field_simp [hd]
  have hsum : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((τ • A) ^ k)) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hterm]
    exact hscalar_sum.smul_const A
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  congr 1
  simp_rw [hterm]
  rw [hscalar_sum.tsum_smul_const A]
  congr 1
  have hexp_series : ∑' k : ℕ, (-d * τ) ^ k / (k.factorial : ℝ) = Real.exp (-d * τ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    simp [div_eq_inv_mul]
  have hsplit := hfull.tsum_eq_zero_add
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one] at hsplit
  have hmul_d : (-d) * ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m) =
      Real.exp (-d * τ) - 1 := by
    rw [← tsum_mul_left]
    have hcongr : (∑' m : ℕ, (-d) * (((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m))) =
        ∑' m : ℕ, (-d * τ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow, pow_succ']
      ring
    rw [hcongr]
    linarith [hexp_series, hsplit]
  calc ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m)
      = (-d)⁻¹ * ((-d) * ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * (τ ^ (m + 1) * (-d) ^ m)) := by
          field_simp [hd]
    _ = (-d)⁻¹ * (Real.exp (-d * τ) - 1) := by rw [hmul_d]
    _ = (1 - Real.exp (-d * τ)) / d := by
          field_simp [hd]
          ring

/-- **Stoichiometric invariance under the transition semigroup (`main.tex:572`)**:
`e^{A\tau} N = N` for all `\tau \in \mathbb{R}`. -/
theorem exp_smul_ckfAsympMat_mul_fluoStoichMat {alpha gamma d : ℝ}
    (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) (hd : d ≠ 0) (τ : ℝ) :
    NormedSpace.exp (τ • ckfAsympMat alpha gamma d) * fluoStoichMat alpha gamma =
      fluoStoichMat alpha gamma := by
  rw [exp_smul_ckfAsympMat hd τ, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    ckfAsympMat_mul_fluoStoichMat halpha1 hgamma, smul_zero, add_zero]

/-- Discrete-time state transition matrix `F(\Delta t) = e^{A \Delta t}` (`main.tex:577, 580`). -/
def ckfTransitionMat (alpha gamma d dt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Dynamics.zohStateMat (ckfAsympMat alpha gamma d) dt

/-- Definitional formula for `ckfTransitionMat`. -/
theorem ckfTransitionMat_def (alpha gamma d dt : ℝ) :
    ckfTransitionMat alpha gamma d dt =
      Dynamics.zohStateMat (ckfAsympMat alpha gamma d) dt := rfl

/-- Explicit entrywise formula for `ckfTransitionMat alpha gamma d dt` (`d \neq 0`,
`1 - \alpha \neq 0`, `\gamma \neq 0`):
`F(\Delta t) = \begin{pmatrix} e^{-d\Delta t} & -\frac{1 - e^{-d\Delta t}}{\gamma(1-\alpha)} & 0 \\
0 & 1 & 0 \\ 0 & \frac{\alpha}{1-\alpha}(1 - e^{-d\Delta t}) & e^{-d\Delta t} \end{pmatrix}`. -/
theorem ckfTransitionMat_eq {alpha gamma d dt : ℝ}
    (halpha1 : 1 - alpha ≠ 0) (hgamma : gamma ≠ 0) (hd : d ≠ 0) :
    ckfTransitionMat alpha gamma d dt =
      !![Real.exp (-d * dt), -((1 - Real.exp (-d * dt)) / (gamma * (1 - alpha))), 0;
         0, 1, 0;
         0, (alpha / (1 - alpha)) * (1 - Real.exp (-d * dt)), Real.exp (-d * dt)] := by
  rw [ckfTransitionMat, Dynamics.zohStateMat_def, exp_smul_ckfAsympMat hd dt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ckfAsympMat, ckfLtvMat, mul_div_cancel₀ _ halpha1] <;>
    field_simp [halpha1, hgamma, hd] <;>
    ring

end AsymptoticDiscretization

end

end Papers.arxiv_2404_16649
