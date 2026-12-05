module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.CircularConvolution
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.GluLeastSquares
public import PaperLib.Optimization.Control.KalmanRiccati
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Validation Initial-State Reconstruction, EKF–RTS Smoothing, and $R^2$ Metrics

This module formalizes Section 3.3, Section 4, and Appendix A.5 of Alberto Bemporad,
"An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and
group-Lasso regularization" (`arXiv:2403.03827v3`), using only standard Lean axioms:

1. **Validation initial-state optimization (Section 3.3)**:
   Open-loop validation objective `validationInitStateObj` and exact-rollout reduction to `rx x₀`.
2. **Genuine Fréchet Jacobian and EKF–RTS smoother (Appendix A.5, Algorithm 1)**:
   State-space Fréchet Jacobian `stateJacobian` via `fderiv ℝ` with affine evaluation; EKF gain,
   posterior covariance, and predicted covariance connected to `Matrix.kalmanGain`,
   `Matrix.kalmanCovUpdate`, and `Matrix.kalmanCovStep`; Joseph form; symmetry and
   positive-semidefiniteness preservation for EKF and RTS updates (via
   `Matrix.posSemidef_fromBlocks₂₂_iff`); and multi-epoch EKF–RTS fixed-point recovery on
   noiseless rollouts.
3. **Section 4 metrics, Swish activation, and robot benchmark counts**:
   $R^2$-score and average $\overline{R^2}$-score inequalities; rational form, $C^\infty$
   smoothness, and derivative of canonical `NeuralNetwork.swish`; and exact parameter counts via
   canonical `NeuralNetwork.ANN.paramCount`, clarifying that `1590 + 12 = 1602` rather than `1650`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`):
- Section 3.3 (`\label{sec:initial-state}`, lines 474–496):
  `validationInitStateObj`, `validationInitStateObj_eq_reg_of_exact_rollout`.
- Appendix A.5 (`\label{app:RTS}`, Algorithm 1,
  lines 1065–1127):
  `stateJacobian`, `stateJacobian_affine`, `ekfCrossCov`, `ekfGain`, `ekfGain_eq_kalmanGain`,
  `ekfStateUpdate`, `ekfCovUpdate`, `ekfCovUpdate_eq_kalmanCovUpdate`, `ekfPredCov`,
  `ekfPredCov_ekfCovUpdate_eq_kalmanCovStep`, `ekfCovUpdate_eq_josephForm`,
  `isSymm_ekfCovUpdate`, `posSemidef_ekfCovUpdate`, `posSemidef_ekfCovUpdate_of_posDef`,
  `isSymm_ekfPredCov`, `posSemidef_ekfPredCov`, `rtsGain`, `rtsStateUpdate`, `rtsCovUpdate`,
  `isSymm_rtsCovUpdate`, `posSemidef_rtsCovUpdate`, `ekfForwardPass`, `ekfPosteriorAt`,
  `rtsBackwardFrom`, `ekfRtsEpoch`, `ekfRtsReconstruct`,
  `ekfForwardPass_fst_eq_stateRollout_of_exact`,
  `ekfPosteriorAt_fst_eq_stateRollout_of_exact`, `rtsBackwardFrom_fst_eq_of_traj`,
  `ekfRtsEpoch_fst_eq_of_exact`, `ekfRtsReconstruct_fst_eq_of_exact`.
- Section 4 (`\label{sec:results}`, lines 497–512; Section 4.3 `\label{sec:robot}`,
  Section 4.3.1, lines 624–756):
  `empiricalMean`, `residualSS`, `totalSS`, `rSquaredScore`, `avgRSquaredScore`,
  `rSquaredScore_le_hundred`, `rSquaredScore_eq_hundred_iff`, `rSquaredScore_mean_eq_zero`,
  `rSquaredScore_le_rSquaredScore_iff_residualSS_ge`, `avgRSquaredScore_le_hundred`,
  `swish_eq_div`, `contDiff_swish`, `hasDerivAt_swish`, `paramCount_shallowANN`,
  `robotBenchmarkParamCount_eq`, `robotBenchmarkParamCount_ne_1650`.

## Formalization notes

In `main.tex` (Section 4.3.1, lines 657–658, `arXiv:2403.03827v3`),
the total number of unsplit optimization variables for the KUKA industrial robot benchmark is
stated as `1650` ("$\dim(\theta_x)+\dim(\theta_y)=1590$ plus 12 components of the initial state
$x_0$"), whereas `1590 + 12 = 1602 ≠ 1650`. Both the corrected count `1602` (and
`2 * 1590 + 12 = 3192`) and the refutation `≠ 1650` are proved in `robotBenchmarkParamCount_eq`
and `robotBenchmarkParamCount_ne_1650`.
-/

public section

open Matrix PaperLib
open scoped Matrix

namespace Papers.arxiv_2403_03827

/-! ### Section 3.3: Open-loop validation initial-state optimization -/

section ValidationInitState

variable {nx nu ny : ℕ}
  (rx : (Fin nx → ℝ) → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
  (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
  (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ny → ℝ))
  (u : ℕ → Fin nu → ℝ) (yBar : ℕ → Fin ny → ℝ) (NBar : ℕ) (x₀ : Fin nx → ℝ)

/-- Open-loop validation initial-state optimization objective
`r_x(x₀) + (1 / NBar) * ∑_{k=0}^{NBar-1} ℓ(yBar k, yHat k)` where `yHat` is simulated in open
loop from `x(0) = x₀`. -/
noncomputable def validationInitStateObj : ℝ :=
  rx x₀ + (1 / (NBar : ℝ)) * ∑ k ∈ Finset.range NBar,
    ℓ (yBar k) (Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u k)

theorem validationInitStateObj_def :
    validationInitStateObj rx ℓ f g u yBar NBar x₀ =
      rx x₀ + (1 / (NBar : ℝ)) * ∑ k ∈ Finset.range NBar,
        ℓ (yBar k) (Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u k) := by rfl

/-- When `yBar` matches the open-loop output rollout from `x₀` and `ℓ y y = 0`, the validation
objective reduces to the initial-state regularizer `rx x₀`. -/
theorem validationInitStateObj_eq_reg_of_exact_rollout (hℓ : ∀ y, ℓ y y = 0)
    (hy : ∀ k < NBar, yBar k = Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u k) :
    validationInitStateObj rx ℓ f g u yBar NBar x₀ = rx x₀ := by
  rw [validationInitStateObj_def, Finset.sum_eq_zero fun k hk ↦ by
    rw [hy k (Finset.mem_range.mp hk), hℓ], mul_zero, add_zero]

end ValidationInitState

/-! ### Appendix A.5: Genuine Fréchet Jacobian and Canonical EKF–RTS Smoother -/

section StateJacobianAndEKFSteps

variable {nx ny : ℕ}

/-- Genuine state-space Fréchet Jacobian matrix `(∂h / ∂x)(x)` of a map
`h : (Fin nx → ℝ) → (Fin ny → ℝ)`, obtained by representing `fderiv ℝ h x` in standard bases. -/
noncomputable def stateJacobian
    (h : (Fin nx → ℝ) → (Fin ny → ℝ)) (x : Fin nx → ℝ) : Matrix (Fin ny) (Fin nx) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ h x).toLinearMap

theorem stateJacobian_def (h : (Fin nx → ℝ) → (Fin ny → ℝ)) (x : Fin nx → ℝ) :
    stateJacobian h x = LinearMap.toMatrix' (fderiv ℝ h x).toLinearMap := by rfl

/-- The Fréchet Jacobian of an affine map `z ↦ A *ᵥ z + b` equals `A` at every point `x`. -/
theorem stateJacobian_affine (A : Matrix (Fin ny) (Fin nx) ℝ) (b : Fin ny → ℝ) (x : Fin nx → ℝ) :
    stateJacobian (fun z ↦ A *ᵥ z + b) x = A := by
  let L : (Fin nx → ℝ) →L[ℝ] (Fin ny → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hderiv : HasFDerivAt (fun z ↦ A *ᵥ z + b) L x := by
    have h1 : HasFDerivAt (fun z ↦ L z + b) (L + 0) x := L.hasFDerivAt.add (hasFDerivAt_const b x)
    simpa [L, Matrix.toLin'_apply, add_zero] using h1
  rw [stateJacobian_def, hderiv.fderiv]
  change LinearMap.toMatrix' (Matrix.toLin' A) = A
  exact LinearMap.toMatrix'_toLin' A

/-- EKF cross-covariance matrix `Z_k = P_{k|k-1} C_kᵀ`. -/
def ekfCrossCov (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin ny) ℝ :=
  P * Ckᵀ

theorem ekfCrossCov_def (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ) :
    ekfCrossCov P Ck = P * Ckᵀ := by rfl

/-- EKF Kalman gain matrix `M_k = Z_k (R + C_k Z_k)⁻¹` where `Z_k = P_{k|k-1} C_kᵀ`. -/
noncomputable def ekfGain (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (R : Matrix (Fin ny) (Fin ny) ℝ) : Matrix (Fin nx) (Fin ny) ℝ :=
  ekfCrossCov P Ck * (R + Ck * ekfCrossCov P Ck)⁻¹

theorem ekfGain_def (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (R : Matrix (Fin ny) (Fin ny) ℝ) :
    ekfGain P Ck R = ekfCrossCov P Ck * (R + Ck * ekfCrossCov P Ck)⁻¹ := by rfl

/-- Connection between `ekfGain` and canonical `Matrix.kalmanGain`. -/
theorem ekfGain_eq_kalmanGain (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (R : Matrix (Fin ny) (Fin ny) ℝ) :
    ekfGain P Ck R = Matrix.kalmanGain Ck P R := by
  rw [ekfGain_def, ekfCrossCov_def, Matrix.kalmanGain_def, Matrix.kalmanInnovationCov_def,
    add_comm R, ← Matrix.mul_assoc Ck P Ckᵀ]

/-- EKF measurement state update `x_{k|k} = x_{k|k-1} + M_k (y_k - yHat_{k|k-1})`. -/
def ekfStateUpdate (xPred : Fin nx → ℝ) (M : Matrix (Fin nx) (Fin ny) ℝ)
    (yMeas yPred : Fin ny → ℝ) : Fin nx → ℝ :=
  xPred + M *ᵥ (yMeas - yPred)

theorem ekfStateUpdate_def (xPred : Fin nx → ℝ) (M : Matrix (Fin nx) (Fin ny) ℝ)
    (yMeas yPred : Fin ny → ℝ) :
    ekfStateUpdate xPred M yMeas yPred = xPred + M *ᵥ (yMeas - yPred) := by rfl

@[simp, grind =]
lemma ekfStateUpdate_self (xPred : Fin nx → ℝ) (M : Matrix (Fin nx) (Fin ny) ℝ) (y : Fin ny → ℝ) :
    ekfStateUpdate xPred M y y = xPred := by
  simp [ekfStateUpdate_def]

/-- EKF posterior covariance update `P_{k|k} = P_{k|k-1} - M_k Z_kᵀ`. -/
noncomputable def ekfCovUpdate (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (R : Matrix (Fin ny) (Fin ny) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  P - ekfGain P Ck R * (ekfCrossCov P Ck)ᵀ

theorem ekfCovUpdate_def (P : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (R : Matrix (Fin ny) (Fin ny) ℝ) :
    ekfCovUpdate P Ck R = P - ekfGain P Ck R * (ekfCrossCov P Ck)ᵀ := by rfl

/-- For symmetric prior covariance `P`, `ekfCovUpdate P Ck R` equals `Matrix.kalmanCovUpdate`. -/
theorem ekfCovUpdate_eq_kalmanCovUpdate {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.IsSymm)
    (Ck : Matrix (Fin ny) (Fin nx) ℝ) (R : Matrix (Fin ny) (Fin ny) ℝ) :
    ekfCovUpdate P Ck R = Matrix.kalmanCovUpdate Ck P R := by
  rw [ekfCovUpdate_def, ekfGain_eq_kalmanGain, ekfCrossCov_def, transpose_mul,
    transpose_transpose, hP.eq, Matrix.kalmanCovUpdate_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc]

/-- EKF one-step predicted covariance update `P_{k+1|k} = A_k P_{k|k} A_kᵀ + Q`. -/
def ekfPredCov (Ak PPost Q : Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Ak * PPost * Akᵀ + Q

theorem ekfPredCov_def (Ak PPost Q : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfPredCov Ak PPost Q = Ak * PPost * Akᵀ + Q := by rfl

/-- For symmetric `P`, composing `ekfCovUpdate` and `ekfPredCov` equals `Matrix.kalmanCovStep`. -/
theorem ekfPredCov_ekfCovUpdate_eq_kalmanCovStep {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.IsSymm)
    (Ak : Matrix (Fin nx) (Fin nx) ℝ) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin ny) (Fin ny) ℝ) :
    ekfPredCov Ak (ekfCovUpdate P Ck R) Q = Matrix.kalmanCovStep Ak Ck Q R P := by
  rw [ekfPredCov_def, ekfCovUpdate_eq_kalmanCovUpdate hP, Matrix.kalmanCovStep_def]

/-- **Joseph stabilized covariance identity for the EKF covariance update**: when `P` is symmetric
and `R + Ck * ekfCrossCov P Ck` is nonsingular, `ekfCovUpdate P Ck R` equals
`(1 - M C_k) P (1 - M C_k)ᵀ + M R Mᵀ`. -/
theorem ekfCovUpdate_eq_josephForm {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.IsSymm)
    (Ck : Matrix (Fin ny) (Fin nx) ℝ) (R : Matrix (Fin ny) (Fin ny) ℝ)
    (hS : IsUnit (R + Ck * ekfCrossCov P Ck).det) :
    let M := ekfGain P Ck R
    ekfCovUpdate P Ck R = (1 - M * Ck) * P * (1 - M * Ck)ᵀ + M * R * Mᵀ := by
  have hS' : IsUnit (Matrix.kalmanInnovationCov Ck P R) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.kalmanInnovationCov_def, add_comm,
      Matrix.mul_assoc Ck P Ckᵀ, ← ekfCrossCov_def]
    exact hS
  rw [ekfCovUpdate_eq_kalmanCovUpdate hP, Matrix.kalmanCovUpdate_eq_joseph Ck hS',
    ← ekfGain_eq_kalmanGain]

/-- Symmetry preservation of the EKF posterior covariance update. -/
theorem isSymm_ekfCovUpdate {P : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin ny) (Fin ny) ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (Ck : Matrix (Fin ny) (Fin nx) ℝ) :
    (ekfCovUpdate P Ck R).IsSymm := by
  have hS : (R + Ck * ekfCrossCov P Ck).IsSymm := by
    rw [IsSymm, transpose_add, hR.eq, ekfCrossCov_def, ← Matrix.mul_assoc,
      transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [IsSymm, ekfCovUpdate_def, transpose_sub, hP.eq, ekfGain_def, transpose_mul,
    transpose_transpose, transpose_mul, transpose_nonsing_inv, hS.eq, Matrix.mul_assoc]

/-- Positive-semidefiniteness preservation of the EKF posterior covariance update under
nonsingular innovation covariance. -/
theorem posSemidef_ekfCovUpdate {P : Matrix (Fin nx) (Fin nx) ℝ} {R : Matrix (Fin ny) (Fin ny) ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (Ck : Matrix (Fin ny) (Fin nx) ℝ)
    (hS : IsUnit (R + Ck * ekfCrossCov P Ck).det) :
    (ekfCovUpdate P Ck R).PosSemidef := by
  have hPsym : P.IsSymm := hP.isHermitian
  rw [ekfCovUpdate_eq_josephForm hPsym Ck R hS]
  exact (hP.mul_mul_conjTranspose_same (1 - ekfGain P Ck R * Ck)).add
    (hR.mul_mul_conjTranspose_same (ekfGain P Ck R))

/-- Positive-semidefiniteness of `ekfCovUpdate P Ck R` when `P ≥ 0` and `R > 0`, obtained directly
from canonical `Matrix.posSemidef_kalmanCovUpdate`. -/
theorem posSemidef_ekfCovUpdate_of_posDef {P : Matrix (Fin nx) (Fin nx) ℝ}
    {R : Matrix (Fin ny) (Fin ny) ℝ} (hP : P.PosSemidef) (hR : R.PosDef)
    (Ck : Matrix (Fin ny) (Fin nx) ℝ) :
    (ekfCovUpdate P Ck R).PosSemidef := by
  have hPsym : P.IsSymm := hP.isHermitian
  rw [ekfCovUpdate_eq_kalmanCovUpdate hPsym]
  exact Matrix.posSemidef_kalmanCovUpdate Ck hP hR

/-- Symmetry preservation of the EKF predicted covariance update. -/
theorem isSymm_ekfPredCov {PPost Q : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : PPost.IsSymm) (hQ : Q.IsSymm) (Ak : Matrix (Fin nx) (Fin nx) ℝ) :
    (ekfPredCov Ak PPost Q).IsSymm := by
  rw [IsSymm, ekfPredCov_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hP.eq, hQ.eq, Matrix.mul_assoc]

/-- Positive-semidefiniteness preservation of the EKF predicted covariance update. -/
theorem posSemidef_ekfPredCov {PPost Q : Matrix (Fin nx) (Fin nx) ℝ}
    (hP : PPost.PosSemidef) (hQ : Q.PosSemidef) (Ak : Matrix (Fin nx) (Fin nx) ℝ) :
    (ekfPredCov Ak PPost Q).PosSemidef := by
  rw [ekfPredCov_def]
  exact (hP.mul_mul_conjTranspose_same Ak).add hQ

/-- RTS backward smoother gain matrix `G_k = P_{k|k} A_kᵀ P_{k+1|k}⁻¹`. -/
noncomputable def rtsGain (PPost Ak PPredNext : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  PPost * Akᵀ * PPredNext⁻¹

theorem rtsGain_def (PPost Ak PPredNext : Matrix (Fin nx) (Fin nx) ℝ) :
    rtsGain PPost Ak PPredNext = PPost * Akᵀ * PPredNext⁻¹ := by rfl

/-- RTS backward smoothed state update `x_k^s = x_{k|k} + G_k (x_{k+1}^s - x_{k+1|k})`. -/
def rtsStateUpdate (xPost : Fin nx → ℝ) (Gk : Matrix (Fin nx) (Fin nx) ℝ)
    (xSmoothNext xPredNext : Fin nx → ℝ) : Fin nx → ℝ :=
  xPost + Gk *ᵥ (xSmoothNext - xPredNext)

theorem rtsStateUpdate_def (xPost : Fin nx → ℝ) (Gk : Matrix (Fin nx) (Fin nx) ℝ)
    (xSmoothNext xPredNext : Fin nx → ℝ) :
    rtsStateUpdate xPost Gk xSmoothNext xPredNext = xPost + Gk *ᵥ (xSmoothNext - xPredNext) := by
  rfl

@[simp, grind =]
lemma rtsStateUpdate_self (xPost : Fin nx → ℝ) (Gk : Matrix (Fin nx) (Fin nx) ℝ)
    (xNext : Fin nx → ℝ) :
    rtsStateUpdate xPost Gk xNext xNext = xPost := by
  simp [rtsStateUpdate_def]

/-- RTS backward smoothed covariance update
`P_k^s = P_{k|k} + G_k (P_{k+1}^s - P_{k+1|k}) G_kᵀ`. -/
def rtsCovUpdate (PPost Gk PSmoothNext PPredNext : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  PPost + Gk * (PSmoothNext - PPredNext) * Gkᵀ

theorem rtsCovUpdate_def (PPost Gk PSmoothNext PPredNext : Matrix (Fin nx) (Fin nx) ℝ) :
    rtsCovUpdate PPost Gk PSmoothNext PPredNext =
      PPost + Gk * (PSmoothNext - PPredNext) * Gkᵀ := by rfl

/-- Symmetry preservation of the RTS backward smoothed covariance update. -/
theorem isSymm_rtsCovUpdate {PPost PSmoothNext PPredNext : Matrix (Fin nx) (Fin nx) ℝ}
    (hPost : PPost.IsSymm) (hSmooth : PSmoothNext.IsSymm) (hPred : PPredNext.IsSymm)
    (Gk : Matrix (Fin nx) (Fin nx) ℝ) :
    (rtsCovUpdate PPost Gk PSmoothNext PPredNext).IsSymm := by
  rw [IsSymm, rtsCovUpdate_def, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, transpose_sub, hPost.eq, hSmooth.eq, hPred.eq, Matrix.mul_assoc]

/-- **Positive-semidefiniteness preservation of the RTS backward smoothed covariance update**:
when `PPost ≥ 0`, `Q ≥ 0`, `PSmoothNext ≥ 0`, and `PPredNext = ekfPredCov Ak PPost Q` is positive
definite, the RTS smoothed covariance is positive semidefinite. -/
theorem posSemidef_rtsCovUpdate {PPost Q PSmoothNext : Matrix (Fin nx) (Fin nx) ℝ}
    (Ak : Matrix (Fin nx) (Fin nx) ℝ)
    (hPost : PPost.PosSemidef) (hQ : Q.PosSemidef) (hSmoothNext : PSmoothNext.PosSemidef)
    (hPredPosDef : (ekfPredCov Ak PPost Q).PosDef) :
    (rtsCovUpdate PPost (rtsGain PPost Ak (ekfPredCov Ak PPost Q))
      PSmoothNext (ekfPredCov Ak PPost Q)).PosSemidef := by
  set PPredNext := ekfPredCov Ak PPost Q
  set Gk := rtsGain PPost Ak PPredNext
  have hPostSym : PPost.IsSymm := hPost.isHermitian
  have hQSym : Q.IsSymm := hQ.isHermitian
  have hPredSym : PPredNext.IsSymm := hPredPosDef.isHermitian
  have hPredUnit : IsUnit PPredNext.det := (Matrix.isUnit_iff_isUnit_det _).mp hPredPosDef.isUnit
  have hGkT : Gkᵀ = PPredNext⁻¹ * (PPost * Akᵀ)ᵀ := by
    dsimp only [Gk]
    rw [rtsGain_def, transpose_mul, transpose_nonsing_inv, hPredSym.eq]
  have hGkPred : Gk * PPredNext * Gkᵀ = (PPost * Akᵀ) * PPredNext⁻¹ * (PPost * Akᵀ)ᵀ := by
    rw [hGkT]
    dsimp only [Gk]
    rw [rtsGain_def, Matrix.mul_assoc (PPost * Akᵀ) PPredNext⁻¹ PPredNext,
      Matrix.nonsing_inv_mul _ hPredUnit, Matrix.mul_one, ← Matrix.mul_assoc]
  have hDecomp : rtsCovUpdate PPost Gk PSmoothNext PPredNext =
      (PPost - (PPost * Akᵀ) * PPredNext⁻¹ * (PPost * Akᵀ)ᵀ) + Gk * PSmoothNext * Gkᵀ := by
    rw [rtsCovUpdate_def, Matrix.mul_sub, Matrix.sub_mul, hGkPred]
    abel
  have hDiag : (fromBlocks PPost (0 : Matrix (Fin nx) (Fin nx) ℝ) 0 Q).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        transpose_zero, hPostSym.eq, hQSym.eq]
    · simp only [star_trivial, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
      have hdot : v ⬝ᵥ (PPost *ᵥ (v ∘ Sum.inl) ⊕ᵥ Q *ᵥ (v ∘ Sum.inr)) =
          (v ∘ Sum.inl) ⬝ᵥ (PPost *ᵥ (v ∘ Sum.inl)) +
            (v ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (v ∘ Sum.inr)) := by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hdot]
      exact add_nonneg
        (by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPost).2 (v ∘ Sum.inl))
        (by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (v ∘ Sum.inr))
  have hBlockEq : fromBlocks PPost (PPost * Akᵀ) (PPost * Akᵀ)ᵀ PPredNext =
      fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 Ak 1 *
        fromBlocks PPost 0 0 Q *
        (fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 Ak 1)ᵀ := by
    rw [fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [ekfPredCov_def, PPredNext, transpose_mul, transpose_transpose, hPostSym.eq,
      Matrix.mul_assoc]
  have hBlock : (fromBlocks PPost (PPost * Akᵀ) (PPost * Akᵀ)ᵀ PPredNext).PosSemidef := by
    rw [hBlockEq]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hDiag.mul_mul_conjTranspose_same (fromBlocks (1 : Matrix (Fin nx) (Fin nx) ℝ) 0 Ak 1)
  have hSchur : (PPost - (PPost * Akᵀ) * PPredNext⁻¹ * (PPost * Akᵀ)ᵀ).PosSemidef :=
    (Matrix.posSemidef_fromBlocks₂₂_iff (PPost * Akᵀ) hPredPosDef).mp hBlock
  rw [hDecomp]
  exact hSchur.add (by simpa [conjTranspose_eq_transpose_of_trivial] using
    hSmoothNext.mul_mul_conjTranspose_same Gk)

end StateJacobianAndEKFSteps

section EKFRTSRecursion

variable {nx nu ny : ℕ}
  (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
  (g : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin ny → ℝ))
  (R : Matrix (Fin ny) (Fin ny) ℝ) (Q : Matrix (Fin nx) (Fin nx) ℝ)
  (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ)

/-- Forward EKF recursion producing `(x_{k|k-1}, P_{k|k-1})` at step `k` from initial prior
`(x₀s, P₀s)` using genuine Fréchet state Jacobians `stateJacobian`. -/
noncomputable def ekfForwardPass (x₀s : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ) :
    ℕ → (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ
  | 0 => (x₀s, P₀s)
  | k + 1 =>
    let (xPred, PPred) := ekfForwardPass x₀s P₀s k
    let Ck := stateJacobian (fun x ↦ g x (u k)) xPred
    let Mk := ekfGain PPred Ck R
    let xPost := ekfStateUpdate xPred Mk (y k) (g xPred (u k))
    let PPost := ekfCovUpdate PPred Ck R
    let Ak := stateJacobian (fun x ↦ f x (u k)) xPost
    (f xPost (u k), ekfPredCov Ak PPost Q)

@[simp, grind =]
lemma ekfForwardPass_zero (x₀s : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfForwardPass f g R Q u y x₀s P₀s 0 = (x₀s, P₀s) := by rfl

@[simp, grind =]
lemma ekfForwardPass_succ (x₀s : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) :
    ekfForwardPass f g R Q u y x₀s P₀s (k + 1) =
      let (xPred, PPred) := ekfForwardPass f g R Q u y x₀s P₀s k
      let Ck := stateJacobian (fun x ↦ g x (u k)) xPred
      let Mk := ekfGain PPred Ck R
      let xPost := ekfStateUpdate xPred Mk (y k) (g xPred (u k))
      let PPost := ekfCovUpdate PPred Ck R
      let Ak := stateJacobian (fun x ↦ f x (u k)) xPost
      (f xPost (u k), ekfPredCov Ak PPost Q) := by rfl

/-- Posterior state and covariance pair `(x_{k|k}, P_{k|k})` produced at step `k` of the forward
EKF pass with genuine Fréchet Jacobian `stateJacobian`. -/
noncomputable def ekfPosteriorAt (x₀s : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) :
    (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ :=
  let (xPred, PPred) := ekfForwardPass f g R Q u y x₀s P₀s k
  let Ck := stateJacobian (fun x ↦ g x (u k)) xPred
  let Mk := ekfGain PPred Ck R
  (ekfStateUpdate xPred Mk (y k) (g xPred (u k)), ekfCovUpdate PPred Ck R)

theorem ekfPosteriorAt_def (x₀s : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) :
    ekfPosteriorAt f g R Q u y x₀s P₀s k =
      let (xPred, PPred) := ekfForwardPass f g R Q u y x₀s P₀s k
      let Ck := stateJacobian (fun x ↦ g x (u k)) xPred
      let Mk := ekfGain PPred Ck R
      (ekfStateUpdate xPred Mk (y k) (g xPred (u k)), ekfCovUpdate PPred Ck R) := by rfl

/-- Backward RTS smoother recursion running from index `k` down to `0`. -/
noncomputable def rtsBackwardFrom (xPost xPred : ℕ → Fin nx → ℝ)
    (PPost PPred A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) :
    ℕ → (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ →
      (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ
  | 0, s => s
  | k + 1, (xSmoothNext, PSmoothNext) =>
    let Gk := rtsGain (PPost k) (A k) (PPred (k + 1))
    rtsBackwardFrom xPost xPred PPost PPred A k
      (rtsStateUpdate (xPost k) Gk xSmoothNext (xPred (k + 1)),
        rtsCovUpdate (PPost k) Gk PSmoothNext (PPred (k + 1)))

@[simp, grind =]
lemma rtsBackwardFrom_zero (xPost xPred : ℕ → Fin nx → ℝ)
    (PPost PPred A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (s : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    rtsBackwardFrom xPost xPred PPost PPred A 0 s = s := by rfl

@[simp, grind =]
lemma rtsBackwardFrom_succ (xPost xPred : ℕ → Fin nx → ℝ)
    (PPost PPred A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (k : ℕ) (s : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    rtsBackwardFrom xPost xPred PPost PPred A (k + 1) s =
      let Gk := rtsGain (PPost k) (A k) (PPred (k + 1))
      rtsBackwardFrom xPost xPred PPost PPred A k
        (rtsStateUpdate (xPost k) Gk s.1 (xPred (k + 1)),
          rtsCovUpdate (PPost k) Gk s.2 (PPred (k + 1))) := by rfl

/-- Single EKF forward pass and RTS backward smoothing epoch over horizon `N`. -/
noncomputable def ekfRtsEpoch (N : ℕ) (s₀ : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ :=
  let fwd := ekfForwardPass f g R Q u y s₀.1 s₀.2
  let post := ekfPosteriorAt f g R Q u y s₀.1 s₀.2
  rtsBackwardFrom (fun k ↦ (post k).1) (fun k ↦ (fwd k).1)
    (fun k ↦ (post k).2) (fun k ↦ (fwd k).2)
    (fun k ↦ stateJacobian (fun x ↦ f x (u k)) (post k).1) N (fwd N)

theorem ekfRtsEpoch_def (N : ℕ) (s₀ : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    ekfRtsEpoch f g R Q u y N s₀ =
      let fwd := ekfForwardPass f g R Q u y s₀.1 s₀.2
      let post := ekfPosteriorAt f g R Q u y s₀.1 s₀.2
      rtsBackwardFrom (fun k ↦ (post k).1) (fun k ↦ (fwd k).1)
        (fun k ↦ (post k).2) (fun k ↦ (fwd k).2)
        (fun k ↦ stateJacobian (fun x ↦ f x (u k)) (post k).1) N (fwd N) := by rfl

/-- Multi-epoch EKF + RTS initial-state reconstruction running `Ne` epochs over horizon `N`. -/
noncomputable def ekfRtsReconstruct (N : ℕ) :
    ℕ → (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ →
      (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ
  | 0, s₀ => s₀
  | e + 1, s₀ => ekfRtsEpoch f g R Q u y N (ekfRtsReconstruct N e s₀)

@[simp, grind =]
lemma ekfRtsReconstruct_zero (N : ℕ) (s₀ : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    ekfRtsReconstruct f g R Q u y N 0 s₀ = s₀ := by rfl

@[simp, grind =]
lemma ekfRtsReconstruct_succ (N e : ℕ) (s₀ : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ) :
    ekfRtsReconstruct f g R Q u y N (e + 1) s₀ =
      ekfRtsEpoch f g R Q u y N (ekfRtsReconstruct f g R Q u y N e s₀) := by rfl

/-- **Zero-innovation forward EKF consistency**: on noiseless output rollouts from `x₀`, the EKF
prior state predictions coincide with `Dynamics.stateRollout (fun _ ↦ f) x₀ u`. -/
theorem ekfForwardPass_fst_eq_stateRollout_of_exact
    (x₀ : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ)
    {k : ℕ} (hy : ∀ t < k, y t = Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u t) :
    (ekfForwardPass f g R Q u y x₀ P₀s k).1 =
      Dynamics.stateRollout (fun _ ↦ f) x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih fun t ht ↦ hy t (Nat.lt_succ_of_lt ht)
    have hyk := hy k (Nat.lt_succ_self k)
    rw [Dynamics.rolledOutOutput_apply] at hyk
    simp only [ekfForwardPass_succ, Dynamics.stateRollout_succ, hk, hyk, ekfStateUpdate_self]

/-- **Zero-innovation posterior EKF consistency**: on noiseless measurements from `x₀`, the EKF
posterior state estimate equals `Dynamics.stateRollout (fun _ ↦ f) x₀ u k`. -/
theorem ekfPosteriorAt_fst_eq_stateRollout_of_exact
    (x₀ : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ)
    {k : ℕ} (hy : ∀ t ≤ k, y t = Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u t) :
    (ekfPosteriorAt f g R Q u y x₀ P₀s k).1 =
      Dynamics.stateRollout (fun _ ↦ f) x₀ u k := by
  have hpred := ekfForwardPass_fst_eq_stateRollout_of_exact f g R Q u y x₀ P₀s
    (k := k) fun t ht ↦ hy t ht.le
  have hyk := hy k le_rfl
  rw [Dynamics.rolledOutOutput_apply] at hyk
  simp only [ekfPosteriorAt_def, hpred, hyk, ekfStateUpdate_self]

/-- When posterior and prior states agree with a trajectory `x` up to step `k`, the RTS backward
smoother starting from `s.1 = x k` recovers `x 0`. -/
theorem rtsBackwardFrom_fst_eq_of_traj (xPost xPred x : ℕ → Fin nx → ℝ)
    (PPost PPred A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    {k : ℕ} (hPost : ∀ t < k, xPost t = x t) (hPred : ∀ t ≤ k, xPred t = x t)
    {s : (Fin nx → ℝ) × Matrix (Fin nx) (Fin nx) ℝ} (hs : s.1 = x k) :
    (rtsBackwardFrom xPost xPred PPost PPred A k s).1 = x 0 := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih =>
    rw [rtsBackwardFrom_succ]
    refine ih (fun t ht ↦ hPost t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hPred t (Nat.le_succ_of_le ht)) ?_
    dsimp only
    rw [hs, hPred (k + 1) le_rfl, hPost k (Nat.lt_succ_self k), rtsStateUpdate_self]

/-- **One-epoch EKF–RTS exact rollout fixed point**: on noiseless output rollouts from `x₀`, one
EKF–RTS epoch initialized at `x₀` recovers `x₀` exactly. -/
theorem ekfRtsEpoch_fst_eq_of_exact (N : ℕ) (x₀ : Fin nx → ℝ) (P₀s : Matrix (Fin nx) (Fin nx) ℝ)
    (hy : ∀ k < N, y k = Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u k) :
    (ekfRtsEpoch f g R Q u y N (x₀, P₀s)).1 = x₀ := by
  rw [ekfRtsEpoch_def]
  exact rtsBackwardFrom_fst_eq_of_traj
    (fun k ↦ (ekfPosteriorAt f g R Q u y x₀ P₀s k).1)
    (fun k ↦ (ekfForwardPass f g R Q u y x₀ P₀s k).1)
    (Dynamics.stateRollout (fun _ ↦ f) x₀ u) _ _ _
    (fun k hk ↦ ekfPosteriorAt_fst_eq_stateRollout_of_exact f g R Q u y x₀ P₀s
      fun t ht ↦ hy t (Nat.lt_of_le_of_lt ht hk))
    (fun k hk ↦ ekfForwardPass_fst_eq_stateRollout_of_exact f g R Q u y x₀ P₀s
      fun t ht ↦ hy t (Nat.lt_of_lt_of_le ht hk))
    (ekfForwardPass_fst_eq_stateRollout_of_exact f g R Q u y x₀ P₀s hy)

/-- **Multi-epoch EKF–RTS exact rollout fixed point**: for any `Ne`, `ekfRtsReconstruct`
initialized at `x₀` on noiseless output rollouts returns `x₀`. -/
theorem ekfRtsReconstruct_fst_eq_of_exact (N Ne : ℕ) (x₀ : Fin nx → ℝ)
    (P₀s : Matrix (Fin nx) (Fin nx) ℝ)
    (hy : ∀ k < N, y k = Dynamics.rolledOutOutput (fun _ ↦ g) (fun _ ↦ f) x₀ u k) :
    (ekfRtsReconstruct f g R Q u y N Ne (x₀, P₀s)).1 = x₀ := by
  induction Ne with
  | zero => rfl
  | succ e ih =>
    rw [ekfRtsReconstruct_succ]
    set s := ekfRtsReconstruct f g R Q u y N e (x₀, P₀s)
    rw [show s = (x₀, s.2) from Prod.ext ih rfl]
    exact ekfRtsEpoch_fst_eq_of_exact f g R Q u y N x₀ s.2 hy

end EKFRTSRecursion

/-! ### Section 4: $R^2$-score quality-of-fit metric, Swish activation, and robot benchmark -/

section RSquaredSwishAndRobotBenchmark

/-- Empirical sample mean `(1 / N) * ∑_{k=0}^{N-1} y_k` over `N` samples. -/
noncomputable def empiricalMean (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, y k

theorem empiricalMean_def (N : ℕ) (y : ℕ → ℝ) :
    empiricalMean N y = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, y k := by rfl

/-- Residual sum of squares `∑_{k=0}^{N-1} (y_k - yHat_k)^2` over `N` samples. -/
def residualSS (N : ℕ) (y yHat : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (y k - yHat k) ^ 2

theorem residualSS_def (N : ℕ) (y yHat : ℕ → ℝ) :
    residualSS N y yHat = ∑ k ∈ Finset.range N, (y k - yHat k) ^ 2 := by rfl

theorem residualSS_nonneg (N : ℕ) (y yHat : ℕ → ℝ) : 0 ≤ residualSS N y yHat :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem residualSS_eq_zero_iff (N : ℕ) (y yHat : ℕ → ℝ) :
    residualSS N y yHat = 0 ↔ ∀ k < N, yHat k = y k := by
  rw [residualSS_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k hk ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_range.mpr hk)))).symm,
    fun h k hk ↦ by rw [h k (Finset.mem_range.mp hk), sub_self, zero_pow two_ne_zero]⟩

/-- Total sum of squares `∑_{k=0}^{N-1} (y_k - empiricalMean N y)^2` over `N` samples. -/
noncomputable def totalSS (N : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (y k - empiricalMean N y) ^ 2

theorem totalSS_def (N : ℕ) (y : ℕ → ℝ) :
    totalSS N y = ∑ k ∈ Finset.range N, (y k - empiricalMean N y) ^ 2 := by rfl

theorem totalSS_nonneg (N : ℕ) (y : ℕ → ℝ) : 0 ≤ totalSS N y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem totalSS_eq_residualSS_empiricalMean (N : ℕ) (y : ℕ → ℝ) :
    totalSS N y = residualSS N y (fun _ ↦ empiricalMean N y) := by rfl

/-- Single-output $R^2$-score quality-of-fit metric (in percent):
`100 * (1 - residualSS N y yHat / totalSS N y)`. -/
noncomputable def rSquaredScore (N : ℕ) (y yHat : ℕ → ℝ) : ℝ :=
  100 * (1 - residualSS N y yHat / totalSS N y)

theorem rSquaredScore_def (N : ℕ) (y yHat : ℕ → ℝ) :
    rSquaredScore N y yHat = 100 * (1 - residualSS N y yHat / totalSS N y) := by rfl

/-- Multi-output average $\overline{R^2}$-score `(1 / ny) * ∑_{i=1}^{ny} R^2_i`. -/
noncomputable def avgRSquaredScore (ny N : ℕ) (y yHat : ℕ → Fin ny → ℝ) : ℝ :=
  (1 / (ny : ℝ)) * ∑ i : Fin ny, rSquaredScore N (fun k ↦ y k i) (fun k ↦ yHat k i)

theorem avgRSquaredScore_def (ny N : ℕ) (y yHat : ℕ → Fin ny → ℝ) :
    avgRSquaredScore ny N y yHat =
      (1 / (ny : ℝ)) * ∑ i : Fin ny, rSquaredScore N (fun k ↦ y k i) (fun k ↦ yHat k i) := by rfl

/-- Upper bound `rSquaredScore N y yHat ≤ 100` whenever `0 < totalSS N y`. -/
theorem rSquaredScore_le_hundred {N : ℕ} {y : ℕ → ℝ} (hTSS : 0 < totalSS N y) (yHat : ℕ → ℝ) :
    rSquaredScore N y yHat ≤ 100 := by
  rw [rSquaredScore_def]
  have hq : 0 ≤ residualSS N y yHat / totalSS N y :=
    div_nonneg (residualSS_nonneg N y yHat) hTSS.le
  linarith

/-- Perfect $R^2$-score characterization: `rSquaredScore N y yHat = 100 ↔ ∀ k < N, yHat k = y k`
whenever `0 < totalSS N y`. -/
theorem rSquaredScore_eq_hundred_iff {N : ℕ} {y yHat : ℕ → ℝ} (hTSS : 0 < totalSS N y) :
    rSquaredScore N y yHat = 100 ↔ ∀ k < N, yHat k = y k := by
  rw [rSquaredScore_def, ← residualSS_eq_zero_iff N y yHat]
  have hne : totalSS N y ≠ 0 := hTSS.ne'
  constructor <;> intro h
  · have hdiv : residualSS N y yHat / totalSS N y = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hne
  · rw [h, zero_div, sub_zero, mul_one]

/-- The constant empirical-mean predictor achieves `rSquaredScore = 0` when `0 < totalSS N y`. -/
theorem rSquaredScore_mean_eq_zero {N : ℕ} {y : ℕ → ℝ} (hTSS : 0 < totalSS N y) :
    rSquaredScore N y (fun _ ↦ empiricalMean N y) = 0 := by
  rw [rSquaredScore_def, ← totalSS_eq_residualSS_empiricalMean, div_self hTSS.ne',
    sub_self, mul_zero]

/-- Order-reversal equivalence between $R^2$-score and residual sum of squares. -/
theorem rSquaredScore_le_rSquaredScore_iff_residualSS_ge {N : ℕ} {y yHat₁ yHat₂ : ℕ → ℝ}
    (hTSS : 0 < totalSS N y) :
    rSquaredScore N y yHat₁ ≤ rSquaredScore N y yHat₂ ↔
      residualSS N y yHat₂ ≤ residualSS N y yHat₁ := by
  rw [rSquaredScore_def, rSquaredScore_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (div_le_div_iff_of_pos_right hTSS).mp (by linarith)
  · have hdiv : residualSS N y yHat₂ / totalSS N y ≤ residualSS N y yHat₁ / totalSS N y :=
      div_le_div_of_nonneg_right h hTSS.le
    linarith

/-- For `0 < ny`, the multi-output average $\overline{R^2}$-score is at most `100` whenever every
output channel has positive total sum of squares. -/
theorem avgRSquaredScore_le_hundred {ny N : ℕ} (hny : 0 < ny) {y : ℕ → Fin ny → ℝ}
    (hTSS : ∀ i, 0 < totalSS N (fun k ↦ y k i)) (yHat : ℕ → Fin ny → ℝ) :
    avgRSquaredScore ny N y yHat ≤ 100 := by
  rw [avgRSquaredScore_def]
  have hsum : ∑ i : Fin ny, rSquaredScore N (fun k ↦ y k i) (fun k ↦ yHat k i) ≤
      ∑ _i : Fin ny, (100 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ rSquaredScore_le_hundred (hTSS i) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnyR : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  calc (1 / (ny : ℝ)) * ∑ i : Fin ny, rSquaredScore N (fun k ↦ y k i) (fun k ↦ yHat k i)
      ≤ (1 / (ny : ℝ)) * ((ny : ℝ) * 100) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 100 := by field_simp [hnyR.ne']

/-- Rational expression for canonical `NeuralNetwork.swish`: `x / (1 + exp (-x))`. -/
theorem swish_eq_div (x : ℝ) : NeuralNetwork.swish x = x / (1 + Real.exp (-x)) := by
  rw [NeuralNetwork.swish_def, Real.sigmoid, div_eq_mul_inv]

/-- Smoothness (`C^\infty`) of canonical `NeuralNetwork.swish` on `ℝ`. -/
theorem contDiff_swish : ContDiff ℝ ⊤ NeuralNetwork.swish :=
  NeuralNetwork.contDiff_swish

/-- Explicit rational derivative of canonical `NeuralNetwork.swish`, derived from
`NeuralNetwork.hasDerivAt_swish'`. -/
theorem hasDerivAt_swish (x : ℝ) :
    HasDerivAt NeuralNetwork.swish
      ((1 + Real.exp (-x) + x * Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2) x := by
  refine (NeuralNetwork.hasDerivAt_swish' x).congr_deriv ?_
  rw [NeuralNetwork.swishDeriv_def, Real.sigmoid]
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Parameter count of a single-hidden-layer feedforward network in `NeuralNetwork.ANN`. -/
theorem paramCount_shallowANN {nIn nHid nOut : ℕ}
    (L₁ : NeuralNetwork.AffineLayer nIn nHid) (L₂ : NeuralNetwork.AffineLayer nHid nOut) :
    (NeuralNetwork.ANN.mk nIn nOut (.cons L₁ (.single L₂))).paramCount =
      nHid * nIn + nHid + nOut * nHid + nOut := by
  rw [NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single]
  ring

/-- Exact parameter and split-variable counts for the KUKA industrial robot benchmark
(`f_x` with dims `[18, 36, 12]`, `f_y` with dims `[12, 24, 6]`, plus `12` initial states):
`1128`, `462`, `1590`, `1602`, and `3192`. -/
theorem robotBenchmarkParamCount_eq
    (L₁ : NeuralNetwork.AffineLayer (12 + 6) 36) (L₂ : NeuralNetwork.AffineLayer 36 12)
    (L₃ : NeuralNetwork.AffineLayer 12 24) (L₄ : NeuralNetwork.AffineLayer 24 6) :
    let fxNet := NeuralNetwork.ANN.mk (12 + 6) 12 (.cons L₁ (.single L₂))
    let fyNet := NeuralNetwork.ANN.mk 12 6 (.cons L₃ (.single L₄))
    fxNet.paramCount = 1128 ∧
      fyNet.paramCount = 462 ∧
      fxNet.paramCount + fyNet.paramCount = 1590 ∧
      fxNet.paramCount + fyNet.paramCount + 12 = 1602 ∧
      2 * (fxNet.paramCount + fyNet.paramCount) + 12 = 3192 := by
  intro fxNet fyNet
  have hfx : fxNet.paramCount = 1128 := by rw [paramCount_shallowANN]
  have hfy : fyNet.paramCount = 462 := by rw [paramCount_shallowANN]
  omega

/-- Refutation of the stated variable count `1650` for the KUKA industrial robot benchmark
(Section 4.3.1, `main.tex:657–658`): `1590 + 12 = 1602 ≠ 1650`. -/
theorem robotBenchmarkParamCount_ne_1650
    (L₁ : NeuralNetwork.AffineLayer (12 + 6) 36) (L₂ : NeuralNetwork.AffineLayer 36 12)
    (L₃ : NeuralNetwork.AffineLayer 12 24) (L₄ : NeuralNetwork.AffineLayer 24 6) :
    let fxNet := NeuralNetwork.ANN.mk (12 + 6) 12 (.cons L₁ (.single L₂))
    let fyNet := NeuralNetwork.ANN.mk 12 6 (.cons L₃ (.single L₄))
    fxNet.paramCount + fyNet.paramCount + 12 ≠ 1650 := by
  intro fxNet fyNet
  dsimp only [fxNet, fyNet]
  have h := (robotBenchmarkParamCount_eq L₁ L₂ L₃ L₄).2.2.2.1
  omega

end RSquaredSwishAndRobotBenchmark

end Papers.arxiv_2403_03827
