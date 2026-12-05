module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin,
   Chen Jiang, Dongyeop Kang, "BBScoreV2: Learning Time-Evolution and Latent Alignment from
   Stochastic Representation", arXiv:2405.17764 (v4), https://arxiv.org/abs/2405.17764. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17764.Model

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# BBScoreV2 Plug-In Log-Density and Kronecker Chi-Squared Calibration (`arXiv:2405.17764v4`,
Section 3.3)

This module formalizes the plug-in log-density `bbPlugInLogDensity` (underlying `BBScoreV2`), the
normalized Kronecker quadratic-form coherence score `bbScore`, its Kronecker whitening and
chi-squared distribution theory, and its self-MLE calibration from Zhang, Sheng, Lin, Jiang, and
Kang (`arXiv:2405.17764v4`, Section 3.3) under standard Lean axioms:

1. **Plug-in log-density (`bbPlugInLogDensity`)**: for a discrete sequence
   `barS : Fin (T + 1) → Fin d → ℝ` and a covariance estimate `SigmaHat ∈ ℝ^{d × d}`,
   `log p(barS | SigmaHat) = -(d(T-1)/2) log(2π) - (d/2) log det(Σ_T)`
   `- ((T-1)/2) log det(SigmaHat) - (1/2) tr(SigmaHat⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ)`, together with
   its exact identification with `Real.log (matrixNormalPDFReal ...)` and its affine reduction
   `bbPlugInLogDensity_eq_sub_bbScore` to `bbScore`.
2. **Kronecker quadratic form and whitening**: proves the trace identity
   `vec(X)ᵀ (Σ_T ⊗ Σ)⁻¹ vec(X) = tr(Σ⁻¹ X Σ_T⁻¹ Xᵀ)` (`kronecker_quadForm_eq_trace`), proves that
   whitening `vec(s - μ)` by `(Σ_T ⊗ Σ)⁻¹/²` yields a standard multivariate Gaussian vector
   `N(0, I_{(T-1)d})` (`hasLaw_whitened_vec_bridgeSeqProcess`,
   `hasLaw_cfcSqrt_inv_vec_bridgeSeqProcess`), and shows that the squared Euclidean norm equals
   the Kronecker Mahalanobis trace and follows a `χ²_{(T-1)d}` law
   (`hasLaw_bbQuadraticForm_chiSquared`).
3. **BBScore (`bbScore`)**: defines
   `B(barS | SigmaHat) = tr(SigmaHat⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ) / ((T - 1) d)`, establishes
   nonnegativity (`bbScore_nonneg`), characterizes vanishing and strict positivity via
   `s - μ = 0` vs `s - μ ≠ 0` (`bbScore_eq_zero_iff`, `bbScore_pos_iff`), proves almost-sure
   positivity under the generative Brownian bridge model (`ae_bbScore_pos`), establishes the
   scaled chi-squared law `((T - 1) d) * bbScore ~ χ²_{(T-1)d}` (`hasLaw_mul_bbScore_chiSquared`),
   unit expectation `E[bbScore] = 1` (`integral_bbScore_eq_one`), variance `2 / ((T - 1) d)`
   (`variance_bbScore_eq`), and self-MLE calibration `B(barS | SigmaHat_MLE(barS)) = 1`
   (`bbScore_self_mle`, `bbScore_eq_one_of_eq_self_mle`).

## Main declarations

* `Papers.«arxiv-2405.17764».bbPlugInLogDensity`,
  `Papers.«arxiv-2405.17764».bbPlugInLogDensity_def`,
  `Papers.«arxiv-2405.17764».bbPlugInLogDensity_eq_log_matrixNormalPDFReal`,
  `Papers.«arxiv-2405.17764».bbPlugInLogDensity_eq_sub_bbScore`.
* `Papers.«arxiv-2405.17764».kronecker_quadForm_eq_trace`,
  `Papers.«arxiv-2405.17764».mahalanobisForm_kronecker_vec`,
  `Papers.«arxiv-2405.17764».cfcSqrt_inv_eq_inv_cfcSqrt`,
  `Papers.«arxiv-2405.17764».norm_sq_whitened_vec_eq_trace`,
  `Papers.«arxiv-2405.17764».hasLaw_whitened_vec_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».hasLaw_cfcSqrt_inv_vec_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».hasLaw_bbQuadraticForm_chiSquared`.
* `Papers.«arxiv-2405.17764».bbScore`,
  `Papers.«arxiv-2405.17764».bbScore_def`,
  `Papers.«arxiv-2405.17764».bbScore_nonneg`,
  `Papers.«arxiv-2405.17764».bbScore_eq_zero_iff`,
  `Papers.«arxiv-2405.17764».bbScore_pos_iff`,
  `Papers.«arxiv-2405.17764».erratum_sec33_bbScore_zero_at_mean`,
  `Papers.«arxiv-2405.17764».hasLaw_mul_bbScore_chiSquared`,
  `Papers.«arxiv-2405.17764».ae_bbScore_pos`,
  `Papers.«arxiv-2405.17764».integral_bbScore_eq_one`,
  `Papers.«arxiv-2405.17764».variance_bbScore_eq`,
  `Papers.«arxiv-2405.17764».bbScore_self_mle`,
  `Papers.«arxiv-2405.17764».bbScore_eq_one_of_eq_self_mle`.

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 3.3 `Alignment in latent space`,
  Eq. (4), and `Definition [BBScoreV2]`).

## Formalization notes

* **Relation between `bbPlugInLogDensity`, `bbScore`, and `BBScoreV2`**: In `v4` (`acl_latex.tex`,
  Section 3.3), `Definition [BBScoreV2]` defines `BBScoreV2` via `log p(barS | Σ) / [d(T - 1)]`,
  corresponding to `bbPlugInLogDensity SigmaHat barS / ((T - 1) * d)`, while the `v1`
  quadratic-form derivation and positivity remark (`%The BBScoreV2 is always positive.`) are
  commented out. Here `bbPlugInLogDensity` formalizes `log p(barS | SigmaHat)` from Eq. (4),
  `bbScore` formalizes the normalized Kronecker quadratic form, and
  `bbPlugInLogDensity_eq_sub_bbScore`
  establishes their exact affine relation. For an arbitrary input sequence `barS` and
  positive-definite `SigmaHat`, `bbScore SigmaHat barS` is nonnegative (`≥ 0`), vanishing if and
  only if `seqCenteredMatrix barS = 0` (`erratum_sec33_bbScore_zero_at_mean`), while strict
  positivity `0 < bbScore` holds `P`-almost surely under the generative Brownian bridge process
  (`ae_bbScore_pos`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_17764

/-! ### Plug-in Log-Density and Kronecker Whitening -/

section PlugInAndWhitening

/-- Plug-in Brownian-bridge log-density
`log p(barS | SigmaHat) = -(d(T-1)/2) log(2π) - (d/2) log |Σ_T| - ((T-1)/2) log |SigmaHat|
- (1/2) tr(SigmaHat⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ)`. -/
def bbPlugInLogDensity {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (barS : Fin (T + 1) → Fin d → ℝ) : ℝ :=
  -((d : ℝ) * ((T - 1 : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi) -
    ((d : ℝ) / 2) * Real.log (bridgeCovMatrix T).det -
    (((T - 1 : ℕ) : ℝ) / 2) * Real.log SigmaHat.det -
    (1 / 2 : ℝ) *
      (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace

/-- Definitional unfolding of `bbPlugInLogDensity`. -/
theorem bbPlugInLogDensity_def {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    bbPlugInLogDensity SigmaHat barS =
      -((d : ℝ) * ((T - 1 : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((d : ℝ) / 2) * Real.log (bridgeCovMatrix T).det -
        (((T - 1 : ℕ) : ℝ) / 2) * Real.log SigmaHat.det -
        (1 / 2 : ℝ) *
          (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
            (seqCenteredMatrix barS)ᵀ).trace := by rfl

/-- For `2 ≤ T` and positive-definite `SigmaHat`, `bbPlugInLogDensity SigmaHat barS` equals the
logarithm of the matrix-normal density `matrixNormalPDFReal` of `seqInteriorMatrix barS`. -/
theorem bbPlugInLogDensity_eq_log_matrixNormalPDFReal {T d : ℕ} (hT : 2 ≤ T)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    bbPlugInLogDensity SigmaHat barS =
      Real.log (matrixNormalPDFReal (seqMeanMatrix barS) SigmaHat (bridgeCovMatrix T)
        (seqInteriorMatrix barS)) := by
  have hcov : (bridgeCovMatrix T).PosDef := bridgeCovMatrix_posDef hT
  have hpi : 0 < 2 * Real.pi := by positivity
  have hS_det : 0 < SigmaHat.det := hSigma.det_pos
  have hV_det : 0 < (bridgeCovMatrix T).det := hcov.det_pos
  rw [matrixNormalPDFReal_of_posDef (seqMeanMatrix barS) (seqInteriorMatrix barS) hSigma hcov]
  have hp1 : 0 < (2 * Real.pi) ^
      (-((Fintype.card (Fin d) : ℝ) * Fintype.card (Fin (T - 1))) / 2) :=
    Real.rpow_pos_of_pos hpi _
  have hp2 : 0 < SigmaHat.det ^ (-(Fintype.card (Fin (T - 1)) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hS_det _
  have hp3 : 0 < (bridgeCovMatrix T).det ^ (-(Fintype.card (Fin d) : ℝ) / 2) :=
    Real.rpow_pos_of_pos hV_det _
  have hp4 : 0 < Real.exp
      (-((bridgeCovMatrix T)⁻¹ * (seqInteriorMatrix barS - seqMeanMatrix barS)ᵀ *
        SigmaHat⁻¹ * (seqInteriorMatrix barS - seqMeanMatrix barS)).trace / 2) :=
    Real.exp_pos _
  rw [Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
    Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne',
    Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow hpi, Real.log_rpow hS_det, Real.log_rpow hV_det, Real.log_exp,
    ← seqCenteredMatrix_def, bbPlugInLogDensity_def]
  have htr : ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ * SigmaHat⁻¹ *
      seqCenteredMatrix barS).trace =
      (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace := by
    calc
      ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ * SigmaHat⁻¹ *
          seqCenteredMatrix barS).trace
          = ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ *
              (SigmaHat⁻¹ * seqCenteredMatrix barS)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((SigmaHat⁻¹ * seqCenteredMatrix barS) *
            ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
            (seqCenteredMatrix barS)ᵀ).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Fintype.card_fin]
  ring

/-- Kronecker quadratic form trace identity:
`vec(X)ᵀ (Σ_T ⊗ Σ)⁻¹ vec(X) = tr(Σ⁻¹ X Σ_T⁻¹ Xᵀ)`. -/
theorem kronecker_quadForm_eq_trace {T d : ℕ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    X.vec ⬝ᵥ (bridgeCovMatrix T ⊗ₖ Sigma)⁻¹ *ᵥ X.vec =
      (Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹ * Xᵀ).trace := by
  rw [Matrix.inv_kronecker,
    (isSymm_bridgeCovMatrix T).inv.vec_dotProduct_kronecker_mulVec_vec X Sigma⁻¹ X]
  calc
    (Xᵀ * Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹).trace
        = (Xᵀ * (Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹) * Xᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹ * Xᵀ).trace := by
          simp only [Matrix.mul_assoc]

/-- The Mahalanobis quadratic form of `bridgeCovMatrix T ⊗ₖ Σ` evaluated at `vec(X)` equals
`tr(Σ⁻¹ X Σ_T⁻¹ Xᵀ)`. -/
theorem mahalanobisForm_kronecker_vec {T d : ℕ} (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    mahalanobisForm (bridgeCovMatrix T ⊗ₖ Sigma) (WithLp.toLp 2 X.vec) =
      (Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹ * Xᵀ).trace := by
  rw [mahalanobisForm_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm, kronecker_quadForm_eq_trace]

/-- For a real positive-definite matrix `S`, the functional-calculus square root of `S⁻¹` equals
the matrix inverse of `CFC.sqrt S`. -/
theorem cfcSqrt_inv_eq_inv_cfcSqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S⁻¹ = (CFC.sqrt S)⁻¹ := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hinv_sq : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    conv_rhs => rw [← hsq, Matrix.mul_inv_rev]
  exact CFC.sqrt_unique hinv_sq (posDef_inv_cfcSqrt hS).posSemidef.nonneg

/-- Squared Euclidean norm of the whitened vector `(Σ_T ⊗ Σ)⁻¹/² vec(X)` equals the trace
quadratic form `tr(Σ⁻¹ X Σ_T⁻¹ Xᵀ)`. -/
theorem norm_sq_whitened_vec_eq_trace {T d : ℕ} (hT : 2 ≤ T)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosDef)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    ‖((CFC.sqrt (bridgeCovMatrix T ⊗ₖ Sigma))⁻¹).toEuclideanLin (WithLp.toLp 2 X.vec)‖ ^ 2 =
      (Sigma⁻¹ * X * (bridgeCovMatrix T)⁻¹ * Xᵀ).trace := by
  rw [← mahalanobisForm_eq_norm_sq_inv_cfcSqrt ((bridgeCovMatrix_posDef hT).kronecker hSigma),
    mahalanobisForm_kronecker_vec]

/-- **Gaussian whitening law**: under `IsIndepPreBrownian W P`, `2 ≤ T`, and
`(Wmat * Wmatᵀ).PosDef`, the whitened vector
`(CFC.sqrt (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ)))⁻¹ vec(s - μ)` has standard multivariate
Gaussian law `multivariateGaussian 0 1`. -/
theorem hasLaw_whitened_vec_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    HasLaw
      (fun ω ↦ ((CFC.sqrt (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ)))⁻¹).toEuclideanLin
        (WithLp.toLp 2 (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)).vec))
      (multivariateGaussian 0
        (1 : Matrix (Fin (T - 1) × Fin d) (Fin (T - 1) × Fin d) ℝ)) P := by
  have hkron : (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ)).PosDef :=
    (bridgeCovMatrix_posDef hT).kronecker hSigma
  have hvec := hasLaw_vec_seqCenteredMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  simpa only [map_zero] using hasLaw_inv_cfcSqrt_multivariateGaussian hkron hvec

/-- Equivalent Gaussian whitening law written with `CFC.sqrt ((bridgeCovMatrix T ⊗ₖ Σ)⁻¹)`. -/
theorem hasLaw_cfcSqrt_inv_vec_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    HasLaw
      (fun ω ↦ (CFC.sqrt (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ))⁻¹).toEuclideanLin
        (WithLp.toLp 2 (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)).vec))
      (multivariateGaussian 0
        (1 : Matrix (Fin (T - 1) × Fin d) (Fin (T - 1) × Fin d) ℝ)) P := by
  have hkron : (bridgeCovMatrix T ⊗ₖ (Wmat * Wmatᵀ)).PosDef :=
    (bridgeCovMatrix_posDef hT).kronecker hSigma
  rw [cfcSqrt_inv_eq_inv_cfcSqrt hkron]
  exact hasLaw_whitened_vec_bridgeSeqProcess hW hT s₀ sT hSigma

/-- **Chi-squared law of the Kronecker quadratic form**: under `IsIndepPreBrownian W P`, `2 ≤ T`,
and `(Wmat * Wmatᵀ).PosDef`, the quadratic form
`tr((Wmat * Wmatᵀ)⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ)` has law `chiSquaredMeasure ((T - 1) * d)`. -/
theorem hasLaw_bbQuadraticForm_chiSquared {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    HasLaw
      (fun ω ↦
        ((Wmat * Wmatᵀ)⁻¹ * seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) *
          (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω))ᵀ).trace)
      (chiSquaredMeasure (((T - 1) * d : ℕ) : ℝ)) P := by
  have hmat := hasLaw_seqCenteredMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  have hchi := hasLaw_trace_inv_mul_matrixNormal hSigma (bridgeCovMatrix_posDef hT) hmat
  have hcard :
      ((Fintype.card (Fin d) : ℝ) * (Fintype.card (Fin (T - 1)) : ℝ)) =
        (((T - 1) * d : ℕ) : ℝ) := by
    simp only [Fintype.card_fin, Nat.cast_mul, mul_comm]
  simpa only [sub_zero, hcard] using hchi

end PlugInAndWhitening

/-! ### BBScore Definition, Calibration, and Moments -/

section BBScoreTheory

/-- **BBScore**: normalized Kronecker Mahalanobis quadratic form
`B(barS | SigmaHat) = tr(SigmaHat⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ) / ((T - 1) d)`. -/
def bbScore {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (barS : Fin (T + 1) → Fin d → ℝ) : ℝ :=
  (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
    (seqCenteredMatrix barS)ᵀ).trace / (((T - 1) * d : ℕ) : ℝ)

/-- Definitional unfolding of `bbScore`. -/
theorem bbScore_def {T d : ℕ} (SigmaHat : Matrix (Fin d) (Fin d) ℝ)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    bbScore SigmaHat barS =
      (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace / (((T - 1) * d : ℕ) : ℝ) := by rfl

/-- For `2 ≤ T` and positive-definite `SigmaHat`, `bbScore SigmaHat barS` is nonnegative. -/
theorem bbScore_nonneg {T d : ℕ} (hT : 2 ≤ T)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    0 ≤ bbScore SigmaHat barS := by
  rw [bbScore_def, ← norm_sq_whitened_vec_eq_trace hT hSigma (seqCenteredMatrix barS)]
  exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- For `2 ≤ T`, `1 ≤ d`, and positive-definite `SigmaHat`, `bbScore SigmaHat barS = 0` holds if
and only if `seqCenteredMatrix barS = 0`. -/
theorem bbScore_eq_zero_iff {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    bbScore SigmaHat barS = 0 ↔ seqCenteredMatrix barS = 0 := by
  have hden_pos : (0 : ℝ) < (((T - 1) * d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [bbScore_def, div_eq_zero_iff, or_iff_left hden_pos.ne',
    ← mahalanobisForm_kronecker_vec,
    mahalanobisForm_eq_zero_iff ((bridgeCovMatrix_posDef hT).kronecker hSigma)]
  constructor
  · intro h0
    have hvec : (seqCenteredMatrix barS).vec = 0 := congrArg WithLp.ofLp h0
    exact Matrix.vec_eq_zero_iff.mp hvec
  · intro h0
    rw [h0, Matrix.vec_zero]
    rfl

/-- For `2 ≤ T`, `1 ≤ d`, and positive-definite `SigmaHat`, `0 < bbScore SigmaHat barS` holds if
and only if `seqCenteredMatrix barS ≠ 0`. -/
theorem bbScore_pos_iff {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    (barS : Fin (T + 1) → Fin d → ℝ) :
    0 < bbScore SigmaHat barS ↔ seqCenteredMatrix barS ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ (bbScore_eq_zero_iff hT hd hSigma barS).not.mp hne.symm, fun hne ↦ ?_⟩
  exact ⟨bbScore_nonneg hT hSigma barS,
    Ne.symm ((bbScore_eq_zero_iff hT hd hSigma barS).not.mpr hne)⟩

/-- **Zero-at-mean boundary counterexample**: for `T = 3`, `d = 2`, `SigmaHat = 1`, and the
non-constant linear interpolation trajectory `barS t = seqMeanAt ![0, 0] ![3, 0] 3 t.1`, all
positivity hypotheses (`2 ≤ T`, `1 ≤ d`, `SigmaHat.PosDef`, `s₀ ≠ sT`) hold, yet
`bbScore SigmaHat barS = 0`. -/
theorem erratum_sec33_bbScore_zero_at_mean :
    let s₀ : Fin 2 → ℝ := ![0, 0]
    let sT : Fin 2 → ℝ := ![3, 0]
    let barS : Fin (3 + 1) → Fin 2 → ℝ := fun t ↦ seqMeanAt s₀ sT 3 (t.1 : ℝ)
    2 ≤ 3 ∧ 1 ≤ 2 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      s₀ ≠ sT ∧ barS 0 = s₀ ∧ barS (Fin.last 3) = sT ∧
      bbScore (1 : Matrix (Fin 2) (Fin 2) ℝ) barS = 0 := by
  dsimp only
  let s₀ : Fin 2 → ℝ := ![0, 0]
  let sT : Fin 2 → ℝ := ![3, 0]
  let barS : Fin (3 + 1) → Fin 2 → ℝ := fun t ↦ seqMeanAt s₀ sT 3 (t.1 : ℝ)
  have hs_ne : s₀ ≠ sT := by
    intro h
    have h0 := congrFun h 0
    norm_num [s₀, sT] at h0
  have hbar0 : barS 0 = s₀ := by
    simp [barS]
  have hbarT : barS (Fin.last 3) = sT := by
    simpa [barS, Fin.val_last] using seqMeanAt_self s₀ sT (by decide : 3 ≠ 0)
  have hcent : seqCenteredMatrix barS = 0 := by
    ext r j
    simp [seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply, barS]
  refine ⟨by decide, by decide, Matrix.PosDef.one, hs_ne, hbar0, hbarT, ?_⟩
  exact (bbScore_eq_zero_iff (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) Matrix.PosDef.one barS).mpr
    hcent

/-- **Scaled chi-squared law of BBScore**: under `IsIndepPreBrownian W P`, `2 ≤ T`, and
`(Wmat * Wmatᵀ).PosDef`, `((T - 1) * d) * bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess ...)` has
law `chiSquaredMeasure ((T - 1) * d)`. -/
theorem hasLaw_mul_bbScore_chiSquared {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    HasLaw
      (fun ω ↦ (((T - 1) * d : ℕ) : ℝ) *
        bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω))
      (chiSquaredMeasure (((T - 1) * d : ℕ) : ℝ)) P := by
  have := hW.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [mul_zero, Nat.cast_zero, zero_mul, chiSquaredMeasure_zero]
    exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ rfl)
  · have hden_ne : (((T - 1) * d : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.mul_pos (by omega) hd)).ne'
    have hfun :
        (fun ω ↦ (((T - 1) * d : ℕ) : ℝ) *
          bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω)) =
        fun ω ↦
          ((Wmat * Wmatᵀ)⁻¹ * seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω) *
            (bridgeCovMatrix T)⁻¹ *
            (seqCenteredMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω))ᵀ).trace := by
      ext ω
      rw [bbScore_def, mul_div_cancel₀ _ hden_ne]
    rw [hfun]
    exact hasLaw_bbQuadraticForm_chiSquared hW hT s₀ sT hSigma

/-- **Almost-sure positivity of BBScore**: under `IsIndepPreBrownian W P`, `2 ≤ T`, `1 ≤ d`, and
`(Wmat * Wmatᵀ).PosDef`, `0 < bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess ...)` holds `P`-almost
surely. -/
theorem ae_bbScore_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (hd : 1 ≤ d) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    ∀ᵐ ω ∂P, 0 < bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω) := by
  have hk_pos : (0 : ℝ) < (((T - 1) * d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hlaw := hasLaw_mul_bbScore_chiSquared hW hT s₀ sT hSigma
  have hae : ∀ᵐ ω ∂P,
      0 < (((T - 1) * d : ℕ) : ℝ) *
        bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω) :=
    (hlaw.ae_iff (measurable_const.lt measurable_id)).mpr (ae_pos_chiSquaredMeasure hk_pos)
  filter_upwards [hae] with ω hω
  exact pos_of_mul_pos_right hω (Nat.cast_nonneg _)

/-- **Unit expectation of BBScore**: under `IsIndepPreBrownian W P`, `2 ≤ T`, `1 ≤ d`, and
`(Wmat * Wmatᵀ).PosDef`, the expected BBScore under the true covariance equals `1`. -/
theorem integral_bbScore_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (hd : 1 ≤ d) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    ∫ ω, bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω) ∂P = 1 := by
  let k : ℝ := (((T - 1) * d : ℕ) : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hlaw := hasLaw_mul_bbScore_chiSquared hW hT s₀ sT hSigma
  have hfun :
      (fun ω ↦ bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω)) =
      fun ω ↦ k⁻¹ * (k * bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω)) := by
    ext ω
    rw [inv_mul_cancel_left₀ hk_pos.ne']
  rw [hfun, integral_const_mul, hlaw.integral_eq, integral_id_chiSquaredMeasure hk_pos.le,
    inv_mul_cancel₀ hk_pos.ne']

/-- **Variance of BBScore**: under `IsIndepPreBrownian W P`, `2 ≤ T`, `1 ≤ d`, and
`(Wmat * Wmatᵀ).PosDef`, the variance of BBScore under the true covariance equals
`2 / ((T - 1) d)`. -/
theorem variance_bbScore_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (hd : 1 ≤ d) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    Var[fun ω ↦ bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω); P] =
      2 / (((T - 1) * d : ℕ) : ℝ) := by
  let k : ℝ := (((T - 1) * d : ℕ) : ℝ)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hlaw := hasLaw_mul_bbScore_chiSquared hW hT s₀ sT hSigma
  have hfun :
      (fun ω ↦ bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω)) =
      fun ω ↦ k⁻¹ * (k * bbScore (Wmat * Wmatᵀ) (bridgeSeqProcess T d s₀ sT Wmat W ω)) := by
    ext ω
    rw [inv_mul_cancel_left₀ hk_pos.ne']
  rw [hfun, variance_const_mul, hlaw.variance_eq, variance_id_chiSquaredMeasure hk_pos.le]
  change (k⁻¹) ^ 2 * (2 * k) = 2 / k
  field_simp [hk_pos.ne']

/-- **Self-MLE calibration of BBScore**: when `2 ≤ T`, `1 ≤ d`, and the single-sequence MLE
`SigmaHat = (T - 1)⁻¹ • ((s - μ) Σ_T⁻¹ (s - μ)ᵀ)` is positive definite,
`bbScore SigmaHat barS = 1`. -/
theorem bbScore_self_mle {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d)
    (barS : Fin (T + 1) → Fin d → ℝ)
    (hSigma : (((T - 1 : ℝ))⁻¹ •
      (seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ)).PosDef) :
    bbScore (((T - 1 : ℝ))⁻¹ •
      (seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ)) barS = 1 := by
  let S : Matrix (Fin d) (Fin d) ℝ :=
    seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ
  let SigmaHat : Matrix (Fin d) (Fin d) ℝ := ((T - 1 : ℝ))⁻¹ • S
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_eq : S = ((T : ℝ) - 1) • SigmaHat := by
    simp only [SigmaHat, smul_inv_smul₀ hTm1_pos.ne']
  have hunit : IsUnit SigmaHat.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  have htr : (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
      (seqCenteredMatrix barS)ᵀ).trace = ((T : ℝ) - 1) * (d : ℝ) := by
    calc
      (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace
          = (SigmaHat⁻¹ * S).trace := by simp only [S, Matrix.mul_assoc]
      _ = (SigmaHat⁻¹ * (((T : ℝ) - 1) • SigmaHat)).trace := by rw [hS_eq]
      _ = (((T : ℝ) - 1) • (SigmaHat⁻¹ * SigmaHat)).trace := by rw [mul_smul_comm]
      _ = (((T : ℝ) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace := by
          rw [Matrix.nonsing_inv_mul SigmaHat hunit]
      _ = ((T : ℝ) - 1) * (d : ℝ) := by
          rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hden : (((T - 1) * d : ℕ) : ℝ) = ((T : ℝ) - 1) * (d : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  change (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
    (seqCenteredMatrix barS)ᵀ).trace / (((T - 1) * d : ℕ) : ℝ) = 1
  rw [htr, hden, div_self (mul_pos hTm1_pos hd_pos).ne']

/-- Self-MLE calibration stated for an arbitrary `SigmaHat` equal to the single-sequence MLE. -/
theorem bbScore_eq_one_of_eq_self_mle {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d)
    {SigmaHat : Matrix (Fin d) (Fin d) ℝ} (hSigma : SigmaHat.PosDef)
    (barS : Fin (T + 1) → Fin d → ℝ)
    (hEq : SigmaHat = ((T - 1 : ℝ))⁻¹ •
      (seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ)) :
    bbScore SigmaHat barS = 1 := by
  subst hEq
  exact bbScore_self_mle hT hd barS hSigma

/-- **Exact affine relation between plug-in log-density and BBScore**: for `2 ≤ T` and `1 ≤ d`,
`bbPlugInLogDensity SigmaHat barS` decomposes linearly in `bbScore SigmaHat barS` with slope
`-(T - 1) d / 2`. -/
theorem bbPlugInLogDensity_eq_sub_bbScore {T d : ℕ} (hT : 2 ≤ T) (hd : 1 ≤ d)
    (SigmaHat : Matrix (Fin d) (Fin d) ℝ) (barS : Fin (T + 1) → Fin d → ℝ) :
    bbPlugInLogDensity SigmaHat barS =
      -((d : ℝ) * ((T - 1 : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((d : ℝ) / 2) * Real.log (bridgeCovMatrix T).det -
        (((T - 1 : ℕ) : ℝ) / 2) * Real.log SigmaHat.det -
        (((T - 1) * d : ℕ) : ℝ) / 2 * bbScore SigmaHat barS := by
  have hden_ne : (((T - 1) * d : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))).ne'
  rw [bbPlugInLogDensity_def, bbScore_def]
  have hterm :
      (1 / 2 : ℝ) *
        (SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace =
      (((T - 1) * d : ℕ) : ℝ) / 2 *
        ((SigmaHat⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace / (((T - 1) * d : ℕ) : ℝ)) := by
    field_simp [hden_ne]
  rw [hterm]

end BBScoreTheory

end Papers.arxiv_2405_17764

end
