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

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2405_17764.Model

import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Brownian Bridge Sequence Likelihood (`arXiv:2405.17764v4`, Section 3.3 and Appendix C.1)

This module formalizes the single-sequence and multi-sequence Brownian bridge likelihood and
log-likelihood functions, their Kronecker determinant and quadratic-form derivations, and their
stochastic expectation, covariance, and Radon–Nikodym Lebesgue density (`HasPDF` / `pdf`) bridges
from Section 3.2 Eq. (3), Section 3.3 (Proposition 1), and Appendix C.1 of Zhang, Sheng, Lin,
Jiang, and Kang (`arXiv:2405.17764v4`), proved under standard Lean axioms:

1. **Single-sequence likelihood and Kronecker identities (`seqLikelihood`, `seqLogLik`,
   `det_bridgeCovMatrix_kronecker`, `vec_seqCenteredMatrix_quadForm`)**: defines
   `L(Σ | \bar{s})` and `ℓ(Σ | \bar{s})`, proves `det (Σ_T ⊗ Σ) = |Σ_T|^d |Σ|^{T - 1}` and the
   Kronecker quadratic-form trace identity, and identifies `seqLikelihood` and `seqLogLik` with
   `matrixNormalPDFReal` and `multivariateGaussianPDFReal`.
2. **Multi-sequence likelihood and corrected log-likelihood (`multiSeqLikelihood`,
   `multiSeqLogLik`)**: defines `L(Σ | {\bar{s}_i}) = ∏ i, L(Σ | \bar{s}_i)` and
   `ℓ(Σ | {\bar{s}_i}) = ∑ i, ℓ(Σ | \bar{s}_i)` with leading minus sign on
   `-(d ∑ (T_i - 1) / 2) log(2π)`, proving `Real.log (multiSeqLikelihood barS Σ) =
   multiSeqLogLik barS Σ` and agreement with `matrixNormalMultiLogLik`.
3. **Stochastic moments and Radon–Nikodym Lebesgue densities
   (`integral_bridgeSeqProcess_sub_seqMeanAt`, `covariance_bridgeSeqProcess_interior`,
   `hasPDF_seqInteriorMatrix_bridgeSeqProcess`, `pdf_seqInteriorMatrix_bridgeSeqProcess`,
   `hasLaw_pi_seqInteriorMatrix_bridgeSeqProcess`,
   `hasPDF_pi_seqInteriorMatrix_bridgeSeqProcess`,
   `pdf_pi_seqInteriorMatrix_bridgeSeqProcess`)**: proves `E[s_t - μ_t] = 0` and
   `Cov[s_t, s_{t'}] = [Σ_T]_{t, t'} (W Wᵀ)` on the interior grid, and links `seqLikelihood` and
   `multiSeqLikelihood` via `seqWithInterior` to the single- and multi-sequence Lebesgue densities
   of `bridgeSeqProcess`.
4. **Source statement discrepancy (`paperPrintedMultiSeqLogLik`,
   `erratum_thm1_sign_counterexample`)**: records the leading sign discrepancy on
   `(d ∑ (T_i - 1) / 2) log(2π)` and exhibits a non-degenerate counterexample.

## Main declarations

* `Papers.«arxiv-2405.17764».seqLikelihood`, `Papers.«arxiv-2405.17764».seqLogLik`,
  `Papers.«arxiv-2405.17764».det_bridgeCovMatrix_kronecker`,
  `Papers.«arxiv-2405.17764».vec_seqCenteredMatrix_quadForm`,
  `Papers.«arxiv-2405.17764».seqLikelihood_eq_matrixNormalPDFReal`,
  `Papers.«arxiv-2405.17764».seqLikelihood_eq_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2405.17764».log_seqLikelihood`.
* `Papers.«arxiv-2405.17764».multiSeqLikelihood`, `Papers.«arxiv-2405.17764».multiSeqLogLik`,
  `Papers.«arxiv-2405.17764».multiSeqLogLik_eq_sum_seqLogLik`,
  `Papers.«arxiv-2405.17764».log_multiSeqLikelihood`,
  `Papers.«arxiv-2405.17764».multiSeqLogLik_eq_matrixNormalMultiLogLik`.
* `Papers.«arxiv-2405.17764».integral_bridgeSeqProcess_sub_seqMeanAt`,
  `Papers.«arxiv-2405.17764».covariance_bridgeSeqProcess_interior`,
  `Papers.«arxiv-2405.17764».seqWithInterior`,
  `Papers.«arxiv-2405.17764».hasPDF_seqInteriorMatrix_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».pdf_seqInteriorMatrix_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».hasLaw_pi_seqInteriorMatrix_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».hasPDF_pi_seqInteriorMatrix_bridgeSeqProcess`,
  `Papers.«arxiv-2405.17764».pdf_pi_seqInteriorMatrix_bridgeSeqProcess`.
* `Papers.«arxiv-2405.17764».paperPrintedMultiSeqLogLik`,
  `Papers.«arxiv-2405.17764».erratum_thm1_sign_counterexample`.

## Source correspondence

* `acl_latex.tex` (`arXiv:2405.17764v4`, EMNLP 2025, Section 3.2 Eq. (3), Section 3.3
  Proposition 1, and Appendix C.1).

## Formalization notes

* **Multi-sequence log-likelihood leading sign** (Section 3.2 Eq. (3) / Section 3.3 Proposition 1):
  the displayed formula for `ℓ(Σ | {\bar{s}_i}_{i=1}^n)` in Eq. (3) prints
  `+(d ∑_{i=1}^n (T_i - 1) / 2) log(2π)`, whereas the single-sequence log-density in Eq. (4) and
  the derivation in Appendix C.1 have `-(d ∑_{i=1}^n (T_i - 1) / 2) log(2π)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Kronecker Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_17764

/-! ### 1. Single-Sequence Likelihood, Log-Likelihood, and Kronecker Identities -/

section SingleSequence

private lemma trace_transpose_mul_inv_mul_mul_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (Y : Matrix m n ℝ) (B : Matrix n n ℝ) :
    (Yᵀ * A⁻¹ * Y * B⁻¹).trace = (A⁻¹ * Y * B⁻¹ * Yᵀ).trace := by
  calc
    (Yᵀ * A⁻¹ * Y * B⁻¹).trace = (Yᵀ * (A⁻¹ * Y * B⁻¹)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A⁻¹ * Y * B⁻¹) * Yᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * Y * B⁻¹ * Yᵀ).trace := by simp only [Matrix.mul_assoc]

/-- Single-sequence likelihood `L(Σ | \bar{s})` of a discrete Brownian bridge trajectory
`barS : Fin (T + 1) → Fin d → ℝ` under spatial covariance matrix `U : Matrix (Fin d) (Fin d) ℝ`:
`(2π)^{-d(T-1)/2} |Σ_T|^{-d/2} |U|^{-(T-1)/2} exp(-tr(U⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ) / 2)`. -/
def seqLikelihood {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((d : ℝ) * ((T - 1 : ℕ) : ℝ)) / 2) *
    (bridgeCovMatrix T).det ^ (-(d : ℝ) / 2) *
    U.det ^ (-(((T - 1 : ℕ) : ℝ)) / 2) *
    Real.exp (-(U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
      (seqCenteredMatrix barS)ᵀ).trace / 2)

/-- Unfolding lemma for `seqLikelihood`. -/
theorem seqLikelihood_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    seqLikelihood barS U =
      (2 * Real.pi) ^ (-((d : ℝ) * ((T - 1 : ℕ) : ℝ)) / 2) *
        (bridgeCovMatrix T).det ^ (-(d : ℝ) / 2) *
        U.det ^ (-(((T - 1 : ℕ) : ℝ)) / 2) *
        Real.exp (-(U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace / 2) := by rfl

/-- For positive-definite `U` and `2 ≤ T`, `seqLikelihood barS U` is strictly positive. -/
theorem seqLikelihood_pos {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : 2 ≤ T) :
    0 < seqLikelihood barS U := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcov : 0 < (bridgeCovMatrix T).det := (bridgeCovMatrix_posDef hT).det_pos
  have hU_det : 0 < U.det := hU.det_pos
  rw [seqLikelihood_def]
  positivity

/-- Single-sequence log-likelihood `ℓ(Σ | \bar{s})` of a discrete Brownian bridge trajectory
`barS : Fin (T + 1) → Fin d → ℝ`:
`-d(T-1)/2 log(2π) - d/2 log|Σ_T| - (T-1)/2 log|U| - tr(U⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ) / 2`. -/
def seqLogLik {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -((d : ℝ) * ((T - 1 : ℕ) : ℝ)) / 2 * Real.log (2 * Real.pi) -
    (d : ℝ) / 2 * Real.log (bridgeCovMatrix T).det -
    ((T - 1 : ℕ) : ℝ) / 2 * Real.log U.det -
    (1 / 2 : ℝ) * (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
      (seqCenteredMatrix barS)ᵀ).trace

/-- Unfolding lemma for `seqLogLik`. -/
theorem seqLogLik_def {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    seqLogLik barS U =
      -((d : ℝ) * ((T - 1 : ℕ) : ℝ)) / 2 * Real.log (2 * Real.pi) -
        (d : ℝ) / 2 * Real.log (bridgeCovMatrix T).det -
        ((T - 1 : ℕ) : ℝ) / 2 * Real.log U.det -
        (1 / 2 : ℝ) * (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace := by rfl

/-- For `1 ≤ T`, `seqLogLik barS U` written with real subtraction `(T : ℝ) - 1`. -/
theorem seqLogLik_eq_of_one_le {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (hT : 1 ≤ T) :
    seqLogLik barS U =
      -((d : ℝ) * ((T : ℝ) - 1)) / 2 * Real.log (2 * Real.pi) -
        (d : ℝ) / 2 * Real.log (bridgeCovMatrix T).det -
        ((T : ℝ) - 1) / 2 * Real.log U.det -
        (1 / 2 : ℝ) * (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
          (seqCenteredMatrix barS)ᵀ).trace := by
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
  rw [seqLogLik_def, hcast]

/-- Kronecker determinant identity `det (Σ_T ⊗ U) = |Σ_T|^d * |U|^{T - 1}`. -/
theorem det_bridgeCovMatrix_kronecker (T d : ℕ) (U : Matrix (Fin d) (Fin d) ℝ) :
    (bridgeCovMatrix T ⊗ₖ U).det = (bridgeCovMatrix T).det ^ d * U.det ^ (T - 1) := by
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

/-- Kronecker quadratic form trace identity
`vec(s - μ)ᵀ (Σ_T ⊗ U)⁻¹ vec(s - μ) = tr(U⁻¹ (s - μ) Σ_T⁻¹ (s - μ)ᵀ)`. -/
theorem vec_seqCenteredMatrix_quadForm {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    (seqCenteredMatrix barS).vec ⬝ᵥ
        (bridgeCovMatrix T ⊗ₖ U)⁻¹ *ᵥ (seqCenteredMatrix barS).vec =
      (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace := by
  rw [Matrix.inv_kronecker, Matrix.vec_dotProduct_kronecker_mulVec_vec,
    Matrix.transpose_nonsing_inv, (isSymm_bridgeCovMatrix T).eq]
  exact trace_transpose_mul_inv_mul_mul_inv U (seqCenteredMatrix barS) (bridgeCovMatrix T)

/-- Mahalanobis form identity for the vectorized centered sequence `vec(s - μ)` under Kronecker
covariance `Σ_T ⊗ U`. -/
theorem mahalanobisForm_bridgeCovMatrix_kronecker_vec {T d : ℕ}
    (barS : Fin (T + 1) → Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    mahalanobisForm (bridgeCovMatrix T ⊗ₖ U)
        (WithLp.toLp 2 (seqCenteredMatrix barS).vec) =
      (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace := by
  rw [mahalanobisForm_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
  rw [dotProduct_comm, vec_seqCenteredMatrix_quadForm]

/-- For positive-definite `U` and `2 ≤ T`, `seqLikelihood barS U` equals the matrix-normal
density `matrixNormalPDFReal (seqMeanMatrix barS) U (bridgeCovMatrix T)
(seqInteriorMatrix barS)`. -/
theorem seqLikelihood_eq_matrixNormalPDFReal {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : 2 ≤ T) :
    seqLikelihood barS U =
      matrixNormalPDFReal (seqMeanMatrix barS) U (bridgeCovMatrix T)
        (seqInteriorMatrix barS) := by
  have htr : ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ * U⁻¹ *
      seqCenteredMatrix barS).trace =
      (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
        (seqCenteredMatrix barS)ᵀ).trace := by
    calc
      ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ * U⁻¹ * seqCenteredMatrix barS).trace
          = (((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ) *
              (U⁻¹ * seqCenteredMatrix barS)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U⁻¹ * seqCenteredMatrix barS) *
              ((bridgeCovMatrix T)⁻¹ * (seqCenteredMatrix barS)ᵀ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
              (seqCenteredMatrix barS)ᵀ).trace := by simp only [Matrix.mul_assoc]
  rw [seqLikelihood_def,
    matrixNormalPDFReal_of_posDef (seqMeanMatrix barS) (seqInteriorMatrix barS)
      hU (bridgeCovMatrix_posDef hT),
    ← seqCenteredMatrix_def, htr]
  simp only [Fintype.card_fin]
  ring

/-- For positive-definite `U` and `2 ≤ T`, `seqLikelihood barS U` equals the centered
multivariate normal density of `vec(s - μ)` with Kronecker covariance `Σ_T ⊗ U`. -/
theorem seqLikelihood_eq_multivariateGaussianPDFReal {T d : ℕ}
    (barS : Fin (T + 1) → Fin d → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.PosDef) (hT : 2 ≤ T) :
    seqLikelihood barS U =
      multivariateGaussianPDFReal 0 (bridgeCovMatrix T ⊗ₖ U)
        (WithLp.toLp 2 (seqCenteredMatrix barS).vec) := by
  have hcov_det : 0 ≤ (bridgeCovMatrix T).det := (bridgeCovMatrix_posDef hT).det_pos.le
  have hU_det : 0 ≤ U.det := hU.det_pos.le
  rw [seqLikelihood_def, multivariateGaussianPDFReal_def]
  simp only [sub_zero, ← mahalanobisForm_def, mahalanobisForm_bridgeCovMatrix_kronecker_vec,
    det_bridgeCovMatrix_kronecker, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [Real.mul_rpow (pow_nonneg hcov_det d) (pow_nonneg hU_det (T - 1)),
    ← Real.rpow_natCast_mul hcov_det, ← Real.rpow_natCast_mul hU_det]
  ring_nf

/-- For positive-definite `U` and `2 ≤ T`, `Real.log (seqLikelihood barS U)` equals
`seqLogLik barS U`. -/
theorem log_seqLikelihood {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : 2 ≤ T) :
    Real.log (seqLikelihood barS U) = seqLogLik barS U := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcov_det : 0 < (bridgeCovMatrix T).det := (bridgeCovMatrix_posDef hT).det_pos
  have hU_det : 0 < U.det := hU.det_pos
  have hp1 : 0 < (2 * Real.pi) ^ (-((d : ℝ) * ((T - 1 : ℕ) : ℝ)) / 2) :=
    Real.rpow_pos_of_pos hpi _
  have hp2 : 0 < (bridgeCovMatrix T).det ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hcov_det _
  have hp3 : 0 < U.det ^ (-(((T - 1 : ℕ) : ℝ)) / 2) := Real.rpow_pos_of_pos hU_det _
  have hp4 : 0 < Real.exp (-(U⁻¹ * seqCenteredMatrix barS * (bridgeCovMatrix T)⁻¹ *
      (seqCenteredMatrix barS)ᵀ).trace / 2) := Real.exp_pos _
  rw [seqLikelihood_def, seqLogLik_def,
    Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
    Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow hpi, Real.log_rpow hcov_det, Real.log_rpow hU_det, Real.log_exp]
  ring

/-- For positive-definite `U` and `2 ≤ T`, `seqLogLik barS U` equals the logarithm of
`matrixNormalPDFReal (seqMeanMatrix barS) U (bridgeCovMatrix T) (seqInteriorMatrix barS)`. -/
theorem seqLogLik_eq_log_matrixNormalPDFReal {T d : ℕ} (barS : Fin (T + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : 2 ≤ T) :
    seqLogLik barS U =
      Real.log (matrixNormalPDFReal (seqMeanMatrix barS) U (bridgeCovMatrix T)
        (seqInteriorMatrix barS)) := by
  rw [← log_seqLikelihood barS hU hT, seqLikelihood_eq_matrixNormalPDFReal barS hU hT]

end SingleSequence

/-! ### 2. Multi-Sequence Likelihood and Log-Likelihood -/

section MultiSequence

/-- Multi-sequence likelihood `L(Σ | {\bar{s}_i}_{i ∈ I}) = ∏ i, L(Σ | \bar{s}_i)` for
independent discrete Brownian bridge trajectories. -/
def multiSeqLikelihood {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∏ i : I, seqLikelihood (barS i) U

/-- Unfolding lemma for `multiSeqLikelihood`. -/
theorem multiSeqLikelihood_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqLikelihood barS U = ∏ i : I, seqLikelihood (barS i) U := by rfl

/-- For positive-definite `U` and `∀ i, 2 ≤ T i`, `multiSeqLikelihood barS U` is strictly
positive. -/
theorem multiSeqLikelihood_pos {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : ∀ i, 2 ≤ T i) :
    0 < multiSeqLikelihood barS U := by
  rw [multiSeqLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ seqLikelihood_pos (barS i) hU (hT i)

/-- Multi-sequence log-likelihood `ℓ(Σ | {\bar{s}_i}_{i ∈ I})`:
`-(d ∑ (T_i - 1))/2 log(2π) - d/2 ∑ log|Σ_{T_i}| - (∑ (T_i - 1))/2 log|U| - 1/2 ∑ tr(...)`. -/
def multiSeqLogLik {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -((d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ))) / 2 * Real.log (2 * Real.pi) -
    (d : ℝ) / 2 * (∑ i : I, Real.log (bridgeCovMatrix (T i)).det) -
    (∑ i : I, ((T i - 1 : ℕ) : ℝ)) / 2 * Real.log U.det -
    (1 / 2 : ℝ) * ∑ i : I,
      (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `multiSeqLogLik`. -/
theorem multiSeqLogLik_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqLogLik barS U =
      -((d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ))) / 2 * Real.log (2 * Real.pi) -
        (d : ℝ) / 2 * (∑ i : I, Real.log (bridgeCovMatrix (T i)).det) -
        (∑ i : I, ((T i - 1 : ℕ) : ℝ)) / 2 * Real.log U.det -
        (1 / 2 : ℝ) * ∑ i : I,
          (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
            (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- For `∀ i, 1 ≤ T i`, `multiSeqLogLik barS U` written with real subtraction `(T i : ℝ) - 1`. -/
theorem multiSeqLogLik_eq_of_one_le {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (hT : ∀ i, 1 ≤ T i) :
    multiSeqLogLik barS U =
      -((d : ℝ) * (∑ i : I, ((T i : ℝ) - 1))) / 2 * Real.log (2 * Real.pi) -
        (d : ℝ) / 2 * (∑ i : I, Real.log (bridgeCovMatrix (T i)).det) -
        (∑ i : I, ((T i : ℝ) - 1)) / 2 * Real.log U.det -
        (1 / 2 : ℝ) * ∑ i : I,
          (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
            (seqCenteredMatrix (barS i))ᵀ).trace := by
  have hcast : (∑ i : I, ((T i - 1 : ℕ) : ℝ)) = ∑ i : I, ((T i : ℝ) - 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_sub (hT i), Nat.cast_one]
  rw [multiSeqLogLik_def, hcast]

/-- Additivity of the multi-sequence log-likelihood:
`ℓ(Σ | {\bar{s}_i}) = ∑ i, ℓ(Σ | \bar{s}_i)`. -/
theorem multiSeqLogLik_eq_sum_seqLogLik {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqLogLik barS U = ∑ i : I, seqLogLik (barS i) U := by
  simp only [multiSeqLogLik_def, seqLogLik_def, sub_eq_add_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]

/-- For positive-definite `U` and `∀ i, 2 ≤ T i`, `Real.log (multiSeqLikelihood barS U)` equals
`multiSeqLogLik barS U`. -/
theorem log_multiSeqLikelihood {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : ∀ i, 2 ≤ T i) :
    Real.log (multiSeqLikelihood barS U) = multiSeqLogLik barS U := by
  rw [multiSeqLikelihood_def, Real.log_prod fun i _ ↦ (seqLikelihood_pos (barS i) hU (hT i)).ne',
    multiSeqLogLik_eq_sum_seqLogLik]
  exact Finset.sum_congr rfl fun i _ ↦ log_seqLikelihood (barS i) hU (hT i)

/-- For positive-definite `U` and `∀ i, 2 ≤ T i`, `multiSeqLogLik barS U` equals
`matrixNormalMultiLogLik` applied to the interior sequence matrices, linear mean matrices, and
bridge covariance matrices. -/
theorem multiSeqLogLik_eq_matrixNormalMultiLogLik {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : ∀ i, 2 ≤ T i) :
    multiSeqLogLik barS U =
      matrixNormalMultiLogLik (fun i ↦ seqInteriorMatrix (barS i))
        (fun i ↦ seqMeanMatrix (barS i)) (fun i ↦ bridgeCovMatrix (T i)) U := by
  rw [multiSeqLogLik_eq_sum_seqLogLik, matrixNormalMultiLogLik_def]
  exact Finset.sum_congr rfl fun i _ ↦ seqLogLik_eq_log_matrixNormalPDFReal (barS i) hU (hT i)

/-- For a single indexed sequence (`I = Fin 1`), `multiSeqLogLik` reduces to `seqLogLik`. -/
theorem multiSeqLogLik_fin_one {T : Fin 1 → ℕ} {d : ℕ}
    (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    multiSeqLogLik barS U = seqLogLik (barS 0) U := by
  rw [multiSeqLogLik_eq_sum_seqLogLik, Fin.sum_univ_one]

end MultiSequence

/-! ### 3. Stochastic Moments and Radon–Nikodym Lebesgue Densities of `bridgeSeqProcess` -/

section StochasticLikelihoodBridges

private lemma integrable_and_integral_sum_brownianBridge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (Wmat : Matrix (Fin d) (Fin d) ℝ)
    (t : Fin (T + 1)) (r : Fin d) (s : Finset (Fin d)) :
    Integrable (fun ω ↦ ∑ q ∈ s, Wmat r q * brownianBridge T (W q) t.1 ω) P ∧
      ∫ ω, (∑ q ∈ s, Wmat r q * brownianBridge T (W q) t.1 ω) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q s hq ih =>
    have hq_int : Integrable (fun ω ↦ Wmat r q * brownianBridge T (W q) t.1 ω) P :=
      ((memLp_brownianBridge (hW.coord q) (T : ℝ≥0) (t.1 : ℝ≥0)
        (p := 1) ENNReal.one_ne_top).integrable le_rfl).const_mul (Wmat r q)
    have heq : (fun ω ↦ ∑ j ∈ Finset.cons q s hq, Wmat r j * brownianBridge T (W j) t.1 ω) =
        fun ω ↦ Wmat r q * brownianBridge T (W q) t.1 ω +
          ∑ j ∈ s, Wmat r j * brownianBridge T (W j) t.1 ω :=
      funext fun ω ↦ Finset.sum_cons hq
    rw [heq]
    refine ⟨hq_int.add ih.1, ?_⟩
    rw [integral_add hq_int ih.1, integral_const_mul, integral_brownianBridge (hW.coord q),
      mul_zero, ih.2, add_zero]

/-- Centered zero-mean property `E[s_t - μ_t] = 0` of `bridgeSeqProcess` at every discrete time
`t : Fin (T + 1)` and coordinate `r : Fin d`. -/
theorem integral_bridgeSeqProcess_sub_seqMeanAt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (t : Fin (T + 1)) (r : Fin d) :
    ∫ ω, (bridgeSeqProcess T d s₀ sT Wmat W ω t r - seqMeanAt s₀ sT T (t.1 : ℝ) r) ∂P = 0 := by
  have hfun : (fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω t r - seqMeanAt s₀ sT T (t.1 : ℝ) r) =
      fun ω ↦ ∑ q : Fin d, Wmat r q * brownianBridge T (W q) t.1 ω := by
    ext ω; simp [bridgeSeqProcess_def]
  rw [hfun]
  exact (integrable_and_integral_sum_brownianBridge hW Wmat t r Finset.univ).2

/-- Mean `E[s_t] = μ_t` of `bridgeSeqProcess` at every discrete time `t : Fin (T + 1)` and
coordinate `r : Fin d`. -/
theorem integral_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (s₀ sT : Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ) (t : Fin (T + 1)) (r : Fin d) :
    ∫ ω, bridgeSeqProcess T d s₀ sT Wmat W ω t r ∂P = seqMeanAt s₀ sT T (t.1 : ℝ) r := by
  have := hW.isProbabilityMeasure
  obtain ⟨hint, hzero⟩ := integrable_and_integral_sum_brownianBridge hW Wmat t r Finset.univ
  have hfun : (fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω t r) =
      fun ω ↦ seqMeanAt s₀ sT T (t.1 : ℝ) r +
        ∑ q : Fin d, Wmat r q * brownianBridge T (W q) t.1 ω := by
    ext ω; simp [bridgeSeqProcess_def]
  rw [hfun, integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    hzero, add_zero]

/-- Interior covariance identity
`Cov[s_{j₁ + 1, r₁}, s_{j₂ + 1, r₂}] = [Σ_T]_{j₁, j₂} (W Wᵀ)_{r₁, r₂}` for `bridgeSeqProcess`
under `IsIndepPreBrownian W P` and `2 ≤ T`. -/
theorem covariance_bridgeSeqProcess_interior {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (j₁ j₂ : Fin (T - 1)) (r₁ r₂ : Fin d) :
    cov[fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j₁.1 + 1, by omega⟩ r₁,
        fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j₂.1 + 1, by omega⟩ r₂; P] =
      bridgeCovMatrix T j₁ j₂ * (Wmat * Wmatᵀ) r₁ r₂ := by
  have hLaw := hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  have hW_psd : (Wmat * Wmatᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same Wmat
  have hcov_psd : (bridgeCovMatrix T).PosSemidef := (bridgeCovMatrix_posDef hT).posSemidef
  have hm1 : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₁ j₁) := by fun_prop
  have hm2 : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₂ j₂) := by fun_prop
  calc
    cov[fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j₁.1 + 1, by omega⟩ r₁,
        fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j₂.1 + 1, by omega⟩ r₂; P]
        = cov[(fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₁ j₁) ∘
              (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)),
            (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₂ j₂) ∘
              (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)); P] := rfl
    _ = cov[fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₁ j₁,
            fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r₂ j₂;
            P.map (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω))] :=
          (covariance_map hm1.aestronglyMeasurable hm2.aestronglyMeasurable
            hLaw.aemeasurable).symm
    _ = (Wmat * Wmatᵀ) r₁ r₂ * bridgeCovMatrix T j₁ j₂ := by
          rw [hLaw.map_eq]; exact covariance_matrixNormalMeasure _ hW_psd hcov_psd r₁ r₂ j₁ j₂
    _ = bridgeCovMatrix T j₁ j₂ * (Wmat * Wmatᵀ) r₁ r₂ := mul_comm _ _

/-- Interior coordinate variance `Var[s_{j + 1, r}] = [Σ_T]_{j, j} (W Wᵀ)_{r, r}` for
`bridgeSeqProcess` under `IsIndepPreBrownian W P` and `2 ≤ T`. -/
theorem variance_bridgeSeqProcess_interior {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    (Wmat : Matrix (Fin d) (Fin d) ℝ) (j : Fin (T - 1)) (r : Fin d) :
    variance (fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j.1 + 1, by omega⟩ r) P =
      bridgeCovMatrix T j j * (Wmat * Wmatᵀ) r r := by
  have hLaw := hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat
  have hm : Measurable (fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦ X r j) := by fun_prop
  have hae : AEMeasurable
      (fun ω ↦ bridgeSeqProcess T d s₀ sT Wmat W ω ⟨j.1 + 1, by omega⟩ r) P :=
    hm.comp_aemeasurable hLaw.aemeasurable
  rw [← covariance_self hae]
  exact covariance_bridgeSeqProcess_interior hW hT s₀ sT Wmat j j r r

/-- Reconstructs a full discrete trajectory `Fin (T + 1) → Fin d → ℝ` from prescribed endpoints
`s₀, sT : Fin d → ℝ` and an interior matrix `X : Matrix (Fin d) (Fin (T - 1)) ℝ`. -/
def seqWithInterior {T d : ℕ} (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) : Fin (T + 1) → Fin d → ℝ :=
  fun t r ↦ if t.1 = 0 then s₀ r else if h : t.1 - 1 < T - 1 then X r ⟨t.1 - 1, h⟩ else sT r

/-- Unfolding lemma for `seqWithInterior`. -/
theorem seqWithInterior_def {T d : ℕ} (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    seqWithInterior s₀ sT X = fun t r ↦
      if t.1 = 0 then s₀ r else if h : t.1 - 1 < T - 1 then X r ⟨t.1 - 1, h⟩ else sT r := by rfl

/-- At `t = 0`, `seqWithInterior s₀ sT X` evaluates to `s₀`. -/
@[simp, grind =]
theorem seqWithInterior_zero {T d : ℕ} (s₀ sT : Fin d → ℝ) (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    seqWithInterior s₀ sT X 0 = s₀ := by ext r; simp [seqWithInterior_def]

/-- At `t = Fin.last T` (`1 ≤ T`), `seqWithInterior s₀ sT X` evaluates to `sT`. -/
@[simp, grind =]
theorem seqWithInterior_last {T d : ℕ} (hT : 1 ≤ T) (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    seqWithInterior s₀ sT X (Fin.last T) = sT := by
  have hT0 : T ≠ 0 := by omega
  ext r; simp [seqWithInterior_def, hT0]

/-- On interior grid indices `j : Fin (T - 1)`, `seqWithInterior` evaluates to `X r j`. -/
@[simp, grind =]
theorem seqWithInterior_interior {T d : ℕ} (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) (j : Fin (T - 1)) (r : Fin d) :
    seqWithInterior s₀ sT X ⟨j.1 + 1, by omega⟩ r = X r j := by
  have hlt : j.1 < T - 1 := j.2
  simp [seqWithInterior_def, hlt]

/-- Extracting the interior matrix of `seqWithInterior s₀ sT X` recovers `X`. -/
@[simp, grind =]
theorem seqInteriorMatrix_seqWithInterior {T d : ℕ} (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    seqInteriorMatrix (seqWithInterior s₀ sT X) = X := by ext r j; simp [seqInteriorMatrix_apply]

/-- The interior mean matrix of `seqWithInterior s₀ sT X` equals `seqMeanMatrixOf s₀ sT T`. -/
@[simp, grind =]
theorem seqMeanMatrix_seqWithInterior {T d : ℕ} (s₀ sT : Fin d → ℝ)
    (X : Matrix (Fin d) (Fin (T - 1)) ℝ) :
    seqMeanMatrix (seqWithInterior s₀ sT X) = seqMeanMatrixOf s₀ sT T := by
  ext r j
  have hj := j.isLt
  have hT : 1 ≤ T := by omega
  simp [seqMeanMatrix_apply, seqMeanMatrixOf_apply, seqWithInterior_last hT]

/-- For positive-definite `U` and `2 ≤ T`, the matrix-normal density at interior matrix `X`
equals `seqLikelihood (seqWithInterior s₀ sT X) U`. -/
theorem matrixNormalPDFReal_eq_seqLikelihood_seqWithInterior {T d : ℕ}
    (s₀ sT : Fin d → ℝ) (X : Matrix (Fin d) (Fin (T - 1)) ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) (hT : 2 ≤ T) :
    matrixNormalPDFReal (seqMeanMatrixOf s₀ sT T) U (bridgeCovMatrix T) X =
      seqLikelihood (seqWithInterior s₀ sT X) U := by
  rw [seqLikelihood_eq_matrixNormalPDFReal (seqWithInterior s₀ sT X) hU hT,
    seqMeanMatrix_seqWithInterior, seqInteriorMatrix_seqWithInterior]

/-- **Single-sequence Lebesgue `HasPDF` of `bridgeSeqProcess`**: under `IsIndepPreBrownian W P`,
`2 ≤ T`, and `(Wmat * Wmatᵀ).PosDef`, the interior matrix of `bridgeSeqProcess` has a Lebesgue
probability density function on `Matrix (Fin d) (Fin (T - 1)) ℝ`. -/
theorem hasPDF_seqInteriorMatrix_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ) {Wmat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : (Wmat * Wmatᵀ).PosDef) :
    HasPDF (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)) P :=
  hasPDF_of_hasLaw_matrixNormalMeasure hSigma (bridgeCovMatrix_posDef hT)
    (hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat)

/-- **Single-sequence Radon–Nikodym matrix-normal density of `bridgeSeqProcess`**: under
`IsIndepPreBrownian W P`, `2 ≤ T`, and `(Wmat * Wmatᵀ).PosDef`, the Lebesgue `pdf` of the
interior matrix of `bridgeSeqProcess` agrees `volume`-a.e. with `matrixNormalPDF`. -/
theorem pdf_seqInteriorMatrix_bridgeSeqProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ) {Wmat : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : (Wmat * Wmatᵀ).PosDef) :
    pdf (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)) P =ᵐ[volume]
      matrixNormalPDF (seqMeanMatrixOf s₀ sT T) (Wmat * Wmatᵀ) (bridgeCovMatrix T) :=
  pdf_eq_matrixNormalPDF_of_hasLaw_matrixNormalMeasure hSigma (bridgeCovMatrix_posDef hT)
    (hasLaw_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat)

/-- **Single-sequence Radon–Nikodym `seqLikelihood` bridge**: the Lebesgue `pdf` of the interior
matrix of `bridgeSeqProcess` agrees `volume`-a.e. with
`fun X ↦ ENNReal.ofReal (seqLikelihood (seqWithInterior s₀ sT X) (Wmat * Wmatᵀ))`. -/
theorem pdf_seqInteriorMatrix_bridgeSeqProcess_eq_seqLikelihood {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) (s₀ sT : Fin d → ℝ)
    {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef) :
    pdf (fun ω ↦ seqInteriorMatrix (bridgeSeqProcess T d s₀ sT Wmat W ω)) P =ᵐ[volume]
      fun X ↦ ENNReal.ofReal (seqLikelihood (seqWithInterior s₀ sT X) (Wmat * Wmatᵀ)) := by
  filter_upwards [pdf_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT hSigma] with X hX
  rw [hX, congrFun (matrixNormalPDF_eq_ofReal _ _ _) X,
    matrixNormalPDFReal_eq_seqLikelihood_seqWithInterior s₀ sT X hSigma hT]

/-- **Multi-sequence independent joint law**: for independent trajectories `W i` (`i : I`) with
`2 ≤ T i` and mutually independent interior matrices, the joint interior tuple has product
matrix-normal law `Measure.pi (fun i ↦ matrixNormalMeasure ...)`. -/
theorem hasLaw_pi_seqInteriorMatrix_bridgeSeqProcess {I : Type*} [Fintype I]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : I → ℕ} {d : ℕ} {W : I → Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsIndepPreBrownian (W i) P) (hT : ∀ i, 2 ≤ T i)
    (s₀ sT : I → Fin d → ℝ) (Wmat : Matrix (Fin d) (Fin d) ℝ)
    (hindep : iIndepFun
      (fun i ω ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω)) P) :
    HasLaw
      (fun ω i ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω))
      (Measure.pi fun i ↦ matrixNormalMeasure (seqMeanMatrixOf (s₀ i) (sT i) (T i))
        (Wmat * Wmatᵀ) (bridgeCovMatrix (T i))) P := by
  have hLaw (i : I) := hasLaw_seqInteriorMatrix_bridgeSeqProcess (hW i) (hT i) (s₀ i) (sT i) Wmat
  refine ⟨AEMeasurable.of_eval fun i ↦ (hLaw i).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hLaw i).aemeasurable).mp hindep]
  congr 1; ext i : 1; exact (hLaw i).map_eq

/-- Product of `matrixNormalMeasure` factors equals `volume.withDensity` weighted by
`multiSeqLikelihood` via `seqWithInterior`. -/
theorem pi_matrixNormalMeasure_eq_withDensity_multiSeqLikelihood {I : Type*} [Fintype I]
    {T : I → ℕ} {d : ℕ} (hT : ∀ i, 2 ≤ T i) (s₀ sT : I → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) :
    (Measure.pi fun i ↦ matrixNormalMeasure (seqMeanMatrixOf (s₀ i) (sT i) (T i))
        U (bridgeCovMatrix (T i))) =
      volume.withDensity (fun X : ∀ i : I, Matrix (Fin d) (Fin (T i - 1)) ℝ ↦
        ENNReal.ofReal
          (multiSeqLikelihood (fun i ↦ seqWithInterior (s₀ i) (sT i) (X i)) U)) := by
  have hfactor (i : I) :
      matrixNormalMeasure (seqMeanMatrixOf (s₀ i) (sT i) (T i)) U (bridgeCovMatrix (T i)) =
        volume.withDensity
          (matrixNormalPDF (seqMeanMatrixOf (s₀ i) (sT i) (T i)) U (bridgeCovMatrix (T i))) :=
    matrixNormalMeasure_eq_withDensity _ hU (bridgeCovMatrix_posDef (hT i))
  let (i : I) : SigmaFinite
      ((volume : Measure (Matrix (Fin d) (Fin (T i - 1)) ℝ)).withDensity
        (matrixNormalPDF (seqMeanMatrixOf (s₀ i) (sT i) (T i)) U (bridgeCovMatrix (T i)))) := by
    rw [← hfactor i]; infer_instance
  have hpi : (Measure.pi fun i ↦ matrixNormalMeasure (seqMeanMatrixOf (s₀ i) (sT i) (T i))
        U (bridgeCovMatrix (T i))) =
      (Measure.pi fun i : I ↦ (volume : Measure (Matrix (Fin d) (Fin (T i - 1)) ℝ))).withDensity
        (fun X ↦ ∏ i : I, matrixNormalPDF (seqMeanMatrixOf (s₀ i) (sT i) (T i))
          U (bridgeCovMatrix (T i)) (X i)) := by
    rw [funext hfactor]; exact TauCeti.pi_withDensity _ fun i ↦ measurable_matrixNormalPDF _ _ _
  rw [hpi, ← volume_pi]; congr 1; ext X
  have hprod : (∏ i : I, matrixNormalPDF (seqMeanMatrixOf (s₀ i) (sT i) (T i))
        U (bridgeCovMatrix (T i)) (X i)) =
      ∏ i : I, ENNReal.ofReal (seqLikelihood (seqWithInterior (s₀ i) (sT i) (X i)) U) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [congrFun (matrixNormalPDF_eq_ofReal _ _ _) (X i),
      matrixNormalPDFReal_eq_seqLikelihood_seqWithInterior (s₀ i) (sT i) (X i) hU (hT i)]
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    (seqLikelihood_pos _ hU (hT i)).le, multiSeqLikelihood_def]

private lemma measurable_ofReal_multiSeqLikelihood_seqWithInterior {I : Type*} [Fintype I]
    {T : I → ℕ} {d : ℕ} (hT : ∀ i, 2 ≤ T i) (s₀ sT : I → Fin d → ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.PosDef) :
    Measurable (fun X : ∀ i : I, Matrix (Fin d) (Fin (T i - 1)) ℝ ↦
      ENNReal.ofReal (multiSeqLikelihood (fun i ↦ seqWithInterior (s₀ i) (sT i) (X i)) U)) := by
  have heq : (fun X : ∀ i : I, Matrix (Fin d) (Fin (T i - 1)) ℝ ↦
        ENNReal.ofReal (multiSeqLikelihood (fun i ↦ seqWithInterior (s₀ i) (sT i) (X i)) U)) =
      fun X ↦ ∏ i : I, matrixNormalPDF (seqMeanMatrixOf (s₀ i) (sT i) (T i))
        U (bridgeCovMatrix (T i)) (X i) := by
    ext X
    rw [multiSeqLikelihood_def, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      (seqLikelihood_pos _ hU (hT i)).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [congrFun (matrixNormalPDF_eq_ofReal _ _ _) (X i),
      matrixNormalPDFReal_eq_seqLikelihood_seqWithInterior (s₀ i) (sT i) (X i) hU (hT i)]
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_matrixNormalPDF _ _ _).comp (measurable_pi_apply i)

/-- **Multi-sequence Lebesgue `HasPDF` of independent `bridgeSeqProcess` trajectories**: under
`∀ i, 2 ≤ T i`, `(Wmat * Wmatᵀ).PosDef`, and mutual independence of the interior matrices, the
joint interior tuple has a Lebesgue probability density on
`∀ i : I, Matrix (Fin d) (Fin (T i - 1)) ℝ`. -/
theorem hasPDF_pi_seqInteriorMatrix_bridgeSeqProcess {I : Type*} [Fintype I]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : I → ℕ} {d : ℕ} {W : I → Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsIndepPreBrownian (W i) P) (hT : ∀ i, 2 ≤ T i)
    (s₀ sT : I → Fin d → ℝ) {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef)
    (hindep : iIndepFun
      (fun i ω ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω)) P) :
    HasPDF
      (fun ω i ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω)) P := by
  have hLaw := hasLaw_pi_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat hindep
  rw [pi_matrixNormalMeasure_eq_withDensity_multiSeqLikelihood hT s₀ sT hSigma] at hLaw
  exact hasPDF_of_hasLaw_withDensity
    (measurable_ofReal_multiSeqLikelihood_seqWithInterior hT s₀ sT hSigma).aemeasurable hLaw

/-- **Multi-sequence Radon–Nikodym `multiSeqLikelihood` bridge**: the joint Lebesgue `pdf` of
independent `bridgeSeqProcess` interior matrices agrees `volume`-a.e. with
`fun X ↦ ENNReal.ofReal (multiSeqLikelihood (fun i ↦ seqWithInterior (s₀ i) (sT i) (X i))
(Wmat * Wmatᵀ))`. -/
theorem pdf_pi_seqInteriorMatrix_bridgeSeqProcess {I : Type*} [Fintype I]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : I → ℕ} {d : ℕ} {W : I → Fin d → ℝ≥0 → Ω → ℝ}
    (hW : ∀ i, IsIndepPreBrownian (W i) P) (hT : ∀ i, 2 ≤ T i)
    (s₀ sT : I → Fin d → ℝ) {Wmat : Matrix (Fin d) (Fin d) ℝ} (hSigma : (Wmat * Wmatᵀ).PosDef)
    (hindep : iIndepFun
      (fun i ω ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω)) P) :
    pdf (fun ω i ↦ seqInteriorMatrix (bridgeSeqProcess (T i) d (s₀ i) (sT i) Wmat (W i) ω)) P
      =ᵐ[volume] fun X ↦ ENNReal.ofReal
        (multiSeqLikelihood (fun i ↦ seqWithInterior (s₀ i) (sT i) (X i)) (Wmat * Wmatᵀ)) := by
  have hLaw := hasLaw_pi_seqInteriorMatrix_bridgeSeqProcess hW hT s₀ sT Wmat hindep
  rw [pi_matrixNormalMeasure_eq_withDensity_multiSeqLikelihood hT s₀ sT hSigma] at hLaw
  exact pdf_eq_of_hasLaw_withDensity
    (measurable_ofReal_multiSeqLikelihood_seqWithInterior hT s₀ sT hSigma).aemeasurable hLaw

end StochasticLikelihoodBridges

/-! ### 4. Multi-Sequence Log-Likelihood Leading-Sign Discrepancy -/

section SignDiscrepancy

/-- Multi-sequence log-likelihood expression printed with a leading plus sign on the
`(d ∑ (T_i - 1) / 2) log(2π)` term. -/
def paperPrintedMultiSeqLogLik {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ))) / 2 * Real.log (2 * Real.pi) -
    (d : ℝ) / 2 * (∑ i : I, Real.log (bridgeCovMatrix (T i)).det) -
    (∑ i : I, ((T i - 1 : ℕ) : ℝ)) / 2 * Real.log U.det -
    (1 / 2 : ℝ) * ∑ i : I,
      (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
        (seqCenteredMatrix (barS i))ᵀ).trace

/-- Unfolding lemma for `paperPrintedMultiSeqLogLik`. -/
theorem paperPrintedMultiSeqLogLik_def {I : Type*} [Fintype I] {T : I → ℕ} {d : ℕ}
    (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    paperPrintedMultiSeqLogLik barS U =
      ((d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ))) / 2 * Real.log (2 * Real.pi) -
        (d : ℝ) / 2 * (∑ i : I, Real.log (bridgeCovMatrix (T i)).det) -
        (∑ i : I, ((T i - 1 : ℕ) : ℝ)) / 2 * Real.log U.det -
        (1 / 2 : ℝ) * ∑ i : I,
          (U⁻¹ * seqCenteredMatrix (barS i) * (bridgeCovMatrix (T i))⁻¹ *
            (seqCenteredMatrix (barS i))ᵀ).trace := by rfl

/-- Exact discrepancy between `paperPrintedMultiSeqLogLik` and `multiSeqLogLik`: they differ
by `d * (∑ i, (T i - 1)) * Real.log (2 * Real.pi)`. -/
theorem paperPrintedMultiSeqLogLik_sub_multiSeqLogLik {I : Type*} [Fintype I]
    {T : I → ℕ} {d : ℕ} (barS : ∀ i : I, Fin (T i + 1) → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) :
    paperPrintedMultiSeqLogLik barS U - multiSeqLogLik barS U =
      (d : ℝ) * (∑ i : I, ((T i - 1 : ℕ) : ℝ)) * Real.log (2 * Real.pi) := by
  rw [paperPrintedMultiSeqLogLik_def, multiSeqLogLik_def]; ring

private lemma seqCenteredMatrix_two {d : ℕ} (barS : Fin (2 + 1) → Fin d → ℝ) (r : Fin d) :
    seqCenteredMatrix barS r ⟨0, by decide⟩ =
      barS 1 r - (barS 0 r + (1 / 2 : ℝ) * (barS 2 r - barS 0 r)) := by
  simp [seqCenteredMatrix_apply, seqInteriorMatrix_apply, seqMeanMatrix_apply, seqMeanAt_apply]

/-- Counterexample showing that `paperPrintedMultiSeqLogLik` disagrees with both the sum of
single-sequence log-likelihoods `∑ i, seqLogLik (barS i) U` and the logarithm of the
multi-sequence likelihood `Real.log (multiSeqLikelihood barS U)` by `Real.log (2 * Real.pi) > 0`
on a non-degenerate `Fin 1` trajectory of length `3` (`T_0 = 2`, `d = 1`). -/
theorem erratum_thm1_sign_counterexample :
    ∃ (T : Fin 1 → ℕ) (barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 1 → ℝ)
      (U : Matrix (Fin 1) (Fin 1) ℝ),
      T 0 = 2 ∧ barS 0 0 = 0 ∧ barS 0 1 = 1 ∧ barS 0 2 = 0 ∧
      U = 1 ∧ U.PosDef ∧ seqCenteredMatrix (barS 0) ≠ 0 ∧ 0 < Real.log (2 * Real.pi) ∧
      paperPrintedMultiSeqLogLik barS U - ∑ i : Fin 1, seqLogLik (barS i) U =
        Real.log (2 * Real.pi) ∧
      paperPrintedMultiSeqLogLik barS U - Real.log (multiSeqLikelihood barS U) =
        Real.log (2 * Real.pi) ∧
      paperPrintedMultiSeqLogLik barS U ≠ ∑ i : Fin 1, seqLogLik (barS i) U ∧
      paperPrintedMultiSeqLogLik barS U ≠ Real.log (multiSeqLikelihood barS U) := by
  let barS₀ : Fin (2 + 1) → Fin 1 → ℝ := fun t ↦ if t.1 = 1 then 1 else 0
  let T : Fin 1 → ℕ := fun _ ↦ 2
  let barS : ∀ i : Fin 1, Fin (T i + 1) → Fin 1 → ℝ := fun _ ↦ barS₀
  let U : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hb0 : barS₀ 0 = 0 := by ext r; simp [barS₀]
  have hb1 : barS₀ 1 = 1 := by ext r; simp [barS₀]
  have hb2 : barS₀ 2 = 0 := by ext r; simp [barS₀]
  have hU : U.PosDef := Matrix.PosDef.one
  have hT : ∀ i : Fin 1, 2 ≤ T i := fun _ ↦ le_refl 2
  have hcent_ne : seqCenteredMatrix barS₀ ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 0) ⟨0, by decide⟩
    rw [seqCenteredMatrix_two] at hval; simp [hb0, hb1, hb2] at hval
  have hlog_pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  have hdiff_sum : paperPrintedMultiSeqLogLik barS U - ∑ i : Fin 1, seqLogLik (barS i) U =
      Real.log (2 * Real.pi) := by
    rw [← multiSeqLogLik_eq_sum_seqLogLik, paperPrintedMultiSeqLogLik_sub_multiSeqLogLik]
    simp [T]
  have hdiff_log : paperPrintedMultiSeqLogLik barS U - Real.log (multiSeqLikelihood barS U) =
      Real.log (2 * Real.pi) := by
    rw [log_multiSeqLikelihood barS hU hT, multiSeqLogLik_eq_sum_seqLogLik, hdiff_sum]
  refine ⟨T, barS, U, rfl, hb0, hb1, hb2, rfl, hU, hcent_ne, hlog_pi, hdiff_sum, hdiff_log,
    ?_, ?_⟩
  · intro heq; rw [heq, sub_self] at hdiff_sum; linarith
  · intro heq; rw [heq, sub_self] at hdiff_log; linarith

end SignDiscrepancy

end Papers.arxiv_2405_17764

end
