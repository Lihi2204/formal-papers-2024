module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Vaziri and Huazhen Fang,
"Optimal Inferential Control of Convolutional Neural Networks", arXiv:2410.09663 (v1),
https://arxiv.org/abs/2410.09663. Original paper copyright (c) 2024 Ali Vaziri and Huazhen Fang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_09663.ProblemTransformation

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Topology.Instances.Matrix

/-!
# GPU-Compatible Matrix-Variate Ensemble Kalman Smoothing MPC (`Kalman-MPC`)

This module formalizes Section IV-B (`MPC via GPU-Compatible EnKS`) and Algorithm 1 (`\KalmanMPC`)
of Ali Vaziri and Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*
(`arXiv:2410.09663v1`):

1. **Single-pass Bayes recursion and matrix-normal Bayesian conditioning (`singlePassBayesUnnorm`,
   `singlePassBayesNormalized`, `enksCondMean`, `enksCondCov`, `enksJoint_condDistrib_eq`,
   `enksJoint_pdf_ratio_eq`)**: derives the normalized Bayes single-pass density recursion
   (Eq. (7)),
   the closed-form matrix-normal conditional mean (Eq. (10a)) and Schur-complement covariance update
   via matrix-normal block conditioning, proving a.e. equality of `ProbabilityTheory.condDistrib`,
   everywhere pointwise conditional density ratio factorization, and sign sharpness with a concrete
   jointly positive-definite witness distinguishing `Σ_X - Σ_{XY} Σ_Y⁻¹ Σ_{XY}ᵀ` from the `+` sign
   printed in Eq. (10b).
2. **Ensemble sample moments, `λ`-cancellation, and empirical-mean consistency (`ensembleMean`,
   `ensembleLiteralSum_const_ne`, `ensembleRowCov`, `ensembleRowCrossCov`,
   `enksKalmanGain_smul_invariant`, `enksUpdateSample_mean_eq_enksCondMean`)**: proves symmetry and
   positive semidefiniteness of the empirical row covariance, exact cancellation of `λ = 1 / tr(Ψ)`
   in the Kalman gain `Σ^{XY} (Σ^Y)⁻¹`, exact agreement between the sample mean of the
   perturbed-observation ensemble update and the closed-form Kalman mean update, and a
   counterexample showing the unnormalized sums printed in Eqs. (13a) and (15a) fail
   constant-ensemble unbiasedness for `N ≥ 2`.
3. **Single-pass EnKS horizon smoother and receding-horizon `Kalman-MPC` (`enksStepFast`,
   `enksStepFull`, `kalmanMPCHorizonFast`, `kalmanMPCHorizonFull`, `kalmanMPCReceding`,
   `kalmanMPCHorizon_full_fst_eq_fast`, `kalmanMPCHorizon_steadyState_fixedPoint`,
   `kalmanMPCReceding_steadyState_fixedPoint`)**: formalizes Algorithm 1
   including full joint trajectory prediction/update block covariances (Lines 8 and 11, Eqs. (14c),
   (15d)–(15f)), proves that skipping the covariance updates leaves all sample trajectories,
   ensemble means, and extracted control actions unchanged, and proves noiseless steady-state
   fixed-point preservation across both the `H`-step horizon smoother and the receding-horizon outer
   loop.

## Main declarations

- Single-pass Bayes smoothing and matrix-normal conditioning:
  `Papers.arxiv_2410_09663.singlePassBayesUnnorm`,
  `Papers.arxiv_2410_09663.singlePassBayesNormalized`,
  `Papers.arxiv_2410_09663.singlePassBayesNormalized_integral_eq_one`,
  `Papers.arxiv_2410_09663.singlePassSmoothing_literal_eq_counterexample`,
  `Papers.arxiv_2410_09663.enksCondMean`, `Papers.arxiv_2410_09663.enksCondCov`,
  `Papers.arxiv_2410_09663.enksLiteralPlusCov`,
  `Papers.arxiv_2410_09663.enksCondMean_eq_matrixNormalCondMean`,
  `Papers.arxiv_2410_09663.enksCondCov_eq_gaussianCondCov`,
  `Papers.arxiv_2410_09663.enksCondCov_ne_enksLiteralPlusCov`,
  `Papers.arxiv_2410_09663.enksCondCov_ne_enksLiteralPlusCov_witness`,
  `Papers.arxiv_2410_09663.enksJoint_condDistrib_eq`,
  `Papers.arxiv_2410_09663.enksJoint_pdf_ratio_eq`.
- Ensemble moments, `λ`-cancellation, and empirical-mean consistency:
  `Papers.arxiv_2410_09663.ensembleMean`,
  `Papers.arxiv_2410_09663.ensembleLiteralSum`,
  `Papers.arxiv_2410_09663.ensembleLiteralSum_const_ne`,
  `Papers.arxiv_2410_09663.ensembleRowCov`,
  `Papers.arxiv_2410_09663.ensembleRowCrossCov`, `Papers.arxiv_2410_09663.enksTraceNorm`,
  `Papers.arxiv_2410_09663.ensembleRowCov_isSymm`,
  `Papers.arxiv_2410_09663.ensembleRowCov_posSemidef`,
  `Papers.arxiv_2410_09663.enksKalmanGain_smul_invariant`,
  `Papers.arxiv_2410_09663.enksUpdateSample`,
  `Papers.arxiv_2410_09663.enksUpdateSample_mean_eq_enksCondMean`.
- Single-pass EnKS smoother and Algorithm 1 (`\KalmanMPC`):
  `Papers.arxiv_2410_09663.enksPerturbedObsEnsemble`,
  `Papers.arxiv_2410_09663.enksPredictMember`,
  `Papers.arxiv_2410_09663.EnKSHorizonState`,
  `Papers.arxiv_2410_09663.trajectoryBlockMatrix`,
  `Papers.arxiv_2410_09663.blockConcatCov`,
  `Papers.arxiv_2410_09663.blockConcatCov_ensembleRowCov`,
  `Papers.arxiv_2410_09663.enksStepFast`, `Papers.arxiv_2410_09663.enksStepFull`,
  `Papers.arxiv_2410_09663.kalmanMPCHorizonFast`,
  `Papers.arxiv_2410_09663.kalmanMPCHorizonFull`,
  `Papers.arxiv_2410_09663.kalmanMPCHorizon_full_fst_eq_fast`,
  `Papers.arxiv_2410_09663.kalmanMPCHorizonFull_cov_eq_empirical`,
  `Papers.arxiv_2410_09663.kalmanMPCReceding`,
  `Papers.arxiv_2410_09663.kalmanMPCReceding_zero`,
  `Papers.arxiv_2410_09663.kalmanMPCReceding_succ`,
  `Papers.arxiv_2410_09663.kalmanMPCHorizon_steadyState_fixedPoint`,
  `Papers.arxiv_2410_09663.kalmanMPCReceding_steadyState_fixedPoint`.

## Source correspondence

From `ArXiv_OIC_CNN.tex` (`arXiv:2410.09663v1`):

- `\label{single-pass-smoothing}` (Section IV-B, Eq. (7)):
  `singlePassBayesUnnorm`, `singlePassBayesNormalized`,
  `singlePassBayesNormalized_integral_eq_one`, `singlePassSmoothing_literal_eq_counterexample`.
- `\label{matrix-normal-distribution-assumption}`, and
  `\label{Kalman-update}` (Section IV-B, Eqs. (8)–(10b)):
  `enksCondMean`, `enksCondCov`, `enksLiteralPlusCov`,
  `enksCondMean_eq_matrixNormalCondMean`, `enksCondCov_eq_gaussianCondCov`,
  `enksCondCov_ne_enksLiteralPlusCov`, `enksCondCov_ne_enksLiteralPlusCov_witness`,
  `enksJoint_condDistrib_eq`, `enksJoint_pdf_ratio_eq`.
- `\label{mathcalX-prediction-sample-mean}` through `\label{prediction-mean-cov}` (Section IV-B,
  Eqs. (11)–(15f)):
  `ensembleMean`, `ensembleLiteralSum`, `ensembleLiteralSum_const_ne`, `ensembleRowCov`,
  `ensembleRowCrossCov`, `enksTraceNorm`, `ensembleRowCov_isSymm`, `ensembleRowCov_posSemidef`,
  `enksKalmanGain_smul_invariant`, `enksUpdateSample`, `enksUpdateSample_mean_eq_enksCondMean`,
  `enksPerturbedObsEnsemble`, `enksPredictMember`, `trajectoryBlockMatrix`, `blockConcatCov`,
  `blockConcatCov_ensembleRowCov`.
- `\label{alg:EnKS-MPC}` (Section IV-B, Algorithm 1 and skippable covariance-step remark):
  `EnKSHorizonState`, `enksStepFast`, `enksStepFull`, `kalmanMPCHorizonFast`,
  `kalmanMPCHorizonFull`, `kalmanMPCHorizon_full_fst_eq_fast`,
  `kalmanMPCHorizonFull_cov_eq_empirical`, `kalmanMPCReceding`,
  `kalmanMPCHorizon_steadyState_fixedPoint`, `kalmanMPCReceding_steadyState_fixedPoint`.

## Formalization Notes

1. **Missing normalizing evidence denominator in Eq. (7)**:
   Eq. (7) writes `p(X̄_{k:t} | Ȳ_{k:t}) = p(Ȳ_t | X̄_t) p(X̄_t | X̄_{t-1}) p(X̄_{k:t-1} |`
   `Ȳ_{k:t-1})`
   with `=` rather than `\propto`, omitting the marginal observation density `p(Ȳ_t | Ȳ_{k:t-1})`.
   `singlePassBayesNormalized_integral_eq_one` proves normalization by `evidence`, and
   `singlePassSmoothing_literal_eq_counterexample` proves that on standard `1 × 1` matrix-normal
   densities the unnormalized product fails total integral `= 1`.
2. **Sign of the Schur-complement covariance update in Eq. (10b)**:
   Eq. (10b) prints
   `Σ_{t|t}^X = Σ_{t|t-1}^X + Σ_{t|t-1}^{X Ȳ} (Σ_{t|t-1}^{Ȳ})⁻¹ (Σ_{t|t-1}^{X Ȳ})^ᵀ`
   with a `+` sign, whereas the Appendix matrix-normal conditioning formula and standard Gaussian
   conditioning (`Matrix.gaussianCondCov_eq_sub_transpose_of_isSymm`) have a `-` sign.
   `enksCondCov_eq_gaussianCondCov`, `enksCondCov_ne_enksLiteralPlusCov`, and
   `enksCondCov_ne_enksLiteralPlusCov_witness` verify that the true conditional row covariance is
   `Σ_X - Σ_{XY} Σ_Y⁻¹ Σ_{XY}ᵀ` and differs strictly from the `+` formula on a jointly
   positive-definite covariance matrix.
3. **Sample-mean `1 / N` prefactor in Eqs. (13a) and (15a)**:
   Eqs. (11) and (14a) include the `1 / N` averaging factor in the ensemble sample mean, whereas
   Eqs. (13a) and (15a) omit `1 / N` in print. `ensembleMean` includes `1 / N` uniformly across
   all ensemble averages (`enksUpdateSample_mean_eq_enksCondMean`), while `ensembleLiteralSum`
   and `ensembleLiteralSum_const_ne` verify that the unnormalized sum fails constant-ensemble
   unbiasedness for `N ≥ 2`.
4. **Block index in Eq. (15e)**:
   Eq. (15f) blocks `Σ_{t+1|t}^{\mathcal{X}}` from
   `Σ_{t|t}^{\mathcal{X}}` (`(s + 1)` blocks) and `Σ_{t+1|t}^{\bar{X}}` (`1` block), so the
   off-diagonal cross-covariance block `Σ_{t+1|t}^{\mathcal{X}\bar{X}}` requires the prior
   trajectory `{\mathcal X}_{t|t}^i` (`(s + 1)` blocks, `blockConcatCov_ensembleRowCov`) rather
   than the concatenated `{\mathcal X}_{t+1|t}^i` printed in Eq. (15e) (`(s + 2)` blocks,
   `literalPredictionCrossCov_dim_mismatch`).
-/

public section

namespace Papers.arxiv_2410_09663

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork ProbabilityTheory Real TauCeti.Probability
open scoped Kronecker Matrix

/-! ### Matrix-Normal Single-Pass Conditioning -/

section MatrixNormalConditioning

/-- Unnormalized single-pass Bayes smoothing density product on the RHS of Eq. (7):
`p(Ȳ_t | X̄_t) * p(X̄_t | X̄_{t-1}) * p(X̄_{k:t-1} | Ȳ_{k:t-1})`. -/
def singlePassBayesUnnorm {α β : Type*} (lik : α → ℝ) (trans : α → β → ℝ)
    (prior : β → ℝ) (x : α) (xPrev : β) : ℝ :=
  lik x * trans x xPrev * prior xPrev

lemma singlePassBayesUnnorm_def {α β : Type*} (lik : α → ℝ) (trans : α → β → ℝ)
    (prior : β → ℝ) (x : α) (xPrev : β) :
    singlePassBayesUnnorm lik trans prior x xPrev = lik x * trans x xPrev * prior xPrev := by rfl

/-- Normalized Bayes single-pass posterior density dividing `singlePassBayesUnnorm` by the
marginal evidence `evidence = p(Ȳ_t | Ȳ_{k:t-1})`. -/
noncomputable def singlePassBayesNormalized {α β : Type*} (lik : α → ℝ) (trans : α → β → ℝ)
    (prior : β → ℝ) (evidence : ℝ) (x : α) (xPrev : β) : ℝ :=
  singlePassBayesUnnorm lik trans prior x xPrev / evidence

lemma singlePassBayesNormalized_def {α β : Type*} (lik : α → ℝ) (trans : α → β → ℝ)
    (prior : β → ℝ) (evidence : ℝ) (x : α) (xPrev : β) :
    singlePassBayesNormalized lik trans prior evidence x xPrev =
      singlePassBayesUnnorm lik trans prior x xPrev / evidence := by rfl

/-- **Normalized Bayes single-pass recursion (repaired Eq. (7))**:
for any nonvanishing marginal observation evidence `evidence = ∬ lik * trans * prior ≠ 0`,
`singlePassBayesNormalized` integrates to `1` over `(x, xPrev)`. -/
theorem singlePassBayesNormalized_integral_eq_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    (lik : α → ℝ) (trans : α → β → ℝ) (prior : β → ℝ)
    (hsupp : ∫ p : α × β, singlePassBayesUnnorm lik trans prior p.1 p.2 ∂(μ.prod ν) ≠ 0) :
    ∫ p : α × β,
      singlePassBayesNormalized lik trans prior
        (∫ q : α × β, singlePassBayesUnnorm lik trans prior q.1 q.2 ∂(μ.prod ν))
        p.1 p.2 ∂(μ.prod ν) = 1 := by
  simp only [singlePassBayesNormalized_def, integral_div]
  exact div_self hsupp

/-- **Counterexample to literal `=` in Eq. (7)**:
on `1 × 1` standard matrix-normal densities (`lik x = MN(x; 1, 1)(0)`,
`trans x xPrev = MN(xPrev; 1, 1)(x)`, `prior xPrev = MN(0; 1, 1)(xPrev)`), each factor integrates
to `1`, the normalized posterior `singlePassBayesNormalized` integrates to `1` with positive
evidence, yet the literal unnormalized product integrates to `< 1` (`≠ 1`). -/
theorem singlePassSmoothing_literal_eq_counterexample :
    let lik : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun x ↦ matrixNormalPDFReal x 1 1 0
    let trans : Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
      fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x
    let prior : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev
    let evidence : ℝ := ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      singlePassBayesUnnorm lik trans prior p.1 p.2
    (∀ x : Matrix (Fin 1) (Fin 1) ℝ, ∫ y, matrixNormalPDFReal x 1 1 y = 1) ∧
      (∀ xPrev, ∫ x, trans x xPrev = 1) ∧
      (∫ xPrev, prior xPrev = 1) ∧
      0 < evidence ∧
      evidence ≠ 1 ∧
      ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
        singlePassBayesNormalized lik trans prior evidence p.1 p.2 = 1 := by
  dsimp only
  have hunit (M : Matrix (Fin 1) (Fin 1) ℝ) : ∫ x, matrixNormalPDFReal M 1 1 x = 1 :=
    integral_matrixNormalPDFReal_eq_one M Matrix.PosDef.one Matrix.PosDef.one
  have hcont_pdf : Continuous (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      matrixNormalPDFReal p.2 1 1 p.1) := by
    have hfn : (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        matrixNormalPDFReal p.2 1 1 p.1) = fun p ↦
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((p.1 0 0 - p.2 0 0) ^ 2) / 2) := by
      ext p
      rw [matrixNormalPDFReal_fin_of_posDef p.2 p.1 Matrix.PosDef.one Matrix.PosDef.one,
        Matrix.det_one, inv_one, Matrix.one_mul, Matrix.mul_one]
      simp only [Nat.cast_one, mul_one, Real.one_rpow]
      congr 2
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.transpose_apply]
      ring
    rw [hfn]
    refine Continuous.mul continuous_const (Real.continuous_exp.comp ?_)
    have hent : Continuous (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
    have hsub : Continuous (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        p.1 0 0 - p.2 0 0) :=
      (hent.comp continuous_fst).sub (hent.comp continuous_snd)
    exact ((hsub.pow 2).neg).div_const 2
  have hint_slice (xPrev : Matrix (Fin 1) (Fin 1) ℝ) :
      Integrable (fun x ↦ matrixNormalPDFReal xPrev 1 1 x * matrixNormalPDFReal 0 1 1 xPrev) :=
    (integrable_matrixNormalPDFReal xPrev 1 1).mul_const _
  have hcont_joint : Continuous (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      matrixNormalPDFReal p.2 1 1 p.1 * matrixNormalPDFReal 0 1 1 p.2) :=
    hcont_pdf.mul (hcont_pdf.comp (continuous_snd.prodMk continuous_const))
  have hint_joint : Integrable (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      matrixNormalPDFReal p.2 1 1 p.1 * matrixNormalPDFReal 0 1 1 p.2) := by
    rw [Measure.volume_eq_prod]
    refine (MeasureTheory.integrable_prod_iff' hcont_joint.aestronglyMeasurable).mpr
      ⟨ae_of_all _ hint_slice, ?_⟩
    have hnorm : (fun xPrev : Matrix (Fin 1) (Fin 1) ℝ ↦
        ∫ x, ‖matrixNormalPDFReal xPrev 1 1 x * matrixNormalPDFReal 0 1 1 xPrev‖) =
        fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev := by
      ext xPrev
      have hnn : ∀ x, 0 ≤ matrixNormalPDFReal xPrev 1 1 x * matrixNormalPDFReal 0 1 1 xPrev :=
        fun x ↦ mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _) (matrixNormalPDFReal_nonneg _ _ _ _)
      simp_rw [Real.norm_of_nonneg (hnn _), integral_mul_const, hunit, one_mul]
    rw [hnorm]
    exact integrable_matrixNormalPDFReal 0 1 1
  have hint_prod_one : ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      matrixNormalPDFReal p.2 1 1 p.1 * matrixNormalPDFReal 0 1 1 p.2 = 1 := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ (by
      rwa [← Measure.volume_eq_prod])]
    simp_rw [integral_mul_const, hunit, one_mul]
    exact hunit 0
  have hlik_bd (x : Matrix (Fin 1) (Fin 1) ℝ) : matrixNormalPDFReal x 1 1 0 ≤ 1 / 2 := by
    have hle := matrixNormalPDFReal_le_self x 0 Matrix.PosDef.one Matrix.PosDef.one
    rw [matrixNormalPDFReal_self_of_posDef x Matrix.PosDef.one Matrix.PosDef.one,
      Fintype.card_fin, Nat.cast_one, mul_one, Matrix.det_one, Real.one_rpow, mul_one, mul_one]
      at hle
    refine hle.trans ?_
    have hpi : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith))
  have hcont_lik : Continuous (fun x : Matrix (Fin 1) (Fin 1) ℝ ↦
      matrixNormalPDFReal x 1 1 0) :=
    hcont_pdf.comp (Continuous.prodMk continuous_const continuous_id)
  have hcont_prior : Continuous (fun xPrev : Matrix (Fin 1) (Fin 1) ℝ ↦
      matrixNormalPDFReal 0 1 1 xPrev) :=
    hcont_pdf.comp (Continuous.prodMk continuous_id continuous_const)
  have hcont_unnorm : Continuous (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
        (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
        (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2) := by
    simp only [singlePassBayesUnnorm_def]
    exact ((hcont_lik.comp continuous_fst).mul hcont_pdf).mul (hcont_prior.comp continuous_snd)
  have hint_unnorm : Integrable (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
      singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
        (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
        (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2) := by
    refine hint_joint.mono' hcont_unnorm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hnn : 0 ≤ singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
        (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
        (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2 :=
      mul_nonneg (mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _)
        (matrixNormalPDFReal_nonneg _ _ _ _)) (matrixNormalPDFReal_nonneg _ _ _ _)
    rw [Real.norm_of_nonneg hnn]
    simpa only [singlePassBayesUnnorm_def, mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right ((hlik_bd p.1).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
        (mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _) (matrixNormalPDFReal_nonneg _ _ _ _))
  have hpos_ev : 0 < ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
        (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
        (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2 := by
    refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p ↦
      mul_nonneg (mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _)
        (matrixNormalPDFReal_nonneg _ _ _ _)) (matrixNormalPDFReal_nonneg _ _ _ _))
      hint_unnorm).mpr ?_
    have hsupp : Function.support (fun p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ↦
        matrixNormalPDFReal p.1 1 1 0 * matrixNormalPDFReal p.2 1 1 p.1 *
          matrixNormalPDFReal 0 1 1 p.2) = Set.univ := by
      ext p
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact mul_ne_zero (mul_ne_zero
        (matrixNormalPDFReal_pos p.1 0 Matrix.PosDef.one Matrix.PosDef.one).ne'
        (matrixNormalPDFReal_pos p.2 p.1 Matrix.PosDef.one Matrix.PosDef.one).ne')
        (matrixNormalPDFReal_pos 0 p.2 Matrix.PosDef.one Matrix.PosDef.one).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr fun hvol ↦ by
      simp [hvol] at hint_prod_one
  have hle_half : (∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
      singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
        (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
        (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2) ≤ 1 / 2 := by
    calc (∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
          singlePassBayesUnnorm (fun x ↦ matrixNormalPDFReal x 1 1 0)
            (fun x xPrev ↦ matrixNormalPDFReal xPrev 1 1 x)
            (fun xPrev ↦ matrixNormalPDFReal 0 1 1 xPrev) p.1 p.2)
        ≤ ∫ p : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ,
            (1 / 2 : ℝ) * (matrixNormalPDFReal p.2 1 1 p.1 * matrixNormalPDFReal 0 1 1 p.2) := by
          refine MeasureTheory.integral_mono hint_unnorm (hint_joint.const_mul (1 / 2 : ℝ))
            fun p ↦ ?_
          simpa only [singlePassBayesUnnorm_def, mul_assoc] using
            mul_le_mul_of_nonneg_right (hlik_bd p.1)
              (mul_nonneg (matrixNormalPDFReal_nonneg _ _ _ _) (matrixNormalPDFReal_nonneg _ _ _ _))
      _ = 1 / 2 := by rw [integral_const_mul, hint_prod_one, mul_one]
  refine ⟨hunit, fun xPrev ↦ hunit xPrev, hunit 0, hpos_ev, by linarith, ?_⟩
  rw [Measure.volume_eq_prod]
  exact singlePassBayesNormalized_integral_eq_one volume volume _ _ _ (by
    rw [← Measure.volume_eq_prod]; exact hpos_ev.ne')

/-- Closed-form matrix-normal Kalman conditional mean update (Eq. (10a)):
`Xhat + ΣXY * ΣY⁻¹ * (Ybar - Yhat)`. -/
noncomputable def enksCondMean {r_x r_y m : ℕ}
    (Xhat : Matrix (Fin r_x) (Fin m) ℝ) (Yhat : Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ) (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ)
    (Ybar : Matrix (Fin r_y) (Fin m) ℝ) : Matrix (Fin r_x) (Fin m) ℝ :=
  Xhat + SigmaXY * SigmaY⁻¹ * (Ybar - Yhat)

lemma enksCondMean_def {r_x r_y m : ℕ}
    (Xhat : Matrix (Fin r_x) (Fin m) ℝ) (Yhat : Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ) (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ)
    (Ybar : Matrix (Fin r_y) (Fin m) ℝ) :
    enksCondMean Xhat Yhat SigmaXY SigmaY Ybar = Xhat + SigmaXY * SigmaY⁻¹ * (Ybar - Yhat) := by rfl

/-- Schur-complement conditional row covariance `ΣX - ΣXY * ΣY⁻¹ * ΣXYᵀ`. -/
noncomputable def enksCondCov {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) : Matrix (Fin r_x) (Fin r_x) ℝ :=
  SigmaX - SigmaXY * SigmaY⁻¹ * SigmaXYᵀ

lemma enksCondCov_def {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) :
    enksCondCov SigmaX SigmaXY SigmaY = SigmaX - SigmaXY * SigmaY⁻¹ * SigmaXYᵀ := by rfl

/-- Literal `+`-sign covariance update `ΣX + ΣXY * ΣY⁻¹ * ΣXYᵀ` printed in Eq. (10b). -/
noncomputable def enksLiteralPlusCov {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) : Matrix (Fin r_x) (Fin r_x) ℝ :=
  SigmaX + SigmaXY * SigmaY⁻¹ * SigmaXYᵀ

lemma enksLiteralPlusCov_def {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) :
    enksLiteralPlusCov SigmaX SigmaXY SigmaY = SigmaX + SigmaXY * SigmaY⁻¹ * SigmaXYᵀ := by rfl

private lemma fromBlocks_submatrix_inl_inl {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) :
    (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).submatrix Sum.inl Sum.inl = SigmaX := by
  ext i j; rfl

private lemma fromBlocks_submatrix_inl_inr {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) :
    (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).submatrix Sum.inl Sum.inr = SigmaXY := by
  ext i j; rfl

private lemma fromBlocks_submatrix_inr_inr {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ) :
    (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).submatrix Sum.inr Sum.inr = SigmaY := by
  ext i j; rfl

private lemma fromBlocks_submatrix_inr_posDef {r_x r_y : ℕ}
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} (hSigmaY : SigmaY.PosDef) :
    ((Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).submatrix Sum.inr Sum.inr).PosDef := by
  rwa [fromBlocks_submatrix_inr_inr]

private lemma fromBlocks_isSymm {r_x r_y : ℕ}
    {SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ} (hSigmaX : SigmaX.IsSymm)
    (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} (hSigmaY : SigmaY.PosDef) :
    (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).IsSymm :=
  Matrix.IsSymm.fromBlocks hSigmaX rfl hSigmaY.isHermitian.isSymm

/-- When `ΣY` is positive definite, `enksCondMean` agrees with `matrixNormalCondMean` on the
block matrix `Matrix.fromBlocks ΣX ΣXY ΣXYᵀ ΣY`. -/
theorem enksCondMean_eq_matrixNormalCondMean {r_x r_y m : ℕ}
    (Xhat : Matrix (Fin r_x) (Fin m) ℝ) (Yhat : Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} (hSigmaY : SigmaY.PosDef)
    (Ybar : Matrix (Fin r_y) (Fin m) ℝ) :
    enksCondMean Xhat Yhat SigmaXY SigmaY Ybar =
      matrixNormalCondMean (Matrix.fromRows Xhat Yhat)
        (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY) Ybar := by
  rw [matrixNormalCondMean_of_posDef _ (fromBlocks_submatrix_inr_posDef SigmaX SigmaXY hSigmaY),
    enksCondMean_def, fromBlocks_submatrix_inl_inr, fromBlocks_submatrix_inr_inr]
  have hM₁ : (Matrix.fromRows Xhat Yhat).submatrix Sum.inl id = Xhat := by ext i j; rfl
  have hM₂ : (Matrix.fromRows Xhat Yhat).submatrix Sum.inr id = Yhat := by ext i j; rfl
  rw [hM₁, hM₂]

/-- For symmetric `ΣX` and positive-definite `ΣY`, `enksCondCov` agrees with the Schur complement
`gaussianCondCov` of `Matrix.fromBlocks ΣX ΣXY ΣXYᵀ ΣY`. -/
theorem enksCondCov_eq_gaussianCondCov {r_x r_y : ℕ}
    {SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ} (hSigmaX : SigmaX.IsSymm)
    (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} (hSigmaY : SigmaY.PosDef) :
    enksCondCov SigmaX SigmaXY SigmaY =
      (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).gaussianCondCov := by
  rw [(Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).gaussianCondCov_eq_sub_transpose_of_isSymm
      (fromBlocks_isSymm hSigmaX SigmaXY hSigmaY)
      (fromBlocks_submatrix_inr_posDef SigmaX SigmaXY hSigmaY),
    enksCondCov_def, fromBlocks_submatrix_inl_inl, fromBlocks_submatrix_inl_inr,
    fromBlocks_submatrix_inr_inr]

/-- **Sign sharpness for Eq. (10b)**: whenever `ΣX` is symmetric, `ΣY` is positive definite, and
`ΣXY ≠ 0`, the true conditional row covariance `enksCondCov` strictly differs from the `+`-sign
expression `enksLiteralPlusCov`. -/
theorem enksCondCov_ne_enksLiteralPlusCov {r_x r_y : ℕ}
    {SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ} (hSigmaX : SigmaX.IsSymm)
    {SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ} (hSigmaXY : SigmaXY ≠ 0)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} (hSigmaY : SigmaY.PosDef) :
    enksCondCov SigmaX SigmaXY SigmaY ≠ enksLiteralPlusCov SigmaX SigmaXY SigmaY := by
  have hne :=
    (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).gaussianCondCov_ne_add_transpose_of_posDef
      (fromBlocks_isSymm hSigmaX SigmaXY hSigmaY)
      (fromBlocks_submatrix_inr_posDef SigmaX SigmaXY hSigmaY) hSigmaXY
  rwa [← enksCondCov_eq_gaussianCondCov hSigmaX SigmaXY hSigmaY, fromBlocks_submatrix_inl_inl,
    fromBlocks_submatrix_inl_inr, fromBlocks_submatrix_inr_inr, ← enksLiteralPlusCov_def] at hne

/-- **Jointly positive-definite counterexample witness for Eq. (10b)**: on
`ΣX = 2 • I_1`, `ΣXY = I_1`, `ΣY = 2 • I_1`, the full joint block covariance
`[[ΣX, ΣXY], [ΣXYᵀ, ΣY]]` is strictly positive definite yet `enksCondCov ≠ enksLiteralPlusCov`. -/
theorem enksCondCov_ne_enksLiteralPlusCov_witness :
    ∃ (SigmaX SigmaXY SigmaY : Matrix (Fin 1) (Fin 1) ℝ),
      (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).PosDef ∧
        SigmaX.IsSymm ∧ SigmaXY ≠ 0 ∧ SigmaY.PosDef ∧
        enksCondCov SigmaX SigmaXY SigmaY ≠ enksLiteralPlusCov SigmaX SigmaXY SigmaY := by
  let SigmaX : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let SigmaXY : Matrix (Fin 1) (Fin 1) ℝ := 1
  let SigmaY : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hSigmaX : SigmaX.IsSymm := by simp [SigmaX, Matrix.IsSymm]
  have hSigmaY : SigmaY.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hXY : SigmaXY ≠ 0 := one_ne_zero
  have hJoint : (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hHerm : (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (fromBlocks_isSymm hSigmaX SigmaXY hSigmaY).eq
    refine ⟨hHerm, fun v hv ↦ ?_⟩
    have hv' : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv (funext fun x ↦ by rcases x with i | i <;> fin_cases i <;> simp [hcon])
    have hq : star v ⬝ᵥ (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY) *ᵥ v =
        2 * (v (Sum.inl 0)) ^ 2 + 2 * v (Sum.inl 0) * v (Sum.inr 0) + 2 * (v (Sum.inr 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Pi.star_apply, star_trivial, SigmaX, SigmaXY, SigmaY,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.transpose_one]
      ring
    rw [hq]
    rcases hv' with h1 | h2
    · have hp : 0 < (v (Sum.inl 0)) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]
    · have hp : 0 < (v (Sum.inr 0)) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0)), sq_nonneg (v (Sum.inl 0))]
  exact ⟨SigmaX, SigmaXY, SigmaY, hJoint, hSigmaX, hXY, hSigmaY,
    enksCondCov_ne_enksLiteralPlusCov hSigmaX hXY hSigmaY⟩

/-- **Single-pass matrix-normal Bayesian conditioning theorem (Eqs. (8)–(10b))**:
if `[𝒳_{t|t-1}; Ȳ_{t|t-1}]` has joint matrix-normal law
`MN([Xhat; Yhat], [[ΣX, ΣXY], [ΣXYᵀ, ΣY]] ⊗ Ψ)` with `ΣY.PosDef`, then the regular conditional
distribution of `𝒳_t` given `Ȳ_t` agrees `(P.map Ȳ_t)`-a.e. with the matrix-normal law
`Ybar ↦ MN(enksCondMean Xhat Yhat ΣXY ΣY Ybar, enksCondCov ΣX ΣXY ΣY, Ψ)`. -/
theorem enksJoint_condDistrib_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r_x r_y m : ℕ}
    (Xproc : Ω → Matrix (Fin r_x) (Fin m) ℝ) (Yproc : Ω → Matrix (Fin r_y) (Fin m) ℝ)
    (Xhat : Matrix (Fin r_x) (Fin m) ℝ) (Yhat : Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hJoint : HasLaw (fun ω ↦ Matrix.fromRows (Xproc ω) (Yproc ω))
      (matrixNormalMeasure (Matrix.fromRows Xhat Yhat)
        (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY) Psi) P)
    (hSigma : (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).PosSemidef)
    (hSigmaY : SigmaY.PosDef) (hPsi : Psi.PosSemidef) :
    condDistrib Xproc Yproc P =ᵐ[P.map Yproc]
      (fun Ybar ↦ matrixNormalMeasure
        (enksCondMean Xhat Yhat SigmaXY SigmaY Ybar) (enksCondCov SigmaX SigmaXY SigmaY) Psi) := by
  have hSigmaX : SigmaX.IsSymm := by
    have h11 := hSigma.isHermitian.isSymm.submatrix Sum.inl
    rwa [fromBlocks_submatrix_inl_inl] at h11
  have hcond := condDistrib_matrixNormalMeasure
    (fun ω ↦ Matrix.fromRows (Xproc ω) (Yproc ω))
    (Matrix.fromRows Xhat Yhat) hJoint hSigma hPsi
  have hsub1 (ω : Ω) : (Matrix.fromRows (Xproc ω) (Yproc ω)).submatrix Sum.inl id = Xproc ω := by
    ext i j; rfl
  have hsub2 (ω : Ω) : (Matrix.fromRows (Xproc ω) (Yproc ω)).submatrix Sum.inr id = Yproc ω := by
    ext i j; rfl
  simp_rw [hsub1, hsub2] at hcond
  refine hcond.mono fun Ybar hYbar ↦ ?_
  rw [hYbar, matrixNormalCondKernel_apply,
    ← enksCondMean_eq_matrixNormalCondMean Xhat Yhat SigmaX SigmaXY hSigmaY Ybar,
    ← enksCondCov_eq_gaussianCondCov hSigmaX SigmaXY hSigmaY]

/-- **Pointwise conditional density ratio for single-pass matrix-normal smoothing**:
for positive-definite joint row covariance `Σ = [[ΣX, ΣXY], [ΣXYᵀ, ΣY]]` and column covariance `Ψ`,
dividing the joint density at `[𝒳_t; Ȳ_t]` by the marginal observation density at `Ȳ_t` yields
the matrix-normal posterior density `matrixNormalPDFReal (enksCondMean ...) (enksCondCov ...) Ψ 𝒳_t`
at every `(𝒳_t, Ȳ_t)`. -/
theorem enksJoint_pdf_ratio_eq {r_x r_y m : ℕ}
    (Xhat : Matrix (Fin r_x) (Fin m) ℝ) (Yhat : Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaX : Matrix (Fin r_x) (Fin r_x) ℝ) (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ)
    {SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ} {Psi : Matrix (Fin m) (Fin m) ℝ}
    (hSigma : (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).PosDef) (hPsi : Psi.PosDef)
    (Xval : Matrix (Fin r_x) (Fin m) ℝ) (Ybar : Matrix (Fin r_y) (Fin m) ℝ) :
    matrixNormalPDFReal (Matrix.fromRows Xhat Yhat)
        (Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY) Psi (Matrix.fromRows Xval Ybar) /
      matrixNormalPDFReal Yhat SigmaY Psi Ybar =
      matrixNormalPDFReal (enksCondMean Xhat Yhat SigmaXY SigmaY Ybar)
        (enksCondCov SigmaX SigmaXY SigmaY) Psi Xval := by
  have hSigmaX : SigmaX.IsSymm := by
    have h11 := hSigma.isHermitian.isSymm.submatrix Sum.inl
    rwa [fromBlocks_submatrix_inl_inl] at h11
  have hSigmaY : SigmaY.PosDef := by
    have hsub :
        ((Matrix.fromBlocks SigmaX SigmaXY SigmaXYᵀ SigmaY).submatrix Sum.inr Sum.inr).PosDef :=
      hSigma.submatrix Sum.inr_injective
    rwa [fromBlocks_submatrix_inr_inr] at hsub
  have hM₂ : (Matrix.fromRows Xhat Yhat).submatrix Sum.inr id = Yhat := by ext i j; rfl
  have hdiv := matrixNormalPDFReal_fromRows_div_eq (Matrix.fromRows Xhat Yhat)
    hSigma hPsi Xval Ybar
  rw [hM₂, fromBlocks_submatrix_inr_inr,
    ← enksCondMean_eq_matrixNormalCondMean Xhat Yhat SigmaX SigmaXY hSigmaY Ybar,
    ← enksCondCov_eq_gaussianCondCov hSigmaX SigmaXY hSigmaY] at hdiv
  exact hdiv

end MatrixNormalConditioning

/-! ### Ensemble Sample Moments, `λ`-Cancellation, and Empirical-Mean Consistency -/

section EnsembleMomentsAndGain

/-- Ensemble sample mean `(1 / N) ∑_{i=1}^N E_i` of `N` matrix particles in `Matrix ι κ ℝ`
(Eqs. (11) and (14a), uniformly normalizing Eqs. (13a) and (15a)). -/
noncomputable def ensembleMean {N : ℕ} {ι κ : Type*} (E : Fin N → Matrix ι κ ℝ) :
    Matrix ι κ ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, E i

lemma ensembleMean_def {N : ℕ} {ι κ : Type*} (E : Fin N → Matrix ι κ ℝ) :
    ensembleMean E = ((N : ℝ)⁻¹) • ∑ i : Fin N, E i := by rfl

/-- When `[NeZero N]`, the sample mean of a constant ensemble `fun _ ↦ M` equals `M`. -/
theorem ensembleMean_const {N : ℕ} {ι κ : Type*} [NeZero N] (M : Matrix ι κ ℝ) :
    ensembleMean (fun _ : Fin N ↦ M) = M := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [ensembleMean_def, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hN]

/-- Unnormalized ensemble sum `∑_{i=1}^N E_i` printed without `1 / N` in Eqs. (13a) and (15a)
(`ArXiv_OIC_CNN.tex:387, 417`). -/
def ensembleLiteralSum {N : ℕ} {ι κ : Type*} (E : Fin N → Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  ∑ i : Fin N, E i

lemma ensembleLiteralSum_def {N : ℕ} {ι κ : Type*} (E : Fin N → Matrix ι κ ℝ) :
    ensembleLiteralSum E = ∑ i : Fin N, E i := by rfl

theorem ensembleLiteralSum_eq_nsmul_ensembleMean {N : ℕ} {ι κ : Type*} [NeZero N]
    (E : Fin N → Matrix ι κ ℝ) :
    ensembleLiteralSum E = (N : ℝ) • ensembleMean E := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ensembleLiteralSum_def, ensembleMean_def, smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- **Counterexample to omitting `1 / N` in Eqs. (13a) and (15a) (`ArXiv_OIC_CNN.tex:387, 417`)**:
for any ensemble size `2 ≤ N` and any nonzero matrix `M ≠ 0`, the unnormalized sum
`ensembleLiteralSum (fun _ ↦ M) = N • M` differs strictly from both `M` and `ensembleMean`. -/
theorem ensembleLiteralSum_const_ne {N : ℕ} {ι κ : Type*} (hN : 2 ≤ N)
    {M : Matrix ι κ ℝ} (hM : M ≠ 0) :
    ensembleLiteralSum (fun _ : Fin N ↦ M) ≠ M ∧
      ensembleLiteralSum (fun _ : Fin N ↦ M) ≠ ensembleMean (fun _ : Fin N ↦ M) := by
  have : NeZero N := ⟨by omega⟩
  have hne : ensembleLiteralSum (fun _ : Fin N ↦ M) ≠ M := by
    rw [ensembleLiteralSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    intro h
    have hsub : ((N : ℝ) - 1) • M = 0 := by
      rw [sub_smul, one_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with hcoef | hzero
    · have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    · exact hM hzero
  exact ⟨hne, by rwa [ensembleMean_const]⟩

/-- Trace normalization scalar `λ = 1 / tr(Ψ)` appearing in Eqs. (13b)–(15e). -/
noncomputable def enksTraceNorm {κ : Type*} [Fintype κ] (Psi : Matrix κ κ ℝ) : ℝ :=
  (Psi.trace)⁻¹

lemma enksTraceNorm_def {κ : Type*} [Fintype κ] (Psi : Matrix κ κ ℝ) :
    enksTraceNorm Psi = (Psi.trace)⁻¹ := by rfl

/-- Empirical row covariance matrix `(λ / N) ∑_{i=1}^N (E_i - Ê) (E_i - Ê)ᵀ`
(Eqs. (13b), (14c), and (15d)). -/
noncomputable def ensembleRowCov {N : ℕ} {ι κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  (lmbd / (N : ℝ)) • ∑ i : Fin N, (E i - ensembleMean E) * (E i - ensembleMean E)ᵀ

lemma ensembleRowCov_def {N : ℕ} {ι κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι κ ℝ) :
    ensembleRowCov lmbd E =
      (lmbd / (N : ℝ)) • ∑ i : Fin N, (E i - ensembleMean E) * (E i - ensembleMean E)ᵀ := by rfl

/-- Empirical row cross-covariance matrix `(λ / N) ∑_{i=1}^N (E_i - Ê) (F_i - F̂)ᵀ`
(Eqs. (13c) and (15e)). -/
noncomputable def ensembleRowCrossCov {N : ℕ} {ι_x ι_y κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι_x κ ℝ) (F : Fin N → Matrix ι_y κ ℝ) : Matrix ι_x ι_y ℝ :=
  (lmbd / (N : ℝ)) • ∑ i : Fin N, (E i - ensembleMean E) * (F i - ensembleMean F)ᵀ

lemma ensembleRowCrossCov_def {N : ℕ} {ι_x ι_y κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι_x κ ℝ) (F : Fin N → Matrix ι_y κ ℝ) :
    ensembleRowCrossCov lmbd E F =
      (lmbd / (N : ℝ)) • ∑ i : Fin N, (E i - ensembleMean E) * (F i - ensembleMean F)ᵀ := by rfl

/-- Scaling `lmbd` multiplies `ensembleRowCov` linearly. -/
theorem ensembleRowCov_eq_smul_one {N : ℕ} {ι κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι κ ℝ) :
    ensembleRowCov lmbd E = lmbd • ensembleRowCov 1 E := by
  simp only [ensembleRowCov_def, smul_smul, div_eq_mul_inv, one_mul]

/-- Scaling `lmbd` multiplies `ensembleRowCrossCov` linearly. -/
theorem ensembleRowCrossCov_eq_smul_one {N : ℕ} {ι_x ι_y κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι_x κ ℝ) (F : Fin N → Matrix ι_y κ ℝ) :
    ensembleRowCrossCov lmbd E F = lmbd • ensembleRowCrossCov 1 E F := by
  simp only [ensembleRowCrossCov_def, smul_smul, div_eq_mul_inv, one_mul]

/-- The empirical row covariance `ensembleRowCov lmbd E` is symmetric for every `lmbd : ℝ`. -/
theorem ensembleRowCov_isSymm {N : ℕ} {ι κ : Type*} [Fintype κ] (lmbd : ℝ)
    (E : Fin N → Matrix ι κ ℝ) :
    (ensembleRowCov lmbd E).IsSymm := by
  rw [ensembleRowCov_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For `0 ≤ lmbd`, the empirical row covariance `ensembleRowCov lmbd E` is positive semidefinite.
-/
theorem ensembleRowCov_posSemidef {N : ℕ} {ι κ : Type*} [Finite ι] [Fintype κ]
    {lmbd : ℝ} (hlmbd : 0 ≤ lmbd) (E : Fin N → Matrix ι κ ℝ) :
    (ensembleRowCov lmbd E).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  rw [ensembleRowCov_def]
  refine Matrix.PosSemidef.smul ?_ (div_nonneg hlmbd (Nat.cast_nonneg N))
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
  have h1 : ((E i - ensembleMean E) * (1 : Matrix κ κ ℝ) * (E i - ensembleMean E)ᴴ).PosSemidef :=
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (E i - ensembleMean E)
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-- **Exact `λ`-cancellation in the ensemble Kalman gain (Section IV-B, line 413)**:
for any nonzero trace-normalization factor `lmbd ≠ 0` and invertible empirical observation
covariance `ensembleRowCov 1 F`, `lmbd` cancels between `Σ_{t|t-1}^{\mathcal{X}\bar{Y}}` and
`(Σ_{t|t-1}^{\bar{Y}})⁻¹` in Eq. (14b). -/
theorem enksKalmanGain_smul_invariant {N : ℕ} {ι_x ι_y κ : Type*}
    [Fintype ι_y] [DecidableEq ι_y] [Fintype κ] {lmbd : ℝ} (hlmbd : lmbd ≠ 0)
    (E : Fin N → Matrix ι_x κ ℝ) {F : Fin N → Matrix ι_y κ ℝ}
    (hdet : IsUnit (ensembleRowCov 1 F).det) :
    ensembleRowCrossCov lmbd E F * (ensembleRowCov lmbd F)⁻¹ =
      ensembleRowCrossCov 1 E F * (ensembleRowCov 1 F)⁻¹ := by
  let _ : Invertible lmbd := invertibleOfNonzero hlmbd
  rw [ensembleRowCrossCov_eq_smul_one, ensembleRowCov_eq_smul_one,
    Matrix.inv_smul (ensembleRowCov 1 F) lmbd hdet,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_invOf_self, one_smul]

/-- Perturbed-observation ensemble Kalman smoothing update for particle `i` (Eq. (14b)):
`𝒳_{t|t}^i = 𝒳_{t|t-1}^i + ΣXY * ΣY⁻¹ * (Ȳ_t - Ȳ_{t|t-1}^i)`. -/
noncomputable def enksUpdateSample {N : ℕ} {ι_x ι_y κ : Type*}
    [Fintype ι_y] [DecidableEq ι_y]
    (E : Fin N → Matrix ι_x κ ℝ) (Yens : Fin N → Matrix ι_y κ ℝ)
    (SigmaXY : Matrix ι_x ι_y ℝ) (SigmaY : Matrix ι_y ι_y ℝ)
    (Ybar : Matrix ι_y κ ℝ) (i : Fin N) : Matrix ι_x κ ℝ :=
  E i + SigmaXY * SigmaY⁻¹ * (Ybar - Yens i)

lemma enksUpdateSample_def {N : ℕ} {ι_x ι_y κ : Type*}
    [Fintype ι_y] [DecidableEq ι_y]
    (E : Fin N → Matrix ι_x κ ℝ) (Yens : Fin N → Matrix ι_y κ ℝ)
    (SigmaXY : Matrix ι_x ι_y ℝ) (SigmaY : Matrix ι_y ι_y ℝ)
    (Ybar : Matrix ι_y κ ℝ) (i : Fin N) :
    enksUpdateSample E Yens SigmaXY SigmaY Ybar i = E i + SigmaXY * SigmaY⁻¹ * (Ybar - Yens i) := by
  rfl

/-- **Empirical-mean consistency of the ensemble Kalman update**: for `[NeZero N]`, the sample mean
`(1 / N) ∑_{i=1}^N 𝒳_{t|t}^i` of the particle updates (Eqs. (14a)–(14b)) equals the closed-form
Kalman mean update `enksCondMean Ê Ŷ ΣXY ΣY Ȳ_t` (Eq. (10a)) evaluated at the ensemble means. -/
theorem enksUpdateSample_mean_eq_enksCondMean {N r_x r_y m : ℕ} [NeZero N]
    (E : Fin N → Matrix (Fin r_x) (Fin m) ℝ)
    (Yens : Fin N → Matrix (Fin r_y) (Fin m) ℝ)
    (SigmaXY : Matrix (Fin r_x) (Fin r_y) ℝ) (SigmaY : Matrix (Fin r_y) (Fin r_y) ℝ)
    (Ybar : Matrix (Fin r_y) (Fin m) ℝ) :
    ensembleMean (enksUpdateSample E Yens SigmaXY SigmaY Ybar) =
      enksCondMean (ensembleMean E) (ensembleMean Yens) SigmaXY SigmaY Ybar := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [ensembleMean_def, enksUpdateSample_def, enksCondMean_def, Finset.sum_add_distrib,
    smul_add]
  congr 1
  simp_rw [← Matrix.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul,
    ← Matrix.mul_smul, ← Matrix.mul_sub]

end EnsembleMomentsAndGain

/-! ### Single-Pass EnKS Recursion and Receding-Horizon `Kalman-MPC` (Algorithm 1) -/

section KalmanMPCAlgorithm

/-- Perturbed virtual observation ensemble `Ȳ_{t|t-1}^i = H X̄_{t|t-1}^i + V̄_t^i` (Eq. (12)). -/
def enksPerturbedObsEnsemble {N n l m : ℕ}
    (XbarEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (VbarEns : Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (i : Fin N) : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ :=
  virtualObsMatrix n l * XbarEns i + VbarEns i

lemma enksPerturbedObsEnsemble_def {N n l m : ℕ}
    (XbarEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (VbarEns : Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (i : Fin N) :
    enksPerturbedObsEnsemble XbarEns VbarEns i =
      virtualObsMatrix n l * XbarEns i + VbarEns i := by rfl

/-- Samplewise CNN virtual-state prediction `X̄_{t+1|t}^i = f_{CNN}(X̄_{t|t}^i) + W̄_t^i`
(Eq. (15b)). -/
def enksPredictMember {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wt : Matrix (Fin l) (Fin m) ℝ) :
    Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  virtualDynamicsMap Θ Xbar + packVirtualProcessNoise Wt

lemma enksPredictMember_def {n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (Xbar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wt : Matrix (Fin l) (Fin m) ℝ) :
    enksPredictMember Θ Xbar Wt = virtualDynamicsMap Θ Xbar + packVirtualProcessNoise Wt := by rfl

/-- State of the single-pass EnKS smoother after `s` prediction-update stages: an ensemble of `N`
augmented trajectories over `Fin (s + 1)`, each taking values in `ℝ^{((n + l) + l) × m}`. -/
abbrev EnKSHorizonState (N n l m s : ℕ) :=
  Fin N → Fin (s + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ

/-- Concatenate a new predicted virtual state `XbarNext` onto an `(s + 1)`-step trajectory
`traj : Fin (s + 1) → Matrix ...` to form an `(s + 2)`-step trajectory (Eq. (15c)). -/
def concatVirtualTrajectory {n l m s : ℕ}
    (traj : Fin (s + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (XbarNext : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    Fin (s + 2) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
  Fin.snoc traj XbarNext

@[simp, grind =]
theorem concatVirtualTrajectory_castSucc {n l m s : ℕ}
    (traj : Fin (s + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (XbarNext : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) (t : Fin (s + 1)) :
    concatVirtualTrajectory traj XbarNext t.castSucc = traj t := by
  simp [concatVirtualTrajectory]

@[simp, grind =]
theorem concatVirtualTrajectory_last {n l m s : ℕ}
    (traj : Fin (s + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (XbarNext : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) :
    concatVirtualTrajectory traj XbarNext (Fin.last (s + 1)) = XbarNext := by
  simp [concatVirtualTrajectory]

/-- Flatten an `(s + 1)`-step trajectory `traj : Fin (s + 1) → Matrix ι κ ℝ` vertically into a
single block matrix `Matrix (Fin (s + 1) × ι) κ ℝ` representing `{\mathcal X}_t^i` in Eqs. (14c)
and (15d)–(15f). -/
def trajectoryBlockMatrix {s : ℕ} {ι κ : Type*}
    (traj : Fin (s + 1) → Matrix ι κ ℝ) : Matrix (Fin (s + 1) × ι) κ ℝ :=
  fun p j ↦ traj p.1 p.2 j

lemma trajectoryBlockMatrix_def {s : ℕ} {ι κ : Type*}
    (traj : Fin (s + 1) → Matrix ι κ ℝ) (t : Fin (s + 1)) (r : ι) (j : κ) :
    trajectoryBlockMatrix traj (t, r) j = traj t r j := by rfl

/-- Block-concatenated predicted trajectory covariance (Eq. (15f)):
`[[SigmaPrev, SigmaCross], [SigmaCrossᵀ, SigmaNew]]` over `Fin (s + 2) × ι`. -/
def blockConcatCov {s : ℕ} {ι : Type*}
    (SigmaPrev : Matrix (Fin (s + 1) × ι) (Fin (s + 1) × ι) ℝ)
    (SigmaCross : Matrix (Fin (s + 1) × ι) ι ℝ)
    (SigmaNew : Matrix ι ι ℝ) : Matrix (Fin (s + 2) × ι) (Fin (s + 2) × ι) ℝ :=
  fun p₁ p₂ ↦
    Fin.lastCases
      (Fin.lastCases (SigmaNew p₁.2 p₂.2) (fun t₂ ↦ SigmaCross (t₂, p₂.2) p₁.2) p₂.1)
      (fun t₁ ↦ Fin.lastCases (SigmaCross (t₁, p₁.2) p₂.2)
        (fun t₂ ↦ SigmaPrev (t₁, p₁.2) (t₂, p₂.2)) p₂.1)
      p₁.1

lemma blockConcatCov_def {s : ℕ} {ι : Type*}
    (SigmaPrev : Matrix (Fin (s + 1) × ι) (Fin (s + 1) × ι) ℝ)
    (SigmaCross : Matrix (Fin (s + 1) × ι) ι ℝ)
    (SigmaNew : Matrix ι ι ℝ)
    (p₁ p₂ : Fin (s + 2) × ι) :
    blockConcatCov SigmaPrev SigmaCross SigmaNew p₁ p₂ =
      Fin.lastCases
        (Fin.lastCases (SigmaNew p₁.2 p₂.2) (fun t₂ ↦ SigmaCross (t₂, p₂.2) p₁.2) p₂.1)
        (fun t₁ ↦ Fin.lastCases (SigmaCross (t₁, p₁.2) p₂.2)
          (fun t₂ ↦ SigmaPrev (t₁, p₁.2) (t₂, p₂.2)) p₂.1)
        p₁.1 := by rfl

private lemma ensembleMean_trajectoryBlockMatrix_snoc {N s : ℕ} {ι κ : Type*}
    (ens : Fin N → Fin (s + 1) → Matrix ι κ ℝ) (tail : Fin N → Matrix ι κ ℝ) :
    (∀ t r j,
        ensembleMean (fun i ↦ trajectoryBlockMatrix (Fin.snoc (ens i) (tail i)))
          (t.castSucc, r) j =
        ensembleMean (fun i ↦ trajectoryBlockMatrix (ens i)) (t, r) j) ∧
      (∀ r j,
        ensembleMean (fun i ↦ trajectoryBlockMatrix (Fin.snoc (ens i) (tail i)))
          (Fin.last (s + 1), r) j =
        ensembleMean tail r j) := by
  constructor
  · intro t r j
    simp only [ensembleMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      trajectoryBlockMatrix_def, Fin.snoc_castSucc]
  · intro r j
    simp only [ensembleMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      trajectoryBlockMatrix_def, Fin.snoc_last]

/-- **Block-covariance concatenation identity (Eqs. (15d)–(15f))**: concatenating `SigmaPrev`
(`Σ_{t|t}^{\mathcal{X}}`), the prior-trajectory cross-covariance `SigmaCross`
(`Σ_{t+1|t}^{\mathcal{X}\bar{X}}`), and the predicted-step covariance `SigmaNew`
(`Σ_{t+1|t}^{\bar{X}}`) equals the empirical joint covariance of the concatenated trajectory
`Fin.snoc (ens i) (tail i)`. -/
theorem blockConcatCov_ensembleRowCov {N s : ℕ} {ι κ : Type*} [Fintype κ] (lmbd : ℝ)
    (ens : Fin N → Fin (s + 1) → Matrix ι κ ℝ) (tail : Fin N → Matrix ι κ ℝ) :
    blockConcatCov
        (ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix (ens i)))
        (ensembleRowCrossCov lmbd (fun i ↦ trajectoryBlockMatrix (ens i)) tail)
        (ensembleRowCov lmbd tail) =
      ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix (Fin.snoc (ens i) (tail i))) := by
  obtain ⟨hcast, hlast⟩ := ensembleMean_trajectoryBlockMatrix_snoc ens tail
  ext ⟨t₁, r₁⟩ ⟨t₂, r₂⟩
  refine Fin.lastCases ?_ (fun t₁' ↦ ?_) t₁ <;> refine Fin.lastCases ?_ (fun t₂' ↦ ?_) t₂
  · simp only [blockConcatCov_def, Fin.lastCases_last, ensembleRowCov_def, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      trajectoryBlockMatrix_def, Fin.snoc_last, hlast]
  · simp only [blockConcatCov_def, Fin.lastCases_last, Fin.lastCases_castSucc, ensembleRowCov_def,
      ensembleRowCrossCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, trajectoryBlockMatrix_def, Fin.snoc_last,
      Fin.snoc_castSucc, hlast, hcast]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [blockConcatCov_def, Fin.lastCases_castSucc, Fin.lastCases_last, ensembleRowCov_def,
      ensembleRowCrossCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, trajectoryBlockMatrix_def, Fin.snoc_castSucc,
      Fin.snoc_last, hcast, hlast]
  · simp only [blockConcatCov_def, Fin.lastCases_castSucc, ensembleRowCov_def, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      trajectoryBlockMatrix_def, Fin.snoc_castSucc, hcast]

/-- **Row-dimension mismatch for Eq. (15e)**: when `0 < n + l`,
the concatenated trajectory `{\mathcal X}_{t+1|t}^i` has strictly more block rows `(s + 2) * r`
than the `(s + 1) * r` rows required by the off-diagonal block `Σ_{t+1|t}^{\mathcal{X}\bar{X}}` in
Eq. (15f), explaining why `{\mathcal X}_{t|t}^i` must be
used in Eq. (15e). -/
theorem literalPredictionCrossCov_dim_mismatch {n l s : ℕ} (hnl : 0 < n + l) :
    Fintype.card (Fin (s + 1) × ((Fin n ⊕ Fin l) ⊕ Fin l)) <
      Fintype.card (Fin (s + 2) × ((Fin n ⊕ Fin l) ⊕ Fin l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  nlinarith

/-- Fast single-pass EnKS prediction-update stage (Algorithm 1, Lines 6–10 skipping optional
covariance Lines 8 and 11). -/
noncomputable def enksStepFast {N n l m s : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (Wens : Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vens : Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (ens : EnKSHorizonState N n l m s) : EnKSHorizonState N n l m (s + 1) :=
  let pred : EnKSHorizonState N n l m (s + 1) := fun i ↦
    concatVirtualTrajectory (ens i)
      (enksPredictMember Θ (ens i (Fin.last s)) (Wens i))
  let Yens : Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ := fun i ↦
    virtualObsMatrix n l * pred i (Fin.last (s + 1)) + Vens i
  let SigmaY : Matrix (Fin n ⊕ Fin l) (Fin n ⊕ Fin l) ℝ := ensembleRowCov 1 Yens
  fun i t ↦
    let SigmaXYt : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin n ⊕ Fin l) ℝ :=
      ensembleRowCrossCov 1 (fun j ↦ pred j t) Yens
    enksUpdateSample (fun j ↦ pred j t) Yens SigmaXYt SigmaY YbarRef i

/-- Joint trajectory covariance matrix type `Σ^{\mathcal{X}}` across `Fin (s + 1)` horizon steps
and virtual row dimension `(n + l) + l`. -/
abbrev EnKSJointCov (n l s : ℕ) :=
  Matrix (Fin (s + 1) × ((Fin n ⊕ Fin l) ⊕ Fin l))
    (Fin (s + 1) × ((Fin n ⊕ Fin l) ⊕ Fin l)) ℝ

/-- Full single-pass EnKS prediction-update stage including the optional joint smoothed covariance
updates of Algorithm 1 Lines 8 and 11: computes `Σ_{t+1|t}^{\bar{X}}` (Eq. (15d)),
`Σ_{t+1|t}^{\mathcal{X}\bar{X}}` (Eq. (15e)), the block-concatenated predicted trajectory
covariance `Σ_{t+1|t}^{\mathcal{X}}` (Eq. (15f), Line 8) from the incoming `state.2.2`, and the
updated full joint trajectory covariance `Σ_{t|t}^{\mathcal{X}}` (Eq. (14c), Line 11). -/
noncomputable def enksStepFull {N n l m s : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (lmbd : ℝ) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (Wens : Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vens : Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (state : EnKSHorizonState N n l m s × EnKSJointCov n l s × EnKSJointCov n l s) :
    EnKSHorizonState N n l m (s + 1) × EnKSJointCov n l (s + 1) × EnKSJointCov n l (s + 1) :=
  let predLast : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ := fun i ↦
    enksPredictMember Θ (state.1 i (Fin.last s)) (Wens i)
  let SigmaXbarPred : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) ((Fin n ⊕ Fin l) ⊕ Fin l) ℝ :=
    ensembleRowCov lmbd predLast
  let SigmaCrossPred :
      Matrix (Fin (s + 1) × ((Fin n ⊕ Fin l) ⊕ Fin l)) ((Fin n ⊕ Fin l) ⊕ Fin l) ℝ :=
    ensembleRowCrossCov lmbd (fun i ↦ trajectoryBlockMatrix (state.1 i)) predLast
  let SigmaPred : EnKSJointCov n l (s + 1) :=
    blockConcatCov state.2.2 SigmaCrossPred SigmaXbarPred
  let upd := enksStepFast Θ YbarRef Wens Vens state.1
  let SigmaPost : EnKSJointCov n l (s + 1) :=
    ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix (upd i))
  (upd, SigmaPred, SigmaPost)

/-- Inductive `s`-step prefix of the fast single-pass EnKS horizon smoother (`0 ≤ s ≤ H`). -/
noncomputable def kalmanMPCHorizonFastLoop {N n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    {s : ℕ} → s ≤ H → EnKSHorizonState N n l m s
  | 0, _ => fun i _ ↦ initEns i
  | s + 1, hs =>
    let prev := kalmanMPCHorizonFastLoop Θ YbarRef initEns Wseq Vseq (Nat.le_of_succ_le hs)
    let idx : Fin H := ⟨s, hs⟩
    enksStepFast Θ YbarRef (Wseq idx) (Vseq idx) prev

/-- Inductive `s`-step prefix of the full single-pass EnKS horizon smoother (`0 ≤ s ≤ H`), tracking
both the predicted joint covariance `Σ_{t+1|t}^{\mathcal{X}}` (Line 8) and the updated joint
covariance `Σ_{t|t}^{\mathcal{X}}` (Line 11). -/
noncomputable def kalmanMPCHorizonFullLoop {N n l m H : ℕ}
    (Θ : SpatiotemporalConvNet n l m) (lmbd : ℝ) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    {s : ℕ} → s ≤ H →
      EnKSHorizonState N n l m s × EnKSJointCov n l s × EnKSJointCov n l s
  | 0, _ =>
    let ens0 : EnKSHorizonState N n l m 0 := fun i _ ↦ initEns i
    let cov0 : EnKSJointCov n l 0 := ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix (ens0 i))
    (ens0, cov0, cov0)
  | s + 1, hs =>
    let prev := kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq (Nat.le_of_succ_le hs)
    let idx : Fin H := ⟨s, hs⟩
    enksStepFull Θ lmbd YbarRef (Wseq idx) (Vseq idx) prev

/-- Multi-step fast single-pass EnKS horizon smoother (`Algorithm 1`, Lines 4–13 with optional
covariance steps omitted), returning the smoothed ensemble mean trajectory and extracted control
sequence `Û_{k|k:k+H}`. -/
noncomputable def kalmanMPCHorizonFast {N n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    (Fin (H + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ) :=
  let finalEns := kalmanMPCHorizonFastLoop Θ YbarRef initEns Wseq Vseq (le_refl H)
  let Xhat : Fin (H + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
    fun t ↦ ensembleMean (fun i ↦ finalEns i t)
  (Xhat, fun t ↦ virtualControlOf (Xhat t))

/-- Full single-pass EnKS horizon smoother (`Algorithm 1`, Lines 4–13 executing optional covariance
updates Lines 8 and 11), returning `((Xhat, Uhat), (SigmaPredFinal, SigmaPostFinal))`. -/
noncomputable def kalmanMPCHorizonFull {N n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (lmbd : ℝ) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    ((Fin (H + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ) ×
      (Fin (H + 1) → Matrix (Fin l) (Fin m) ℝ)) ×
      (EnKSJointCov n l H × EnKSJointCov n l H) :=
  let finalState := kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq (le_refl H)
  let Xhat : Fin (H + 1) → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ :=
    fun t ↦ ensembleMean (fun i ↦ finalState.1 i t)
  ((Xhat, fun t ↦ virtualControlOf (Xhat t)), finalState.2)

/-- **Equivalence of skipping optional covariance updates (Algorithm 1 note: "Lines 8 and 11 are
skippable")**: executing `kalmanMPCHorizonFull` yields the exact same smoothed ensemble mean
trajectory and extracted control sequence as `kalmanMPCHorizonFast`. -/
theorem kalmanMPCHorizon_full_fst_eq_fast {N n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (lmbd : ℝ) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    (kalmanMPCHorizonFull Θ lmbd YbarRef initEns Wseq Vseq).1 =
      kalmanMPCHorizonFast Θ YbarRef initEns Wseq Vseq := by
  have hrec : ∀ {s : ℕ} (hs : s ≤ H),
      (kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).1 =
        kalmanMPCHorizonFastLoop Θ YbarRef initEns Wseq Vseq hs := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      simp only [kalmanMPCHorizonFullLoop, kalmanMPCHorizonFastLoop, enksStepFull]
      rw [ih (Nat.le_of_succ_le hs)]
  simp only [kalmanMPCHorizonFull, kalmanMPCHorizonFast]
  rw [hrec (le_refl H)]

/-- **Covariance-loop consistency for `kalmanMPCHorizonFull`**: at every stage `s ≤ H`, the
updated joint covariance `SigmaPost` (Line 11) matches the direct empirical joint covariance of the
smoothed ensemble, and the recursively block-concatenated predicted covariance `SigmaPred` (Line 8,
Eqs. (15d)–(15f)) matches the direct empirical joint covariance of the predicted trajectory. -/
theorem kalmanMPCHorizonFull_cov_eq_empirical {N n l m H : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (lmbd : ℝ) (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initEns : Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wseq : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vseq : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    (∀ {s : ℕ} (hs : s ≤ H),
      (kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).2.2 =
        ensembleRowCov lmbd (fun i ↦
          trajectoryBlockMatrix
            ((kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).1 i))) ∧
      (∀ {s : ℕ} (hs : s + 1 ≤ H),
        let prev := kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq (Nat.le_of_succ_le hs)
        (kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).2.1 =
          ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix
            (concatVirtualTrajectory (prev.1 i)
              (enksPredictMember Θ (prev.1 i (Fin.last s)) (Wseq ⟨s, hs⟩ i))))) ∧
      ((kalmanMPCHorizonFull Θ lmbd YbarRef initEns Wseq Vseq).2.2 =
        ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix
          (kalmanMPCHorizonFastLoop Θ YbarRef initEns Wseq Vseq (le_refl H) i))) := by
  have hpost : ∀ {s : ℕ} (hs : s ≤ H),
      (kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).2.2 =
        ensembleRowCov lmbd (fun i ↦ trajectoryBlockMatrix
          ((kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).1 i)) := by
    intro s hs
    cases s with
    | zero => rfl
    | succ s => rfl
  refine ⟨hpost, ?_, ?_⟩
  · intro s hs
    simp only [kalmanMPCHorizonFullLoop, enksStepFull, concatVirtualTrajectory]
    rw [hpost (Nat.le_of_succ_le hs)]
    exact blockConcatCov_ensembleRowCov lmbd _ _
  · simp only [kalmanMPCHorizonFull]
    rw [hpost (le_refl H)]
    congr 1
    funext i
    congr 1
    have hfst : ∀ {s : ℕ} (hs : s ≤ H),
        (kalmanMPCHorizonFullLoop Θ lmbd YbarRef initEns Wseq Vseq hs).1 =
          kalmanMPCHorizonFastLoop Θ YbarRef initEns Wseq Vseq hs := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        simp only [kalmanMPCHorizonFullLoop, kalmanMPCHorizonFastLoop, enksStepFull]
        rw [ih (Nat.le_of_succ_le hs)]
    rw [hfst (le_refl H)]

/-- Receding-horizon closed-loop `Kalman-MPC` outer controller (`Algorithm 1`, Lines 3–15):
for positive horizon `[NeZero H]`, at each outer control step `k` solves the `H`-step EnKS
smoothing problem (`kalmanMPCHorizonFast (H := H)`) from the current ensemble initialization and
applies the first active control command `Û_{k|k+1}` to advance the spatio-temporal CNN state. -/
noncomputable def kalmanMPCReceding {N n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (H : ℕ) [NeZero H] (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initFn : ℕ → Matrix (Fin n) (Fin m) ℝ →
      Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wfn : ℕ → Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vfn : ℕ → Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    ℕ → Matrix (Fin n) (Fin m) ℝ
  | 0 => virtualStateOf (ensembleMean (initFn 0 0))
  | k + 1 =>
    let Xk := kalmanMPCReceding Θ H YbarRef initFn Wfn Vfn k
    let Uhat := (kalmanMPCHorizonFast (H := H) Θ YbarRef (initFn k Xk) (Wfn k) (Vfn k)).2
    Θ.eval Xk (Uhat ⟨1, Nat.succ_lt_succ (NeZero.pos H)⟩)

@[simp, grind =]
theorem kalmanMPCReceding_zero {N n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (H : ℕ) [NeZero H] (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initFn : ℕ → Matrix (Fin n) (Fin m) ℝ →
      Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wfn : ℕ → Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vfn : ℕ → Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) :
    kalmanMPCReceding Θ H YbarRef initFn Wfn Vfn 0 =
      virtualStateOf (ensembleMean (initFn 0 0)) := by rfl

@[simp, grind =]
theorem kalmanMPCReceding_succ {N n l m : ℕ} (Θ : SpatiotemporalConvNet n l m)
    (H : ℕ) [NeZero H] (YbarRef : Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (initFn : ℕ → Matrix (Fin n) (Fin m) ℝ →
      Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ)
    (Wfn : ℕ → Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
    (Vfn : ℕ → Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)
    (k : ℕ) :
    kalmanMPCReceding Θ H YbarRef initFn Wfn Vfn (k + 1) =
      Θ.eval (kalmanMPCReceding Θ H YbarRef initFn Wfn Vfn k)
        ((kalmanMPCHorizonFast (H := H) Θ YbarRef
          (initFn k (kalmanMPCReceding Θ H YbarRef initFn Wfn Vfn k))
          (Wfn k) (Vfn k)).2 ⟨1, Nat.succ_lt_succ (NeZero.pos H)⟩) := by rfl

/-- **Steady-state fixed-point preservation of `kalmanMPCHorizonFast`**:
for `[NeZero N]`, if `(Xref, Uref)` is a steady state of `Θ` (`Θ.IsSteadyState Xref Uref`), every
particle is initialized at `packVirtualState Xref Uref 0`, and all process and observation noise
realizations vanish (`Wseq = 0`, `Vseq = 0`), then `kalmanMPCHorizonFast` preserves the steady state
across the entire horizon and outputs the reference control trajectory `fun _ ↦ Uref`. -/
theorem kalmanMPCHorizon_steadyState_fixedPoint {N n l m H : ℕ} [NeZero N]
    {Θ : SpatiotemporalConvNet n l m}
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref) :
    kalmanMPCHorizonFast Θ (packVirtualObs Xref Uref)
        (fun _ : Fin N ↦ packVirtualState Xref Uref 0)
        (0 : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
        (0 : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ) =
      (fun _ : Fin (H + 1) ↦ packVirtualState Xref Uref 0,
        fun _ : Fin (H + 1) ↦ Uref) := by
  let xstar : Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ := packVirtualState Xref Uref 0
  have hpred_star : enksPredictMember Θ xstar 0 = xstar := by
    rw [enksPredictMember_def]
    dsimp only [xstar]
    rw [virtualDynamicsMap_add_noise, hss.eval_eq, add_zero]
  have hobs_star : virtualObsMatrix n l * xstar + 0 = packVirtualObs Xref Uref := by
    simp [xstar, packVirtualObs_def]
  have hrec : ∀ {s : ℕ} (hs : s ≤ H),
      kalmanMPCHorizonFastLoop Θ (packVirtualObs Xref Uref)
        (fun _ : Fin N ↦ xstar) 0 0 hs = fun _ _ ↦ xstar := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      simp only [kalmanMPCHorizonFastLoop, enksStepFast]
      rw [ih (Nat.le_of_succ_le hs)]
      funext i t
      have hconcat : ∀ (q : Fin (s + 2)),
          concatVirtualTrajectory (fun _ : Fin (s + 1) ↦ xstar)
            (enksPredictMember Θ xstar 0) q = xstar := by
        intro q
        rw [hpred_star]
        refine Fin.lastCases ?_ (fun r ↦ ?_) q <;> simp
      simp only [Pi.zero_apply, hconcat, hobs_star, enksUpdateSample_def,
        sub_self, Matrix.mul_zero, add_zero]
  simp only [kalmanMPCHorizonFast]
  rw [hrec (le_refl H)]
  dsimp only
  ext1
  · funext t; exact ensembleMean_const xstar
  · funext t
    rw [ensembleMean_const xstar]
    exact virtualControlOf_packVirtualState Xref Uref 0

/-- **Closed-loop steady-state fixed-point preservation of `kalmanMPCReceding`**:
for `[NeZero N]` and `[NeZero H]`, if `(Xref, Uref)` is a steady state of `Θ`, the initial
ensemble mean has state block `Xref`, every outer step initializes every particle at
`packVirtualState Xref Uref 0` when at `Xref`, and all process and observation noise realizations
vanish, then `kalmanMPCReceding` remains at `Xref` for every outer step `k : ℕ`. -/
theorem kalmanMPCReceding_steadyState_fixedPoint {N n l m : ℕ} [NeZero N]
    {Θ : SpatiotemporalConvNet n l m} (H : ℕ) [NeZero H]
    {Xref : Matrix (Fin n) (Fin m) ℝ} {Uref : Matrix (Fin l) (Fin m) ℝ}
    (hss : Θ.IsSteadyState Xref Uref)
    {initFn : ℕ → Matrix (Fin n) (Fin m) ℝ →
      Fin N → Matrix ((Fin n ⊕ Fin l) ⊕ Fin l) (Fin m) ℝ}
    (hinit0 : virtualStateOf (ensembleMean (initFn 0 0)) = Xref)
    (hinit : ∀ k, initFn k Xref = fun _ ↦ packVirtualState Xref Uref 0) (k : ℕ) :
    kalmanMPCReceding Θ H (packVirtualObs Xref Uref) initFn 0 0 k = Xref := by
  induction k with
  | zero => simpa using hinit0
  | succ k ih =>
    rw [kalmanMPCReceding_succ, ih, hinit k]
    change Θ.eval Xref
      ((kalmanMPCHorizonFast (H := H) Θ (packVirtualObs Xref Uref)
        (fun _ : Fin N ↦ packVirtualState Xref Uref 0)
        (0 : Fin H → Fin N → Matrix (Fin l) (Fin m) ℝ)
        (0 : Fin H → Fin N → Matrix (Fin n ⊕ Fin l) (Fin m) ℝ)).2
        ⟨1, Nat.succ_lt_succ (NeZero.pos H)⟩) = Xref
    rw [kalmanMPCHorizon_steadyState_fixedPoint hss]
    exact hss.eval_eq

end KalmanMPCAlgorithm

end Papers.arxiv_2410_09663
