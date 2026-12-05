module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.GeneralConsistency
public import Papers.arxiv_2402_05708.GroupExamples
public import Papers.arxiv_2402_05708.InformationOrthog
public import Papers.arxiv_2402_05708.MatchedPairsConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Normal Matched Pairs Under Arbitrary Random-Effects Mixing

This module formalizes the normal matched-pairs model under arbitrary mixing and misspecified
nuisance random effects, the closed-form maximum likelihood estimator and its finite-sample
variance, and the Bartlett second-identity exception from Heather Battey and Nancy Reid,
*"On the role of parametrization in models with a misspecified nuisance component"*
(`arXiv:2402.05708`), all proved under standard Lean axioms.

## Main declarations

- `normalLocation_isTransformationModel`, `normalPair_isPsiSymmetricParam`,
  `normalPair_cond_isAntisymmetricScore`: additive transformation-model equivariance,
  `ψ`-symmetric parametrization, and conditional score antisymmetry for normal matched pairs.
- `normalJointDensity_standardized`, `normalJointDensity_standardized_unit`,
  `normalConditionalLik_factorization`, `normalConditionalLik_factorization_unit`: standardized
  joint Gaussian density and conditional likelihood separation isolating
  `exp((-γ² + γ(y₁ + y₀)) / v)`.
- `normalGammaFactor_integrable`, `normalGammaFactor_integral_pos`, `normalMarginalLik_eq`,
  `normalMarginalLogLik_eq`, `normalMarginalLogLik_deriv_psi`,
  `normalMarginalLogLik_deriv_psi_unit`, `normalMarginalLogLik_isAntisymmetricScore`,
  `normalMarginalLogLik_hasParameterCut`, `normalMarginalLogLik_isGlobalMOrthogonal`: automatic
  integrability and positivity of the `γ`-factor under every assumed probability measure,
  marginal log-likelihood separation, linear `ψ`-score, antisymmetry, and global parameter cut.
- `normalExpectedScorePsi_eq`, `exNormalMP_consistent_direct`, `exNormalMP_consistent`: exact
  expected `ψ`-score under arbitrary true mixing `ν_true` and consistency `ψ₀ = ψStar` both
  directly and via `propConsistencyPairs_real`.
- `normalPairsMLE`, `normalPairsMLE_def`, `normalPairsMLE_apply`, `normalPairsMLE_one`,
  `normalSampleLogLik_deriv_psi`, `normalSampleLogLik_quadratic_decomp`,
  `normalSampleLogLik_isMaxOn_iff`: closed-form sample MLE `(S₁ - S₀) / (2n)` and unique global
  maximization independent of `ν_assumed` and unknown variance `v ≠ 0`.
- `normalPairSampleMeasure`, `normalPairSampleMeasure_def`, `normalY₁`, `normalY₁_def`,
  `normalY₁_apply`, `normalY₀`, `normalY₀_def`, `normalY₀_apply`,
  `normalPairSampleMeasure_map_eq`, `variance_normalY₁`, `variance_normalY₀`,
  `covariance_normalY₁_normalY₀`, `variance_fst_marginalPairMeasure_normal`,
  `variance_snd_marginalPairMeasure_normal`, `covariance_marginalPairMeasure_normal`: single-pair
  probability model, pushforward equivalence with `marginalPairMeasure`, and single-pair moments.
- `normalSampleMLE`, `normalSampleMLE_def`, `normalSampleMLE_apply`,
  `normalSampleMLE_eq_normalPairsMLE`, `variance_normalSampleMLE`,
  `normalSampleMLE_variance_ne_two_div_n`, `normalSampleMLE_variance_counterexample`: exact
  `n`-pair MLE variance `1 / (2n)` and witness refuting `2 / n`.
- `normalMarginalLogLik_secondDeriv_psi`, `normalFisherInfoPsi_eq`, `normalOuterScorePsi_eq`,
  `normalBartlettSecondIdentity_psi`, `normalBartlettSecondIdentity_unit`,
  `normalSandwichBlock_eq_inv_info`: Bartlett second-identity exception `-i_{ψψ} + q_{ψψ} = 0`
  and sandwich variance collapse `(i⁻¹ q i⁻¹)_{ψψ} = i_{ψψ}⁻¹`.
- `normalUnknownVarLogLik`, `normalUnknownVarLogLik_def`, `normalUnknownVarLogLik_apply`,
  `normalUnknownVarLogLik_eq`, `normalUnknownVarLogLik_deriv_psi`,
  `normalUnknownVar_isAntisymmetricScore`, `normalUnknownVar_not_hasParameterCut`,
  `normalUnknownVar_expectedScorePsi_eq`, `normalUnknownVar_expectedCrossDeriv_eq`,
  `normalUnknownVar_isLocalMOrthogonalPsi`, `exNormalMP_unknownVariance_consistent`,
  `normalUnknownVar_scoreLimit_witness`: unknown-variance nuisance model
  `(v, lam_γ) ∈ (0, ∞) ×ˢ Λ_γ`, parameter-cut failure, local `m`-orthogonality `ψ^* ⊥_m Λ`,
  consistency, and misspecified score-limit witness.

## Source correspondence

- `main.tex:461-482`: conditional likelihood
  factorization, marginal log-likelihood separation, antisymmetric score, consistency, and
  unknown-variance nuisance extension (`main.tex:463`).
- `main.tex:484-486` (Remark following `\label{exNormalMP}`): parameter cut, closed-form MLE
  `(Y₁ - Y₀) / 2` and `(S₁ - S₀) / (2n)`, single-pair moments `1 + Var_f(γ)` and `Var_f(γ)`,
  and `n`-pair MLE variance.
- `main.tex:597`, `607-611` (§3.1 discussion): Bartlett second-identity exception and sandwich
  variance reduction in the normal matched-pairs model.

## Source notes

1. In the remark at `main.tex:485` (`arXiv:2402.05708`), from `Var(Y₁) = Var(Y₀) = 1 + Var_f(γ)`
   and `Cov(Y₁, Y₀) = Var_f(γ)` for `n` independent pairs with `ψ_hat = (S₁ - S₀) / (2n)`, the
   text writes `Var(ψ_hat) = 2 / n`. Because `Var(Y_{i1} - Y_{i0}) = 2`, summing over `n`
   independent pairs gives `Var(S₁ - S₀) = 2n` and dividing by `(2n)² = 4n²` gives
   `Var(ψ_hat) = 1 / (2n) ≠ 2/n`; see `variance_normalSampleMLE`,
   `normalSampleMLE_variance_ne_two_div_n`, and `normalSampleMLE_variance_counterexample`.
2. In `main.tex:463`, when the variance `v > 0` is treated as an unknown
   nuisance parameter alongside `lam_γ`, the `ψ`-score `(y₁ - y₀ - 2ψ) / v` still separates from
   `lam_γ` and remains antisymmetric, but depends on `v`, so the parameter cut fails and
   `𝔼[∇²_{ψλ} ℓ]` vanishes iff `ψ = ψ^*` (`normalUnknownVar_not_hasParameterCut`,
   `normalUnknownVar_expectedCrossDeriv_eq`); nonetheless, local `m`-orthogonality at `ψ^*` and
   consistency `ψ₀ = ψStar` hold unconditionally (`normalUnknownVar_isLocalMOrthogonalPsi`,
   `exNormalMP_unknownVariance_consistent`).
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Matrix

public section

section ConditionalFactorization

/-- The Gaussian family `γ ↦ gaussianReal γ v` is an additive transformation model under
`Multiplicative ℝ`. -/
theorem normalLocation_isTransformationModel (v : ℝ≥0) :
    IsTransformationModel (Multiplicative ℝ) (fun γ : ℝ ↦ gaussianReal γ v) := by
  rw [isTransformationModel_iff]
  intro g γ
  change (gaussianReal γ v).map (Multiplicative.toAdd g + ·) =
    gaussianReal (Multiplicative.toAdd g + γ) v
  rw [gaussianReal_map_const_add, add_comm]

/-- The conditional pair densities `gaussianPDFReal (γ + ψ) v y₁` and
`gaussianPDFReal (γ - ψ) v y₀` form a `ψ`-symmetric parametrization under `gLoc`. -/
theorem normalPair_isPsiSymmetricParam (v : ℝ≥0) :
    IsPsiSymmetricParam gLoc (fun γ y₁ ↦ gaussianPDFReal γ v y₁)
      (fun γ y₀ ↦ gaussianPDFReal γ v y₀) (fun γ u ↦ gaussianPDFReal γ v u)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
  rw [isPsiSymmetricParam_iff]
  refine ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ mul_one 1, ?_, ?_⟩ <;>
    (intro ψ γ y; simp only [gLoc_smul, gLoc_inv_smul, gaussianPDFReal_def, mul_one]
     congr 2; ring)

private lemma differentiableAt_gaussianPDFReal (γ : ℝ) (v : ℝ≥0) (u : ℝ) :
    DifferentiableAt ℝ (gaussianPDFReal γ v) u := by
  rw [gaussianPDFReal_def]
  exact (Real.differentiable_exp.differentiableAt.comp u
    ((((differentiableAt_id.sub_const γ).pow 2).neg).div_const (2 * (v : ℝ)))).const_mul _

/-- Conditional score antisymmetry for normal matched pairs with variance `v ≠ 0`. -/
theorem normalPair_cond_isAntisymmetricScore {v : ℝ≥0} (hv : v ≠ 0) :
    IsAntisymmetricScore gLoc (logLikDeriv gLoc
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)) := by
  exact exLocScale_location (normalPair_isPsiSymmetricParam v)
    (fun γ u ↦ gaussianPDFReal_pos γ v u hv) (fun γ u ↦ differentiableAt_gaussianPDFReal γ v u)

/-- Standardized joint Gaussian conditional density for general variance `v ≠ 0` in terms of
`u₁ = y₁ - ψ` and `u₀ = y₀ + ψ`. -/
theorem normalJointDensity_standardized {v : ℝ≥0} (hv : v ≠ 0) (ψ γ y₁ y₀ : ℝ) :
    let u₁ := y₁ - ψ
    let u₀ := y₀ + ψ
    gaussianPDFReal (γ + ψ) v y₁ * gaussianPDFReal (γ - ψ) v y₀ =
      (2 * Real.pi * (v : ℝ))⁻¹ *
        Real.exp (-((u₁ - γ) ^ 2 + (u₀ - γ) ^ 2) / (2 * (v : ℝ))) := by
  intro u₁ u₀
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hpi_nn : 0 ≤ 2 * Real.pi * (v : ℝ) := mul_nonneg (by positivity) v.coe_nonneg
  simp only [gaussianPDFReal_def]
  have hsqrt : (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹ =
      (2 * Real.pi * (v : ℝ))⁻¹ := by rw [← mul_inv, ← sq, Real.sq_sqrt hpi_nn]
  rw [mul_mul_mul_comm, hsqrt, ← Real.exp_add]
  congr 2; dsimp [u₁, u₀]; field_simp; ring

/-- Unit-variance standardized joint Gaussian conditional density in terms of `u₁ = y₁ - ψ` and
`u₀ = y₀ + ψ`. -/
theorem normalJointDensity_standardized_unit (ψ γ y₁ y₀ : ℝ) :
    let u₁ := y₁ - ψ
    let u₀ := y₀ + ψ
    gaussianPDFReal (γ + ψ) 1 y₁ * gaussianPDFReal (γ - ψ) 1 y₀ =
      (2 * Real.pi)⁻¹ * Real.exp (-((u₁ - γ) ^ 2 + (u₀ - γ) ^ 2) / 2) := by
  simpa using normalJointDensity_standardized (v := 1) one_ne_zero ψ γ y₁ y₀

/-- Exact conditional likelihood factorization separating the `ψ`-dependent factor from the
`ψ`-free random-effect factor `exp((-γ² + γ(y₁ + y₀)) / v)`. -/
theorem normalConditionalLik_factorization {v : ℝ≥0} (hv : v ≠ 0) (ψ γ y₁ y₀ : ℝ) :
    gaussianPDFReal (γ + ψ) v y₁ * gaussianPDFReal (γ - ψ) v y₀ =
      (2 * Real.pi * (v : ℝ))⁻¹ * Real.exp (-((y₁ - ψ) ^ 2 + (y₀ + ψ) ^ 2) / (2 * (v : ℝ))) *
        Real.exp ((-γ ^ 2 + γ * (y₁ + y₀)) / (v : ℝ)) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [normalJointDensity_standardized hv ψ γ y₁ y₀, mul_assoc _ (Real.exp _) (Real.exp _),
    ← Real.exp_add]
  congr 2; field_simp; ring

/-- Unit-variance conditional likelihood factorization isolating `exp(-γ² + γ(y₁ + y₀))`. -/
theorem normalConditionalLik_factorization_unit (ψ γ y₁ y₀ : ℝ) :
    gaussianPDFReal (γ + ψ) 1 y₁ * gaussianPDFReal (γ - ψ) 1 y₀ =
      (2 * Real.pi)⁻¹ * Real.exp (-((y₁ - ψ) ^ 2 + (y₀ + ψ) ^ 2) / 2) *
        Real.exp (-γ ^ 2 + γ * (y₁ + y₀)) := by
  simpa using normalConditionalLik_factorization (v := 1) one_ne_zero ψ γ y₁ y₀

end ConditionalFactorization

section MarginalSeparationAndConsistency

/-- For any finite measure `μ` on `ℝ` and `v ≠ 0`, `γ ↦ exp((-γ² + γ s) / v)` is automatically
integrable because it is continuous and globally bounded by `exp(s² / (4v))`. -/
theorem normalGammaFactor_integrable {v : ℝ≥0} (hv : v ≠ 0) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (s : ℝ) :
    Integrable (fun γ : ℝ ↦ Real.exp ((-γ ^ 2 + γ * s) / (v : ℝ))) μ := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcont : Continuous (fun γ : ℝ ↦ Real.exp ((-γ ^ 2 + γ * s) / (v : ℝ))) := by fun_prop
  refine (integrable_const (Real.exp (s ^ 2 / (4 * (v : ℝ))))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp,
    div_le_div_iff₀ hv_pos (by positivity)]
  have hsq : 0 ≤ (2 * γ - s) ^ 2 * (v : ℝ) := by positivity
  nlinarith

/-- For any probability measure `μ` on `ℝ` and `v ≠ 0`, the integrated nuisance factor
`∫ γ, exp((-γ² + γ s) / v) ∂μ` is strictly positive. -/
theorem normalGammaFactor_integral_pos {v : ℝ≥0} (hv : v ≠ 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (s : ℝ) :
    0 < ∫ γ : ℝ, Real.exp ((-γ ^ 2 + γ * s) / (v : ℝ)) ∂μ := by
  have hsupp : Function.support (fun γ : ℝ ↦ Real.exp ((-γ ^ 2 + γ * s) / (v : ℝ))) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
  exact (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (normalGammaFactor_integrable hv μ s)).mpr
    (by rw [hsupp]; exact Measure.measure_univ_pos.mpr (NeZero.ne μ))

/-- Factored form of the assumed marginal pair likelihood under any family `ν_assumed`. -/
theorem normalMarginalLik_eq {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) (ψ : ℝ) (lam : F) (y₁ y₀ : ℝ) :
    assumedMarginalLik gLoc ν_assumed
        (fun γ u₁ ↦ gaussianPDFReal γ v u₁) (fun γ u₀ ↦ gaussianPDFReal γ v u₀) ψ lam y₁ y₀ =
      (2 * Real.pi * (v : ℝ))⁻¹ * Real.exp (-((y₁ - ψ) ^ 2 + (y₀ + ψ) ^ 2) / (2 * (v : ℝ))) *
        ∫ γ, Real.exp ((-γ ^ 2 + γ * (y₁ + y₀)) / (v : ℝ)) ∂(ν_assumed lam) := by
  rw [assumedMarginalLik_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
  dsimp only; simp only [gLoc_smul, gLoc_inv_smul]
  rw [show ψ + γ = γ + ψ by ring, show -ψ + γ = γ - ψ by ring]
  exact normalConditionalLik_factorization hv ψ γ y₁ y₀

/-- Additive separation of the assumed marginal log-likelihood into a normalizing constant, a
nuisance-free quadratic in `ψ`, and a `ψ`-free nuisance log-integral. -/
theorem normalMarginalLogLik_eq {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : ℝ × ℝ) :
    assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ lam y =
      -Real.log (2 * Real.pi * (v : ℝ)) - ((y.1 - ψ) ^ 2 + (y.2 + ψ) ^ 2) / (2 * (v : ℝ)) +
        Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * (y.1 + y.2)) / (v : ℝ)) ∂(ν_assumed lam)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpi_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have hint_pos := normalGammaFactor_integral_pos hv (ν_assumed lam) (y.1 + y.2)
  rw [assumedMarginalLogLik_apply, normalMarginalLik_eq hv ν_assumed ψ lam y.1 y.2,
    Real.log_mul (mul_pos (inv_pos.mpr hpi_pos) (Real.exp_pos _)).ne' hint_pos.ne',
    Real.log_mul (inv_pos.mpr hpi_pos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

private lemma hasDerivAt_normalMarginalLogLik_psi {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : ℝ × ℝ) :
    HasDerivAt (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam y)
      ((y.1 - y.2 - 2 * ψ) / (v : ℝ)) ψ := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp_rw [normalMarginalLogLik_eq hv ν_assumed _ lam y]
  have hd1 : HasDerivAt (fun ψ' : ℝ ↦ (y.1 - ψ') ^ 2) (2 * (y.1 - ψ) * (-1)) ψ :=
    (((hasDerivAt_const ψ y.1).sub (hasDerivAt_id ψ)).fun_pow 2).congr_deriv (by dsimp; ring)
  have hd2 : HasDerivAt (fun ψ' : ℝ ↦ (y.2 + ψ') ^ 2) (2 * (y.2 + ψ) * 1) ψ :=
    (((hasDerivAt_const ψ y.2).add (hasDerivAt_id ψ)).fun_pow 2).congr_deriv (by dsimp; ring)
  refine (((hasDerivAt_const ψ _).sub ((hd1.add hd2).div_const (2 * (v : ℝ)))).add
    (hasDerivAt_const ψ _)).congr_deriv ?_
  field_simp; ring

/-- Exact `ψ`-score of the assumed marginal log-likelihood, free of `lam` and `ν_assumed`. -/
theorem normalMarginalLogLik_deriv_psi {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : ℝ × ℝ) :
    deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam y) ψ =
      (y.1 - y.2 - 2 * ψ) / (v : ℝ) := by
  exact (hasDerivAt_normalMarginalLogLik_psi hv ν_assumed ψ lam y).deriv

/-- Unit-variance `ψ`-score identity in observed and standardized coordinates. -/
theorem normalMarginalLogLik_deriv_psi_unit {F : Type*}
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y₁ y₀ : ℝ) :
    let u₁ := y₁ - ψ
    let u₀ := y₀ + ψ
    deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ z₁ ↦ gaussianPDFReal γ 1 z₁) (fun γ z₀ ↦ gaussianPDFReal γ 1 z₀)
        ψ' lam (y₁, y₀)) ψ = y₁ - y₀ - 2 * ψ ∧
      y₁ - y₀ - 2 * ψ = u₁ - u₀ := by
  intro u₁ u₀
  have h := normalMarginalLogLik_deriv_psi (v := 1) one_ne_zero ν_assumed ψ lam (y₁, y₀)
  simp only [NNReal.coe_one, div_one] at h
  exact ⟨h, by dsimp [u₁, u₀]; ring⟩

/-- Marginal score antisymmetry in standardized coordinates for any assumed random-effects
model. -/
theorem normalMarginalLogLik_isAntisymmetricScore {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)] :
    IsAntisymmetricScore gLoc (fun ψ (lam : F) y₁ y₀ ↦ deriv (fun ψ' ↦
      assumedMarginalLogLik gLoc ν_assumed
        (fun γ z₁ ↦ gaussianPDFReal γ v z₁) (fun γ z₀ ↦ gaussianPDFReal γ v z₀)
        ψ' lam (y₁, y₀)) ψ) := by
  rw [isAntisymmetricScore_iff]
  intro ψ lam u₁ u₀
  rw [normalMarginalLogLik_deriv_psi hv ν_assumed ψ lam (gLoc ψ • u₁, (gLoc ψ)⁻¹ • u₀),
    normalMarginalLogLik_deriv_psi hv ν_assumed ψ lam (gLoc ψ • u₀, (gLoc ψ)⁻¹ • u₁)]
  simp only [gLoc_smul, gLoc_inv_smul]; ring

private lemma fderiv_normalMarginalLogLik_psi {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : ℝ × ℝ) :
    fderiv ℝ (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam y) ψ =
      ((y.1 - y.2 - 2 * ψ) / (v : ℝ)) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [(hasDerivAt_normalMarginalLogLik_psi hv ν_assumed ψ lam y).hasFDerivAt.fderiv]
  ext; simp [smul_eq_mul, mul_comm]

/-- Global parameter cut between `ψ` and `lam` on `Set.univ ×ˢ Set.univ`. -/
theorem normalMarginalLogLik_hasParameterCut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_assumed : F → Measure ℝ)
    [∀ lam, IsProbabilityMeasure (ν_assumed lam)] :
    HasParameterCut (assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
      Set.univ Set.univ := by
  rw [hasParameterCut_iff]
  intro ψ _ lam _ y
  simp_rw [fderiv_normalMarginalLogLik_psi hv ν_assumed ψ _ y]
  exact fderiv_const_apply _

/-- Global parameter `m`-orthogonality `Ψ ⊥_m Λ` on `ℝ × F` under any measure `μ`. -/
theorem normalMarginalLogLik_isGlobalMOrthogonal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : ℝ≥0} (hv : v ≠ 0) (μ : Measure (ℝ × ℝ))
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)] :
    IsGlobalMOrthogonal μ (assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
      Set.univ Set.univ := by
  exact hasParameterCut_isGlobalMOrthogonal (normalMarginalLogLik_hasParameterCut hv ν_assumed)

private lemma measurable_normalJointProd (v : ℝ≥0) (ψStar : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      gaussianPDFReal (q.2 + ψStar) v q.1.1 * gaussianPDFReal (q.2 - ψStar) v q.1.2) :=
  (measurable_uncurry_gaussianPDFReal.comp
    ((measurable_snd.add_const ψStar).prodMk (measurable_const.prodMk measurable_fst.fst))).mul
    (measurable_uncurry_gaussianPDFReal.comp
      ((measurable_snd.sub_const ψStar).prodMk (measurable_const.prodMk measurable_fst.snd)))

private lemma gaussianReal_prod_shift_eq {v : ℝ≥0} (hv : v ≠ 0) (m₁ m₀ : ℝ) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun z : ℝ × ℝ ↦ (m₁ + z.1, m₀ + z.2)) =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal m₁ v p.1 * gaussianPDFReal m₀ v p.2)) := by
  have hmap : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (Prod.map (m₁ + ·) (m₀ + ·)) =
      (gaussianReal m₁ v).prod (gaussianReal m₀ v) := by
    rw [← Measure.map_prod_map _ _ (measurable_const_add m₁) (measurable_const_add m₀),
      gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
  refine hmap.trans ?_
  rw [gaussianReal_of_var_ne_zero m₁ hv, gaussianReal_of_var_ne_zero m₀ hv,
    prod_withDensity (measurable_gaussianPDF m₁ v) (measurable_gaussianPDF m₀ v)]
  congr 1; ext p
  rw [gaussianPDF_def, gaussianPDF_def, ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₁ v p.1)]

private lemma cond_integral_diff_func {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun z : ℝ × ℝ ↦ g (z.1 - z.2))
      ((gaussianReal 0 v).prod (gaussianReal 0 v))) (ψStar γ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ g (p.1 - p.2 - 2 * ψStar) *
        (gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2))
      (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, g (p.1 - p.2 - 2 * ψStar) *
          (gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2)
          ∂(volume.prod volume) =
        ∫ z : ℝ × ℝ, g (z.1 - z.2) ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  set μZ := (gaussianReal 0 v).prod (gaussianReal 0 v)
  set T : ℝ × ℝ → ℝ × ℝ := fun z ↦ (γ + ψStar + z.1, γ - ψStar + z.2)
  have hT_meas : Measurable T :=
    (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
  have hφ_meas : Measurable (fun p : ℝ × ℝ ↦ g (p.1 - p.2 - 2 * ψStar)) :=
    hg_meas.comp ((measurable_fst.sub measurable_snd).sub_const (2 * ψStar))
  have hcomp : ∀ z : ℝ × ℝ, g ((T z).1 - (T z).2 - 2 * ψStar) = g (z.1 - z.2) :=
    fun z ↦ congrArg g (by dsimp [T]; ring)
  have hmap_eq := gaussianReal_prod_shift_eq hv (γ + ψStar) (γ - ψStar)
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2)) :=
    ((measurable_gaussianPDFReal (γ + ψStar) v).comp measurable_fst |>.mul
      ((measurable_gaussianPDFReal (γ - ψStar) v).comp measurable_snd)).ennreal_ofReal
  have hint_wd : Integrable (fun p : ℝ × ℝ ↦ g (p.1 - p.2 - 2 * ψStar)) (μZ.map T) := by
    rw [integrable_map_measure hφ_meas.aestronglyMeasurable hT_meas.aemeasurable]
    exact hg_int.congr (Filter.Eventually.of_forall fun z ↦ (hcomp z).symm)
  rw [hmap_eq, integrable_withDensity_iff hw_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_wd
  refine ⟨hint_wd.congr (Filter.Eventually.of_forall fun p ↦ ?_), ?_⟩
  · dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _))]
  · have h1 := integral_map hT_meas.aemeasurable hφ_meas.aestronglyMeasurable (μ := μZ)
    simp_rw [hcomp] at h1
    rw [← h1, hmap_eq, integral_withDensity_eq_integral_toReal_smul hw_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)), smul_eq_mul, mul_comm]

private lemma joint_integrable_diff_func {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ)
    [IsProbabilityMeasure ν_true] {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun z : ℝ × ℝ ↦ g (z.1 - z.2))
      ((gaussianReal 0 v).prod (gaussianReal 0 v))) (ψStar : ℝ) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1 - q.1.2 - 2 * ψStar) *
        (gaussianPDFReal (q.2 + ψStar) v q.1.1 * gaussianPDFReal (q.2 - ψStar) v q.1.2))
      ((volume.prod volume).prod ν_true) := by
  have hmeas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1 - q.1.2 - 2 * ψStar) *
      (gaussianPDFReal (q.2 + ψStar) v q.1.1 * gaussianPDFReal (q.2 - ψStar) v q.1.2))
      ((volume.prod volume).prod ν_true) :=
    ((hg_meas.comp ((measurable_fst.fst.sub measurable_fst.snd).sub_const (2 * ψStar))).mul
      (measurable_normalJointProd v ψStar)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨Filter.Eventually.of_forall fun γ ↦
    (cond_integral_diff_func hv hg_meas hg_int ψStar γ).1, ?_⟩
  have hnorm_eq : ∀ γ : ℝ,
      ∫ p : ℝ × ℝ, ‖g (p.1 - p.2 - 2 * ψStar) *
          (gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2)‖
        ∂(volume.prod volume) =
      ∫ z : ℝ × ℝ, |g (z.1 - z.2)| ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
    intro γ
    have habs_meas : Measurable (fun x ↦ |g x|) := continuous_abs.measurable.comp hg_meas
    have habs_int : Integrable (fun z : ℝ × ℝ ↦ |g (z.1 - z.2)|)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
      hg_int.norm.congr (Filter.Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans
      (cond_integral_diff_func hv habs_meas habs_int ψStar γ).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
      (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
  simp_rw [hnorm_eq]
  exact integrable_const _

private lemma marginalPairMeasure_eq_map_shift {v : ℝ≥0} (hv : v ≠ 0) (ν_γ : Measure ℝ)
    [IsProbabilityMeasure ν_γ] (ψStar : ℝ) :
    marginalPairMeasure ν_γ (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
        (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar =
      (ν_γ.prod ((gaussianReal 0 v).prod (gaussianReal 0 v))).map
        (fun ω : ℝ × ℝ × ℝ ↦ (ω.1 + ψStar + ω.2.1, ω.1 - ψStar + ω.2.2)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1 + ψStar + ω.2.1, ω.1 - ψStar + ω.2.2)
  have hΦ_meas : Measurable Φ :=
    ((measurable_fst.add_const ψStar).add measurable_snd.fst).prodMk
      ((measurable_fst.sub_const ψStar).add measurable_snd.snd)
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hs.preimage hΦ_meas),
    marginalPairMeasure_def, withDensity_apply _ hs]
  have hslice : ∀ γ : ℝ,
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) (Prod.mk γ ⁻¹' (Φ ⁻¹' s)) =
        ∫⁻ p in s, ENNReal.ofReal
          (gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2)
          ∂(volume.prod volume) := fun γ ↦ by
    have hT_meas : Measurable (fun z : ℝ × ℝ ↦ (γ + ψStar + z.1, γ - ψStar + z.2)) :=
      (measurable_const.add measurable_fst).prodMk (measurable_const.add measurable_snd)
    change ((gaussianReal 0 v).prod (gaussianReal 0 v))
      ((fun z : ℝ × ℝ ↦ (γ + ψStar + z.1, γ - ψStar + z.2)) ⁻¹' s) = _
    rw [← Measure.map_apply hT_meas hs,
      gaussianReal_prod_shift_eq hv (γ + ψStar) (γ - ψStar), withDensity_apply _ hs]
  simp_rw [hslice]
  rw [lintegral_lintegral_swap
    (((measurable_normalJointProd v ψStar).comp measurable_swap).ennreal_ofReal.aemeasurable)]
  refine setLIntegral_congr_fun hs fun p _ ↦ ?_
  rw [marginalPairDensity_def, ofReal_integral_eq_lintegral_ofReal]
  · have hcont : Continuous (fun γ : ℝ ↦
        gaussianPDFReal (γ + ψStar) v p.1 * gaussianPDFReal (γ - ψStar) v p.2) := by
      simp only [gaussianPDFReal_def]; fun_prop
    refine (integrable_const (2 * Real.pi * (v : ℝ))⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun γ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (gaussianPDFReal_nonneg _ _ _)), normalJointDensity_standardized hv ψStar γ p.1 p.2]
    have hexp : Real.exp (-((p.1 - ψStar - γ) ^ 2 + (p.2 + ψStar - γ) ^ 2) / (2 * (v : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hexp
  · exact Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private lemma marginal_integral_diff_func {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ)
    [IsProbabilityMeasure ν_true] {g : ℝ → ℝ} (hg_meas : Measurable g) (ψStar : ℝ) :
    ∫ p : ℝ × ℝ, g (p.1 - p.2 - 2 * ψStar)
      ∂(marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
        (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar) =
      ∫ z : ℝ × ℝ, g (z.1 - z.2) ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1 + ψStar + ω.2.1, ω.1 - ψStar + ω.2.2)
  have hΦ : Measurable Φ :=
    ((measurable_fst.add_const ψStar).add measurable_snd.fst).prodMk
      ((measurable_fst.sub_const ψStar).add measurable_snd.snd)
  have hψ : Measurable (fun p : ℝ × ℝ ↦ g (p.1 - p.2 - 2 * ψStar)) :=
    hg_meas.comp ((measurable_fst.sub measurable_snd).sub_const (2 * ψStar))
  rw [marginalPairMeasure_eq_map_shift hv ν_true ψStar,
    integral_map hΦ.aemeasurable hψ.aestronglyMeasurable]
  have hsimp : (fun ω : ℝ × ℝ × ℝ ↦ g ((Φ ω).1 - (Φ ω).2 - 2 * ψStar)) =
      fun ω ↦ g (ω.2.1 - ω.2.2) := funext fun ω ↦ congrArg g (by dsimp [Φ]; ring)
  have hg_sub : Measurable (fun z : ℝ × ℝ ↦ g (z.1 - z.2)) :=
    hg_meas.comp (measurable_fst.sub measurable_snd)
  have hmp := (measurePreserving_snd (μ := ν_true)
    (ν := (gaussianReal 0 v).prod (gaussianReal 0 v))).map_eq
  rw [hsimp, ← integral_map measurable_snd.aemeasurable hg_sub.aestronglyMeasurable, hmp]

private lemma memLp_sub_gaussian_prod (v : ℝ≥0) :
    MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
  ((memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 v)).sub
    ((memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 v))

private lemma integral_sub_gaussian_prod (v : ℝ≥0) :
    ∫ z : ℝ × ℝ, (z.1 - z.2) ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) = 0 := by
  set μ := gaussianReal 0 v
  have hid : Measurable (fun x : ℝ ↦ x) := measurable_id
  have h1 : Integrable (fun z : ℝ × ℝ ↦ z.1) (μ.prod μ) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).comp_fst μ
  have h2 : Integrable (fun z : ℝ × ℝ ↦ z.2) (μ.prod μ) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).comp_snd μ
  have i1 : ∫ z : ℝ × ℝ, z.1 ∂(μ.prod μ) = ∫ x : ℝ, x ∂μ := by
    rw [← integral_map measurable_fst.aemeasurable hid.aestronglyMeasurable,
      (measurePreserving_fst (μ := μ) (ν := μ)).map_eq]
  have i2 : ∫ z : ℝ × ℝ, z.2 ∂(μ.prod μ) = ∫ x : ℝ, x ∂μ := by
    rw [← integral_map measurable_snd.aemeasurable hid.aestronglyMeasurable,
      (measurePreserving_snd (μ := μ) (ν := μ)).map_eq]
  rw [integral_sub h1 h2, i1, i2, sub_self]

/-- Exact expected `ψ`-score `((2(ψStar - ψ)) / v) • 1` at any `(ψ, lam)` under any true
random-effects probability measure `ν_true` and any assumed family `ν_assumed`. -/
theorem normalExpectedScorePsi_eq {F : Type*}
    {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ ψStar : ℝ) (lam : F) :
    expectedScorePsi
      (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') v y₁)
        (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v y₀) ψStar)
      (assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
      ψ lam = ((2 * (ψStar - ψ)) / (v : ℝ)) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [expectedScorePsi_def]
  simp_rw [fderiv_normalMarginalLogLik_psi hv ν_assumed ψ lam]
  rw [integral_smul_const]
  congr 1
  have hg_eq : ∀ p : ℝ × ℝ, (p.1 - p.2 - 2 * ψ) / (v : ℝ) =
      ((p.1 - p.2 - 2 * ψStar) + 2 * (ψStar - ψ)) / (v : ℝ) := fun _ ↦ by ring
  simp_rw [hg_eq]
  rw [marginal_integral_diff_func hv ν_true (g := fun d ↦ (d + 2 * (ψStar - ψ)) / (v : ℝ))
    ((measurable_id.add_const _).div_const _) ψStar]
  have hsub_int : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
    (memLp_sub_gaussian_prod v).integrable one_le_two
  rw [integral_div, integral_add hsub_int (integrable_const _), integral_sub_gaussian_prod v]
  simp

/-- Direct consistency of any score limit `(ψ₀, lam₀)` for `ψStar` in the normal matched-pairs
model under arbitrary true mixing `ν_true` and arbitrary assumed probability model `ν_assumed`. -/
theorem exNormalMP_consistent_direct {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') v y₁)
        (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v y₀) ψStar)
      (assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
      Ψ Λ ψ₀ lam₀) :
    ψ₀ = ψStar := by
  have hscore := ((isScoreLimit_iff _ _ _ _ _ _).mp hlim).2.2.1
  rw [normalExpectedScorePsi_eq hv ν_true ν_assumed ψ₀ ψStar lam₀] at hscore
  have hval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hscore
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, zero_apply] at hval
  have hnum : 2 * (ψStar - ψ₀) = 0 :=
    (div_eq_zero_iff.mp hval).resolve_right (NNReal.coe_ne_zero.mpr hv)
  linarith

/-- Normal matched-pairs consistency via `propConsistencyPairs_real`: discharges symmetry,
antisymmetry, integrability, and `lam`-differentiability automatically. -/
theorem exNormalMP_consistent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    {Ψ : Set ℝ} {Λ : Set F} {ψ₀ ψStar : ℝ} {lam₀ : F}
    (hΛ_open : IsOpen Λ)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ) (fun p : ℝ × F ↦
      ∫ y, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) p.1 p.2 y
        ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) v y')
          (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y') ψStar)))
    (hlim : IsScoreLimit
      (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
        (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
      (assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
      Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt
      (fun ψ' ↦ ∫ y, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam₀ y
        ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) v y')
          (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y') ψStar))
      (expectedScorePsi
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt
      (fun ψ' ↦ ∫ y, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam₀ y
        ∂(marginalPairMeasure ν_true (fun ψ γ y' ↦ gaussianPDFReal (gLoc ψ • γ) v y')
          (fun ψ γ y' ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y') ψStar))
      (expectedScorePsi
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψStar lam₀) ψStar) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
      (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar
    let ℓ := assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
    IsLocalMOrthogonalPsi μ_pair ℓ ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair ℓ ψStar lam = 0) ∧ ψ₀ = ψStar := by
  have hf_eq : (fun ψ (γ y : ℝ) ↦ gaussianPDFReal (gLoc ψ • γ) v y) =
      fun ψ γ y ↦ gaussianPDFReal (γ + ψ) v y := by ext; simp [add_comm]
  have hf₀_eq : (fun ψ (γ y : ℝ) ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) =
      fun ψ γ y ↦ gaussianPDFReal (γ - ψ) v y := by ext; simp [sub_eq_add_neg, add_comm]
  have hf_meas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦
      gaussianPDFReal (gLoc ψStar • q.2) v q.1.1 *
        gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) v q.1.2)
      ((volume.prod volume).prod ν_true) :=
    (measurable_normalJointProd v ψStar).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun q ↦ by dsimp only; simp [add_comm, sub_eq_add_neg])
  have hint : ∀ lam ∈ Λ, Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam q.1)
        ψStar *
      (gaussianPDFReal (gLoc ψStar • q.2) v q.1.1 *
        gaussianPDFReal ((gLoc ψStar)⁻¹ • q.2) v q.1.2))
      ((volume.prod volume).prod ν_true) := fun lam _ ↦
    (joint_integrable_diff_func hv ν_true (g := fun d ↦ d / (v : ℝ))
      (measurable_id.div_const _)
      (((memLp_sub_gaussian_prod v).integrable one_le_two).div_const _)
      ψStar).congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [normalMarginalLogLik_deriv_psi hv ν_assumed ψStar lam q.1]
        simp [add_comm, sub_eq_add_neg])
  have hderiv_lam : ∀ lam ∈ Λ, HasFDerivAt
      (fun lam' ↦ expectedScorePsi
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψStar lam')
      (expectedCrossDeriv
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψStar lam) lam := fun lam _ ↦ by
    have h0 : (fun lam' : F ↦ expectedScorePsi
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψStar lam') = fun _ ↦ 0 :=
      funext fun lam' ↦ by
        rw [hf_eq, hf₀_eq, normalExpectedScorePsi_eq hv ν_true ν_assumed ψStar ψStar lam']; simp
    have hc : expectedCrossDeriv
        (marginalPairMeasure ν_true (fun ψ γ y ↦ gaussianPDFReal (gLoc ψ • γ) v y)
          (fun ψ γ y ↦ gaussianPDFReal ((gLoc ψ)⁻¹ • γ) v y) ψStar)
        (assumedMarginalLogLik gLoc ν_assumed
          (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀))
        ψStar lam = 0 :=
      (isMOrthogonalAt_iff _ _ _ _).mp ((isGlobalMOrthogonal_iff _ _ _ _).mp
        (normalMarginalLogLik_isGlobalMOrthogonal hv _ ν_assumed)
        ψStar (Set.mem_univ _) lam (Set.mem_univ _))
    rw [h0, hc]; exact hasFDerivAt_const 0 lam
  exact propConsistencyPairs_real ν_true (d₁ := fun _ ↦ 1) (d₀ := fun _ ↦ 1)
    (normalPair_isPsiSymmetricParam v) (fun γ u ↦ gaussianPDFReal_nonneg γ v u) hΛ_open
    (fun y₁ ↦ by simpa using (hasDerivAt_id y₁).const_add (-ψStar))
    (fun y₀ ↦ by simpa using (hasDerivAt_id y₀).const_add ψStar)
    (fun _ ↦ abs_one) (fun _ ↦ abs_one) (normalMarginalLogLik_isAntisymmetricScore hv ν_assumed)
    hf_meas hint hderiv_lam hstrict hlim hψStar hderiv₀ hderivStar

end MarginalSeparationAndConsistency

section SampleMLEAndVariance

/-- Closed-form maximum likelihood estimator `(S₁ - S₀) / (2n)` of `ψ` from `n` observed pairs. -/
noncomputable def normalPairsMLE {n : ℕ} (y : Fin n → ℝ × ℝ) : ℝ :=
  ((∑ i : Fin n, (y i).1) - (∑ i : Fin n, (y i).2)) / (2 * (n : ℝ))

/-- Unapplied definition lemma for `normalPairsMLE`. -/
theorem normalPairsMLE_def {n : ℕ} :
    normalPairsMLE (n := n) =
      fun y ↦ ((∑ i : Fin n, (y i).1) - (∑ i : Fin n, (y i).2)) / (2 * (n : ℝ)) := by rfl

/-- Evaluation formula for `normalPairsMLE`. -/
@[simp]
theorem normalPairsMLE_apply {n : ℕ} (y : Fin n → ℝ × ℝ) :
    normalPairsMLE y = ((∑ i : Fin n, (y i).1) - (∑ i : Fin n, (y i).2)) / (2 * (n : ℝ)) := by rfl

/-- For a single pair (`n = 1`), `normalPairsMLE` equals `(y₁ - y₀) / 2`. -/
theorem normalPairsMLE_one (y : Fin 1 → ℝ × ℝ) :
    normalPairsMLE y = ((y 0).1 - (y 0).2) / 2 := by simp [normalPairsMLE_apply]

/-- Derivative with respect to `ψ` of the `n`-pair sample marginal log-likelihood. -/
theorem normalSampleLogLik_deriv_psi {F : Type*} {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : Fin n → ℝ × ℝ) :
    deriv (fun ψ' ↦ ∑ i : Fin n, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        ψ' lam (y i)) ψ =
      ((∑ i : Fin n, (y i).1) - (∑ i : Fin n, (y i).2) - 2 * (n : ℝ) * ψ) / (v : ℝ) := by
  rw [(HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_normalMarginalLogLik_psi hv ν_assumed ψ lam (y i)).deriv, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Exact quadratic decomposition of the `n`-pair sample log-likelihood around
`normalPairsMLE y`. -/
theorem normalSampleLogLik_quadratic_decomp {F : Type*} {n : ℕ} [NeZero n]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_assumed : F → Measure ℝ)
    [∀ lam, IsProbabilityMeasure (ν_assumed lam)] (ψ : ℝ) (lam : F) (y : Fin n → ℝ × ℝ) :
    (∑ i : Fin n, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ lam (y i)) =
      (∑ i : Fin n, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        (normalPairsMLE y) lam (y i)) -
      (n : ℝ) * (ψ - normalPairsMLE y) ^ 2 / (v : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp_rw [normalMarginalLogLik_eq hv ν_assumed _ lam]
  set ψ_hat := normalPairsMLE y
  have hS : (∑ i : Fin n, (y i).1) - (∑ i : Fin n, (y i).2) = 2 * (n : ℝ) * ψ_hat := by
    dsimp only [ψ_hat]; rw [normalPairsMLE_apply]; field_simp
  have hdiff :
      (∑ i : Fin n, (-Real.log (2 * Real.pi * (v : ℝ)) -
          (((y i).1 - ψ) ^ 2 + ((y i).2 + ψ) ^ 2) / (2 * (v : ℝ)) +
          Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * ((y i).1 + (y i).2)) / (v : ℝ))
            ∂(ν_assumed lam)))) -
      (∑ i : Fin n, (-Real.log (2 * Real.pi * (v : ℝ)) -
          (((y i).1 - ψ_hat) ^ 2 + ((y i).2 + ψ_hat) ^ 2) / (2 * (v : ℝ)) +
          Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * ((y i).1 + (y i).2)) / (v : ℝ))
            ∂(ν_assumed lam)))) =
      -((n : ℝ) * (ψ - ψ_hat) ^ 2 / (v : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        (-Real.log (2 * Real.pi * (v : ℝ)) -
            (((y i).1 - ψ) ^ 2 + ((y i).2 + ψ) ^ 2) / (2 * (v : ℝ)) +
            Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * ((y i).1 + (y i).2)) / (v : ℝ))
              ∂(ν_assumed lam))) -
        (-Real.log (2 * Real.pi * (v : ℝ)) -
            (((y i).1 - ψ_hat) ^ 2 + ((y i).2 + ψ_hat) ^ 2) / (2 * (v : ℝ)) +
            Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * ((y i).1 + (y i).2)) / (v : ℝ))
              ∂(ν_assumed lam))) =
        (2 * (ψ - ψ_hat) * (y i).1 - 2 * (ψ - ψ_hat) * (y i).2 +
          2 * (ψ_hat ^ 2 - ψ ^ 2)) / (2 * (v : ℝ)) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_eq_iff_eq_add.mp hS]
    field_simp
    ring
  linarith

/-- Unique global maximization and critical-point characterization of the `n`-pair sample
log-likelihood at `normalPairsMLE y`, irrespective of `lam`, `ν_assumed`, and `v ≠ 0`. -/
theorem normalSampleLogLik_isMaxOn_iff {F : Type*} {n : ℕ} [NeZero n]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_assumed : F → Measure ℝ)
    [∀ lam, IsProbabilityMeasure (ν_assumed lam)] (ψ : ℝ) (lam : F) (y : Fin n → ℝ × ℝ) :
    (IsMaxOn (fun ψ' ↦ ∑ i : Fin n, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        ψ' lam (y i)) Set.univ ψ ↔ ψ = normalPairsMLE y) ∧
      (deriv (fun ψ' ↦ ∑ i : Fin n, assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        ψ' lam (y i)) ψ = 0 ↔ ψ = normalPairsMLE y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ⟨?_, ?_⟩
  · rw [isMaxOn_iff]
    constructor
    · intro hmax
      have hle := hmax (normalPairsMLE y) (Set.mem_univ _)
      rw [normalSampleLogLik_quadratic_decomp hv ν_assumed ψ lam y] at hle
      have hsq_le : (ψ - normalPairsMLE y) ^ 2 ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hpos : 0 < (n : ℝ) * (ψ - normalPairsMLE y) ^ 2 / (v : ℝ) := by positivity
        linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
    · rintro rfl ψ' _
      rw [normalSampleLogLik_quadratic_decomp hv ν_assumed ψ' lam y]
      have hnn : 0 ≤ (n : ℝ) * (ψ' - normalPairsMLE y) ^ 2 / (v : ℝ) := by positivity
      linarith
  · rw [normalSampleLogLik_deriv_psi hv ν_assumed ψ lam y, div_eq_zero_iff]
    have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    simp only [hv_ne, or_false]
    exact ⟨fun h0 ↦ by rw [normalPairsMLE_apply]; field_simp; linarith,
      by rintro rfl; rw [normalPairsMLE_apply]; field_simp; ring⟩

/-- Canonical single-pair latent-and-noise measure `ν_γ × (N(0, 1) × N(0, 1))` on `ℝ × ℝ × ℝ`. -/
noncomputable def normalPairSampleMeasure (ν_γ : Measure ℝ) : Measure (ℝ × ℝ × ℝ) :=
  ν_γ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Definition lemma for `normalPairSampleMeasure`. -/
theorem normalPairSampleMeasure_def (ν_γ : Measure ℝ) :
    normalPairSampleMeasure ν_γ = ν_γ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by rfl

/-- `normalPairSampleMeasure ν_γ` is a probability measure whenever `ν_γ` is. -/
instance instIsProbabilityMeasureNormalPairSampleMeasure (ν_γ : Measure ℝ)
    [IsProbabilityMeasure ν_γ] : IsProbabilityMeasure (normalPairSampleMeasure ν_γ) := by
  rw [normalPairSampleMeasure_def]; infer_instance

/-- Treated observable `Y₁ = γ + ψStar + ε₁` on `ℝ × ℝ × ℝ`. -/
def normalY₁ (ψStar : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ := ω.1 + ψStar + ω.2.1

/-- Unapplied definition lemma for `normalY₁`. -/
theorem normalY₁_def (ψStar : ℝ) :
    normalY₁ ψStar = fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ψStar + ω.2.1 := by rfl

/-- Evaluation formula for `normalY₁`. -/
@[simp]
theorem normalY₁_apply (ψStar : ℝ) (ω : ℝ × ℝ × ℝ) :
    normalY₁ ψStar ω = ω.1 + ψStar + ω.2.1 := by rfl

/-- Control observable `Y₀ = γ - ψStar + ε₀` on `ℝ × ℝ × ℝ`. -/
def normalY₀ (ψStar : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ := ω.1 - ψStar + ω.2.2

/-- Unapplied definition lemma for `normalY₀`. -/
theorem normalY₀_def (ψStar : ℝ) :
    normalY₀ ψStar = fun ω : ℝ × ℝ × ℝ ↦ ω.1 - ψStar + ω.2.2 := by rfl

/-- Evaluation formula for `normalY₀`. -/
@[simp]
theorem normalY₀_apply (ψStar : ℝ) (ω : ℝ × ℝ × ℝ) :
    normalY₀ ψStar ω = ω.1 - ψStar + ω.2.2 := by rfl

/-- Pushforward of `normalPairSampleMeasure ν_γ` under `(normalY₁ ψStar, normalY₀ ψStar)` equals
`marginalPairMeasure` for unit-variance normal matched pairs. -/
theorem normalPairSampleMeasure_map_eq (ν_γ : Measure ℝ) [IsProbabilityMeasure ν_γ] (ψStar : ℝ) :
    (normalPairSampleMeasure ν_γ).map (fun ω ↦ (normalY₁ ψStar ω, normalY₀ ψStar ω)) =
      marginalPairMeasure ν_γ (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁)
        (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) ψStar := by
  rw [normalPairSampleMeasure_def]
  exact (marginalPairMeasure_eq_map_shift one_ne_zero ν_γ ψStar).symm

/-- Exact marginal variance `Var(Y₁) = 1 + Var(γ)` for any finite-variance `ν_γ`. -/
theorem variance_normalY₁ {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    Var[normalY₁ ψStar; normalPairSampleMeasure ν_γ] = 1 + Var[id; ν_γ] := by
  have hγ' : MemLp (fun x : ℝ ↦ x) 2 ν_γ := hγ
  have hε₁ : MemLp (fun z : ℝ × ℝ ↦ z.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
  have hsum : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) 2 (normalPairSampleMeasure ν_γ) := by
    rw [normalPairSampleMeasure_def]; exact (hγ.comp_fst _).add (hε₁.comp_snd ν_γ)
  have hfun : normalY₁ ψStar = fun ω : ℝ × ℝ × ℝ ↦ (ω.1 + ω.2.1) + ψStar := by
    ext ω; simp [add_right_comm]
  rw [hfun, variance_add_const hsum.aestronglyMeasurable ψStar, normalPairSampleMeasure_def,
    variance_add_prod hγ' hε₁,
    (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).variance_fun_comp
      (f := fun x : ℝ ↦ x) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal]
  change Var[id; ν_γ] + ((1 : ℝ≥0) : ℝ) = 1 + Var[id; ν_γ]
  simp [add_comm]

/-- Exact marginal variance `Var(Y₀) = 1 + Var(γ)` for any finite-variance `ν_γ`. -/
theorem variance_normalY₀ {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    Var[normalY₀ ψStar; normalPairSampleMeasure ν_γ] = 1 + Var[id; ν_γ] := by
  have hγ' : MemLp (fun x : ℝ ↦ x) 2 ν_γ := hγ
  have hε₀ : MemLp (fun z : ℝ × ℝ ↦ z.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)
  have hsum : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.2) 2 (normalPairSampleMeasure ν_γ) := by
    rw [normalPairSampleMeasure_def]; exact (hγ.comp_fst _).add (hε₀.comp_snd ν_γ)
  have hfun : normalY₀ ψStar = fun ω : ℝ × ℝ × ℝ ↦ (ω.1 + ω.2.2) - ψStar := by
    ext ω; simp [sub_eq_add_neg, add_right_comm]
  rw [hfun, variance_sub_const hsum.aestronglyMeasurable ψStar, normalPairSampleMeasure_def,
    variance_add_prod hγ' hε₀,
    (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).variance_fun_comp
      (f := fun x : ℝ ↦ x) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal]
  change Var[id; ν_γ] + ((1 : ℝ≥0) : ℝ) = 1 + Var[id; ν_γ]
  simp [add_comm]

/-- Exact marginal covariance `Cov(Y₁, Y₀) = Var(γ)` for any finite-variance `ν_γ`. -/
theorem covariance_normalY₁_normalY₀ {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    cov[normalY₁ ψStar, normalY₀ ψStar; normalPairSampleMeasure ν_γ] = Var[id; ν_γ] := by
  set μZ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hG : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.1) 2 (normalPairSampleMeasure ν_γ) := by
    rw [normalPairSampleMeasure_def]; exact hγ.comp_fst μZ
  have hE₁_Z : MemLp (fun z : ℝ × ℝ ↦ z.1) 2 μZ :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
  have hE₀_Z : MemLp (fun z : ℝ × ℝ ↦ z.2) 2 μZ :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)
  have hE₁ : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) 2 (normalPairSampleMeasure ν_γ) := by
    rw [normalPairSampleMeasure_def]; exact hE₁_Z.comp_snd ν_γ
  have hE₀ : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) 2 (normalPairSampleMeasure ν_γ) := by
    rw [normalPairSampleMeasure_def]; exact hE₀_Z.comp_snd ν_γ
  have hi1 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.1) (normalPairSampleMeasure ν_γ) :=
    (hG.add hE₁).integrable one_le_two
  have hi0 : Integrable (fun ω : ℝ × ℝ × ℝ ↦ ω.1 + ω.2.2) (normalPairSampleMeasure ν_γ) :=
    (hG.add hE₀).integrable one_le_two
  have hf1 : normalY₁ ψStar = fun ω : ℝ × ℝ × ℝ ↦ (ω.1 + ω.2.1) + ψStar := by
    ext ω; simp [add_right_comm]
  have hf0 : normalY₀ ψStar = fun ω : ℝ × ℝ × ℝ ↦ (ω.1 + ω.2.2) - ψStar := by
    ext ω; simp [sub_eq_add_neg, add_right_comm]
  rw [hf1, hf0, covariance_add_const_left hi1 ψStar, covariance_sub_const_right hi0 ψStar]
  change cov[(fun ω ↦ ω.1) + (fun ω ↦ ω.2.1), (fun ω ↦ ω.1) + (fun ω ↦ ω.2.2);
    normalPairSampleMeasure ν_γ] = Var[id; ν_γ]
  rw [covariance_add_left hG hE₁ (hG.add hE₀), covariance_add_right hG hG hE₀,
    covariance_add_right hE₁ hG hE₀]
  have hcGG : cov[fun ω : ℝ × ℝ × ℝ ↦ ω.1, fun ω : ℝ × ℝ × ℝ ↦ ω.1;
      normalPairSampleMeasure ν_γ] = Var[id; ν_γ] := by
    rw [covariance_self hG.aemeasurable, normalPairSampleMeasure_def]
    exact (measurePreserving_fst (μ := ν_γ) (ν := μZ)).variance_fun_comp
      (f := fun x : ℝ ↦ x) measurable_id.aemeasurable
  have hcGE₀ : cov[fun ω : ℝ × ℝ × ℝ ↦ ω.1, fun ω : ℝ × ℝ × ℝ ↦ ω.2.2;
      normalPairSampleMeasure ν_γ] = 0 := by
    rw [normalPairSampleMeasure_def]; exact covariance_fst_snd_prod (X := fun x : ℝ ↦ x) hγ hE₀_Z
  have hcE₁G : cov[fun ω : ℝ × ℝ × ℝ ↦ ω.2.1, fun ω : ℝ × ℝ × ℝ ↦ ω.1;
      normalPairSampleMeasure ν_γ] = 0 := by
    rw [covariance_comm, normalPairSampleMeasure_def]
    exact covariance_fst_snd_prod (X := fun x : ℝ ↦ x) hγ hE₁_Z
  have hcE₁E₀ : cov[fun ω : ℝ × ℝ × ℝ ↦ ω.2.1, fun ω : ℝ × ℝ × ℝ ↦ ω.2.2;
      normalPairSampleMeasure ν_γ] = 0 := by
    have hmap_snd : (normalPairSampleMeasure ν_γ).map Prod.snd = μZ := by
      rw [normalPairSampleMeasure_def]
      exact (measurePreserving_snd (μ := ν_γ) (ν := μZ)).map_eq
    have hcov_map := covariance_map_fun (μ := normalPairSampleMeasure ν_γ) (Z := Prod.snd)
      (X := Prod.fst) (Y := Prod.snd) (by rw [hmap_snd]; exact hE₁_Z.aestronglyMeasurable)
      (by rw [hmap_snd]; exact hE₀_Z.aestronglyMeasurable) measurable_snd.aemeasurable
    rw [hmap_snd] at hcov_map; rw [← hcov_map]
    exact covariance_fst_snd_prod (X := fun x : ℝ ↦ x) (Y := fun x : ℝ ↦ x)
      (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  rw [hcGG, hcGE₀, hcE₁G, hcE₁E₀]; ring

private lemma measurable_normalPairProj (ψStar : ℝ) :
    Measurable (fun ω : ℝ × ℝ × ℝ ↦ (normalY₁ ψStar ω, normalY₀ ψStar ω)) := by
  simp only [normalY₁_apply, normalY₀_apply]; fun_prop

/-- First-coordinate variance `1 + Var(γ)` directly on `marginalPairMeasure`. -/
theorem variance_fst_marginalPairMeasure_normal {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    Var[Prod.fst; marginalPairMeasure ν_γ (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) ψStar] = 1 + Var[id; ν_γ] := by
  rw [← normalPairSampleMeasure_map_eq ν_γ ψStar,
    variance_map measurable_fst.aemeasurable (measurable_normalPairProj ψStar).aemeasurable]
  exact variance_normalY₁ hγ ψStar

/-- Second-coordinate variance `1 + Var(γ)` directly on `marginalPairMeasure`. -/
theorem variance_snd_marginalPairMeasure_normal {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    Var[Prod.snd; marginalPairMeasure ν_γ (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) ψStar] = 1 + Var[id; ν_γ] := by
  rw [← normalPairSampleMeasure_map_eq ν_γ ψStar,
    variance_map measurable_snd.aemeasurable (measurable_normalPairProj ψStar).aemeasurable]
  exact variance_normalY₀ hγ ψStar

/-- Coordinate covariance `Var(γ)` directly on `marginalPairMeasure`. -/
theorem covariance_marginalPairMeasure_normal {ν_γ : Measure ℝ} [IsProbabilityMeasure ν_γ]
    (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    cov[Prod.fst, Prod.snd; marginalPairMeasure ν_γ (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) ψStar] = Var[id; ν_γ] := by
  rw [← normalPairSampleMeasure_map_eq ν_γ ψStar,
    covariance_map_fun measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      (measurable_normalPairProj ψStar).aemeasurable]
  exact covariance_normalY₁_normalY₀ hγ ψStar

/-- Random-variable sample MLE `((∑ Y_{i1}) - (∑ Y_{i0})) / (2n)` on the `n`-pair product
space. -/
noncomputable def normalSampleMLE (n : ℕ) (ψStar : ℝ) (ω : Fin n → ℝ × ℝ × ℝ) : ℝ :=
  ((∑ i : Fin n, normalY₁ ψStar (ω i)) - (∑ i : Fin n, normalY₀ ψStar (ω i))) / (2 * (n : ℝ))

/-- Unapplied definition lemma for `normalSampleMLE`. -/
theorem normalSampleMLE_def (n : ℕ) (ψStar : ℝ) :
    normalSampleMLE n ψStar = fun ω : Fin n → ℝ × ℝ × ℝ ↦
      ((∑ i : Fin n, normalY₁ ψStar (ω i)) - (∑ i : Fin n, normalY₀ ψStar (ω i))) /
        (2 * (n : ℝ)) := by rfl

/-- Evaluation formula for `normalSampleMLE`. -/
@[simp]
theorem normalSampleMLE_apply (n : ℕ) (ψStar : ℝ) (ω : Fin n → ℝ × ℝ × ℝ) :
    normalSampleMLE n ψStar ω =
      ((∑ i : Fin n, normalY₁ ψStar (ω i)) - (∑ i : Fin n, normalY₀ ψStar (ω i))) /
        (2 * (n : ℝ)) := by rfl

/-- Agreement between `normalSampleMLE` and `normalPairsMLE` applied to observed pairs. -/
theorem normalSampleMLE_eq_normalPairsMLE (n : ℕ) (ψStar : ℝ) (ω : Fin n → ℝ × ℝ × ℝ) :
    normalSampleMLE n ψStar ω =
      normalPairsMLE (fun i : Fin n ↦ (normalY₁ ψStar (ω i), normalY₀ ψStar (ω i))) := by
  rw [normalSampleMLE_apply, normalPairsMLE_apply]

private lemma variance_sub_gaussian_prod (v : ℝ≥0) :
    Var[fun z : ℝ × ℝ ↦ z.1 - z.2; (gaussianReal 0 v).prod (gaussianReal 0 v)] = 2 * (v : ℝ) := by
  have h1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h2 : MemLp (fun x : ℝ ↦ -x) 2 (gaussianReal 0 v) := (memLp_id_gaussianReal 2).neg
  have hadd : (fun z : ℝ × ℝ ↦ z.1 - z.2) = fun z : ℝ × ℝ ↦ z.1 + (-z.2) :=
    funext fun z ↦ sub_eq_add_neg z.1 z.2
  rw [hadd, variance_add_prod h1 h2, variance_fun_neg, variance_fun_id_gaussianReal]
  ring

private lemma variance_noise_diff_single (ν_γ : Measure ℝ) [IsProbabilityMeasure ν_γ] :
    MemLp (fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.2.2) 2 (normalPairSampleMeasure ν_γ) ∧
      Var[fun p : ℝ × ℝ × ℝ ↦ p.2.1 - p.2.2; normalPairSampleMeasure ν_γ] = 2 := by
  have hZ : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    memLp_sub_gaussian_prod 1
  refine ⟨by rw [normalPairSampleMeasure_def]; exact hZ.comp_snd ν_γ, ?_⟩
  rw [normalPairSampleMeasure_def,
    (measurePreserving_snd (μ := ν_γ)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))).variance_fun_comp
      (f := fun z : ℝ × ℝ ↦ z.1 - z.2) hZ.aemeasurable,
    variance_sub_gaussian_prod 1]
  norm_num

/-- Exact variance `Var(normalSampleMLE n ψStar) = 1 / (2n)` for `n ≥ 1` independent pairs,
valid for every random-effects probability measure `ν_γ` without moment assumptions. -/
theorem variance_normalSampleMLE {n : ℕ} (hn : n ≠ 0) (ν_γ : Measure ℝ)
    [IsProbabilityMeasure ν_γ] (ψStar : ℝ) :
    Var[normalSampleMLE n ψStar; Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure ν_γ)] =
      1 / (2 * (n : ℝ)) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set S : (Fin n → ℝ × ℝ × ℝ) → ℝ :=
    ∑ i : Fin n, fun ω' : Fin n → ℝ × ℝ × ℝ ↦ (ω' i).2.1 - (ω' i).2.2
  have hfun : normalSampleMLE n ψStar = fun ω : Fin n → ℝ × ℝ × ℝ ↦
      (2 * (n : ℝ))⁻¹ * S ω + ψStar := by
    ext ω
    rw [normalSampleMLE_apply]
    simp only [S, Finset.sum_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n, normalY₁ ψStar (ω i) - normalY₀ ψStar (ω i) =
        ((ω i).2.1 - (ω i).2.2) + 2 * ψStar := fun i ↦ by simp; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hS_meas : Measurable S := by
    have h_eq : S = fun ω : Fin n → ℝ × ℝ × ℝ ↦ ∑ i : Fin n, ((ω i).2.1 - (ω i).2.2) := by
      ext ω; simp [S]
    rw [h_eq]; fun_prop
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ (2 * (n : ℝ))⁻¹ * S ω)
      (Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure ν_γ)) :=
    (measurable_const.mul hS_meas).aestronglyMeasurable
  rw [hfun, variance_add_const hsum_meas ψStar, variance_const_mul,
    variance_sum_pi (X := fun _ (p : ℝ × ℝ × ℝ) ↦ p.2.1 - p.2.2)
      (fun _ ↦ (variance_noise_diff_single ν_γ).1)]
  simp only [(variance_noise_diff_single ν_γ).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For every `n ≥ 1` and every finite-variance random-effects distribution `ν_γ`, the `n`-pair
MLE variance equals `1 / (2n)` and strictly differs from `2 / n`. -/
theorem normalSampleMLE_variance_ne_two_div_n {n : ℕ} (hn : n ≠ 0) {ν_γ : Measure ℝ}
    [IsProbabilityMeasure ν_γ] (hγ : MemLp id 2 ν_γ) (ψStar : ℝ) :
    Var[normalY₁ ψStar; normalPairSampleMeasure ν_γ] = 1 + Var[id; ν_γ] ∧
      Var[normalY₀ ψStar; normalPairSampleMeasure ν_γ] = 1 + Var[id; ν_γ] ∧
      cov[normalY₁ ψStar, normalY₀ ψStar; normalPairSampleMeasure ν_γ] = Var[id; ν_γ] ∧
      Var[normalSampleMLE n ψStar; Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure ν_γ)] =
        1 / (2 * (n : ℝ)) ∧
      Var[normalSampleMLE n ψStar; Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure ν_γ)] ≠
        2 / (n : ℝ) := by
  refine ⟨variance_normalY₁ hγ ψStar, variance_normalY₀ hγ ψStar,
    covariance_normalY₁_normalY₀ hγ ψStar, variance_normalSampleMLE hn ν_γ ψStar, ?_⟩
  rw [variance_normalSampleMLE hn ν_γ ψStar]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  intro heq
  have hmul : (1 / (2 * (n : ℝ))) * (2 * (n : ℝ)) = (2 / (n : ℝ)) * (2 * (n : ℝ)) :=
    congrArg (· * (2 * (n : ℝ))) heq
  field_simp at hmul; norm_num at hmul

/-- Concrete non-degenerate witness (`ν_γ = gaussianReal 0 1`) satisfying all hypotheses while
`Var(normalSampleMLE n ψStar) = 1 / (2n) ≠ 2 / n`. -/
theorem normalSampleMLE_variance_counterexample {n : ℕ} (hn : n ≠ 0) (ψStar : ℝ) :
    MemLp id 2 (gaussianReal 0 1) ∧
      Var[normalY₁ ψStar; normalPairSampleMeasure (gaussianReal 0 1)] = 2 ∧
      Var[normalY₀ ψStar; normalPairSampleMeasure (gaussianReal 0 1)] = 2 ∧
      cov[normalY₁ ψStar, normalY₀ ψStar; normalPairSampleMeasure (gaussianReal 0 1)] = 1 ∧
      Var[normalSampleMLE n ψStar;
          Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure (gaussianReal 0 1))] =
        1 / (2 * (n : ℝ)) ∧
      Var[normalSampleMLE n ψStar;
          Measure.pi (fun _ : Fin n ↦ normalPairSampleMeasure (gaussianReal 0 1))] ≠
        2 / (n : ℝ) := by
  have hγ : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  obtain ⟨hv1, hv0, hcov, hmle, hne⟩ := normalSampleMLE_variance_ne_two_div_n hn hγ ψStar
  have hvar_id : Var[id; gaussianReal 0 1] = 1 := by rw [variance_id_gaussianReal]; norm_num
  rw [hvar_id] at hv1 hv0 hcov; norm_num at hv1 hv0
  exact ⟨hγ, hv1, hv0, hcov, hmle, hne⟩

end SampleMLEAndVariance

section BartlettException

/-- Pointwise second `ψ`-derivative `-2 / v` of the assumed marginal log-likelihood. -/
theorem normalMarginalLogLik_secondDeriv_psi {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψ : ℝ) (lam : F) (y : ℝ × ℝ) :
    deriv (fun ψ₁ ↦ deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam y) ψ₁) ψ =
      -2 / (v : ℝ) := by
  simp_rw [normalMarginalLogLik_deriv_psi hv ν_assumed _ lam y]
  exact ((by simpa using ((hasDerivAt_const ψ (y.1 - y.2)).sub
    ((hasDerivAt_id ψ).const_mul 2)).div_const (v : ℝ) :
    HasDerivAt (fun ψ₁ : ℝ ↦ (y.1 - y.2 - 2 * ψ₁) / (v : ℝ)) (-2 / (v : ℝ)) ψ)).deriv

/-- True `ψψ` Fisher information `-𝔼_m[∂²_{ψψ} ℓ(ψStar, lam)] = 2 / v` under any true mixing
measure `ν_true` and any assumed family `ν_assumed`. -/
theorem normalFisherInfoPsi_eq {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψStar : ℝ) (lam : F) :
    -∫ y : ℝ × ℝ, deriv (fun ψ₁ ↦ deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        ψ' lam y) ψ₁) ψStar
      ∂(marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
        (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar) = 2 / (v : ℝ) := by
  simp_rw [normalMarginalLogLik_secondDeriv_psi hv ν_assumed ψStar lam]
  rw [marginal_integral_diff_func hv ν_true (g := fun _ ↦ -2 / (v : ℝ)) measurable_const ψStar]
  simp; ring

/-- True `ψψ` outer-score expectation `𝔼_m[(∂_ψ ℓ(ψStar, lam))²] = 2 / v` under any true mixing
measure `ν_true` and any assumed family `ν_assumed`. -/
theorem normalOuterScorePsi_eq {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψStar : ℝ) (lam : F) :
    ∫ y : ℝ × ℝ, (deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
        (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
        ψ' lam y) ψStar) ^ 2
      ∂(marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
        (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar) = 2 / (v : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp_rw [normalMarginalLogLik_deriv_psi hv ν_assumed ψStar lam]
  rw [marginal_integral_diff_func hv ν_true (g := fun d ↦ (d / (v : ℝ)) ^ 2)
    ((measurable_id.div_const (v : ℝ)).pow_const 2) ψStar]
  have hsqZ : ∫ z : ℝ × ℝ, (z.1 - z.2) ^ 2 ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
      2 * (v : ℝ) := by
    rw [← variance_of_integral_eq_zero (memLp_sub_gaussian_prod v).aemeasurable
      (integral_sub_gaussian_prod v), variance_sub_gaussian_prod v]
  simp_rw [div_pow, integral_div, hsqZ]
  field_simp

/-- General-variance Bartlett second identity `-i_{ψψ} + q_{ψψ} = 0` and scalar sandwich
collapse `i_{ψψ}⁻¹ * q_{ψψ} * i_{ψψ}⁻¹ = v / 2 = i_{ψψ}⁻¹`. -/
theorem normalBartlettSecondIdentity_psi {F : Type*} {v : ℝ≥0} (hv : v ≠ 0)
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψStar : ℝ) (lam : F) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar
    let ℓ := assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀)
    let i_pp := -∫ y : ℝ × ℝ, deriv (fun ψ₁ ↦ deriv (fun ψ' ↦ ℓ ψ' lam y) ψ₁) ψStar ∂μ_pair
    let q_pp := ∫ y : ℝ × ℝ, (deriv (fun ψ' ↦ ℓ ψ' lam y) ψStar) ^ 2 ∂μ_pair
    i_pp = 2 / (v : ℝ) ∧ q_pp = 2 / (v : ℝ) ∧ -i_pp + q_pp = 0 ∧
      i_pp⁻¹ * q_pp * i_pp⁻¹ = (v : ℝ) / 2 ∧ i_pp⁻¹ * q_pp * i_pp⁻¹ = i_pp⁻¹ := by
  intro μ_pair ℓ i_pp q_pp
  have hi : i_pp = 2 / (v : ℝ) := normalFisherInfoPsi_eq hv ν_true ν_assumed ψStar lam
  have hq : q_pp = 2 / (v : ℝ) := normalOuterScorePsi_eq hv ν_true ν_assumed ψStar lam
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  exact ⟨hi, hq, by linarith, by rw [hi, hq]; field_simp, by rw [hi, hq]; field_simp⟩

/-- Unit-variance Bartlett second-identity exception: `i_{ψψ} = 2`, `q_{ψψ} = 2`,
`-i_{ψψ} + q_{ψψ} = 0`, and `i_{ψψ}⁻¹ * q_{ψψ} * i_{ψψ}⁻¹ = 1 / 2 = i_{ψψ}⁻¹` under arbitrary
misspecification of `ν_assumed`. -/
theorem normalBartlettSecondIdentity_unit {F : Type*}
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψStar : ℝ) (lam : F) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) 1 y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) ψStar
    let ℓ := assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ 1 y₁) (fun γ y₀ ↦ gaussianPDFReal γ 1 y₀)
    let i_pp := -∫ y : ℝ × ℝ, deriv (fun ψ₁ ↦ deriv (fun ψ' ↦ ℓ ψ' lam y) ψ₁) ψStar ∂μ_pair
    let q_pp := ∫ y : ℝ × ℝ, (deriv (fun ψ' ↦ ℓ ψ' lam y) ψStar) ^ 2 ∂μ_pair
    i_pp = 2 ∧ q_pp = 2 ∧ -i_pp + q_pp = 0 ∧
      i_pp⁻¹ * q_pp * i_pp⁻¹ = 1 / 2 ∧ i_pp⁻¹ * q_pp * i_pp⁻¹ = i_pp⁻¹ := by
  simpa using normalBartlettSecondIdentity_psi (v := 1) one_ne_zero ν_true ν_assumed ψStar lam

/-- Block-matrix sandwich variance collapse for normal matched pairs: because `i_{ψλ} = 0`,
`i_{λψ} = 0`, and `q_{ψψ} = i_{ψψ} = 2 / v`, the `(ψ, ψ)` block of `i⁻¹ q i⁻¹` equals `i_pp⁻¹`
regardless of the nuisance score `sLam` and nuisance information `i_ll`. -/
theorem normalSandwichBlock_eq_inv_info {F q : Type*} [Fintype q] [DecidableEq q]
    {v : ℝ≥0} (hv : v ≠ 0) (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true]
    (ν_assumed : F → Measure ℝ) [∀ lam, IsProbabilityMeasure (ν_assumed lam)]
    (ψStar : ℝ) (lam : F) (sLam : ℝ × ℝ → q → ℝ)
    (i_ll : Matrix q q ℝ) (hll : IsUnit i_ll) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ) v y₁)
      (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) v y₀) ψStar
    let sPsi : ℝ × ℝ → Unit → ℝ := fun y _ ↦ deriv (fun ψ' ↦ assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ v y₁) (fun γ y₀ ↦ gaussianPDFReal γ v y₀) ψ' lam y) ψStar
    let i_pp : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 2 / (v : ℝ)
    ((blockInfo i_pp 0 0 i_ll)⁻¹ * outerScoreMatrix μ_pair sPsi sLam *
      (blockInfo i_pp 0 0 i_ll)⁻¹).toBlocks₁₁ = i_pp⁻¹ := by
  intro μ_pair sPsi i_pp
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hpp : IsUnit i_pp := (Matrix.isUnit_iff_isUnit_det i_pp).mpr
    (by rw [Matrix.det_unique]; exact isUnit_iff_ne_zero.mpr (div_ne_zero two_ne_zero hv_ne))
  have hq_eq : (outerScoreMatrix μ_pair sPsi sLam).toBlocks₁₁ = i_pp := by
    ext ⟨⟩ ⟨⟩
    rw [outerScoreMatrix_toBlocks₁₁]
    simp only [Matrix.of_apply, i_pp, sPsi, ← sq]
    exact normalOuterScorePsi_eq hv ν_true ν_assumed ψStar lam
  rw [sandwich_toBlocks₁₁_of_orthogonal i_pp i_ll _ hpp hll, hq_eq]
  cases hpp.nonempty_invertible
  rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mul]

end BartlettException

section UnknownVariance

/-- Assumed marginal log-likelihood with unknown variance `lam.1 > 0` and `lam_γ = lam.2`. -/
noncomputable def normalUnknownVarLogLik {F : Type*} (ν_assumed : F → Measure ℝ)
    (ψ : ℝ) (lam : ℝ × F) (y : ℝ × ℝ) : ℝ := assumedMarginalLogLik gLoc ν_assumed
  (fun γ y₁ ↦ gaussianPDFReal γ lam.1.toNNReal y₁)
  (fun γ y₀ ↦ gaussianPDFReal γ lam.1.toNNReal y₀) ψ lam.2 y

/-- Unapplied definition lemma for `normalUnknownVarLogLik`. -/
theorem normalUnknownVarLogLik_def {F : Type*} (ν_assumed : F → Measure ℝ) :
    normalUnknownVarLogLik ν_assumed = fun ψ lam y ↦ assumedMarginalLogLik gLoc ν_assumed
      (fun γ y₁ ↦ gaussianPDFReal γ lam.1.toNNReal y₁)
      (fun γ y₀ ↦ gaussianPDFReal γ lam.1.toNNReal y₀) ψ lam.2 y := by rfl

/-- Evaluation formula for `normalUnknownVarLogLik`. -/
@[simp] theorem normalUnknownVarLogLik_apply {F : Type*} (ν_assumed : F → Measure ℝ) (ψ : ℝ)
    (lam : ℝ × F) (y : ℝ × ℝ) : normalUnknownVarLogLik ν_assumed ψ lam y = Real.log
      (assumedMarginalLik gLoc ν_assumed (fun γ y₁ ↦ gaussianPDFReal γ lam.1.toNNReal y₁)
        (fun γ y₀ ↦ gaussianPDFReal γ lam.1.toNNReal y₀) ψ lam.2 y.1 y.2) := by
  rw [normalUnknownVarLogLik_def]; dsimp only; rw [assumedMarginalLogLik_apply]

/-- Additive separation of `normalUnknownVarLogLik` for positive variance `0 < lam.1`. -/
theorem normalUnknownVarLogLik_eq {F : Type*} (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψ : ℝ) {lam : ℝ × F} (hv : 0 < lam.1)
    (y : ℝ × ℝ) : normalUnknownVarLogLik ν_assumed ψ lam y =
      -Real.log (2 * Real.pi * lam.1) - ((y.1 - ψ) ^ 2 + (y.2 + ψ) ^ 2) / (2 * lam.1) +
        Real.log (∫ γ, Real.exp ((-γ ^ 2 + γ * (y.1 + y.2)) / lam.1) ∂(ν_assumed lam.2)) := by
  rw [normalUnknownVarLogLik_def]; dsimp only; rw [normalMarginalLogLik_eq
    (Real.toNNReal_pos.mpr hv).ne' ν_assumed ψ lam.2 y, Real.coe_toNNReal lam.1 hv.le]

/-- Exact `ψ`-score `(y₁ - y₀ - 2ψ) / v` of `normalUnknownVarLogLik` for `0 < lam.1`. -/
theorem normalUnknownVarLogLik_deriv_psi {F : Type*} (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψ : ℝ) {lam : ℝ × F} (hv : 0 < lam.1)
    (y : ℝ × ℝ) : deriv (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam y) ψ =
      (y.1 - y.2 - 2 * ψ) / lam.1 := by
  rw [normalUnknownVarLogLik_def]; dsimp only; rw [normalMarginalLogLik_deriv_psi
    (Real.toNNReal_pos.mpr hv).ne' ν_assumed ψ lam.2 y, Real.coe_toNNReal lam.1 hv.le]

/-- Marginal score antisymmetry in standardized coordinates for `normalUnknownVarLogLik`. -/
theorem normalUnknownVar_isAntisymmetricScore {F : Type*} (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] : IsAntisymmetricScore gLoc
      (fun ψ (lam : ℝ × F) y₁ y₀ ↦
        deriv (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam (y₁, y₀)) ψ) := by
  rw [isAntisymmetricScore_iff]; intro ψ lam u₁ u₀; by_cases hv : 0 < lam.1
  · simp only [normalUnknownVarLogLik_deriv_psi ν_assumed ψ hv, gLoc_smul, gLoc_inv_smul]; ring
  · have h0 : lam.1.toNNReal = 0 := Real.toNNReal_of_nonpos (not_lt.mp hv)
    have hz (a b : ℝ) : deriv (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam (a, b)) ψ = 0 := by
      rw [show (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam (a, b)) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [normalUnknownVarLogLik_apply, assumedMarginalLik_def, h0,
          gaussianPDFReal_zero_var], deriv_const]
    rw [hz, hz, neg_zero]

private lemma fderiv_psi_normalUnknownVarLogLik {F : Type*} (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψ : ℝ) {lam : ℝ × F} (hv : 0 < lam.1)
    (y : ℝ × ℝ) : fderiv ℝ (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam y) ψ =
      ((y.1 - y.2 - 2 * ψ) / lam.1) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [normalUnknownVarLogLik_def]; dsimp only; rw [fderiv_normalMarginalLogLik_psi
    (Real.toNNReal_pos.mpr hv).ne' ν_assumed ψ lam.2 y, Real.coe_toNNReal lam.1 hv.le]

private lemma fderiv_lam_fderiv_psi_normalUnknownVarLogLik {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν_assumed : F → Measure ℝ) [∀ l, IsProbabilityMeasure (ν_assumed l)]
    (ψ : ℝ) {lam : ℝ × F} (hv : 0 < lam.1) (y : ℝ × ℝ) :
    fderiv ℝ (fun lam' : ℝ × F ↦ fderiv ℝ (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam' y) ψ)
        lam = (-(y.1 - y.2 - 2 * ψ) / lam.1 ^ 2) •
          ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (1 : ℝ →L[ℝ] ℝ)) := by
  have hev : (fun lam' : ℝ × F ↦ fderiv ℝ (fun ψ' ↦ normalUnknownVarLogLik ν_assumed ψ' lam' y) ψ)
      =ᶠ[𝓝 lam] fun lam' : ℝ × F ↦ ((y.1 - y.2 - 2 * ψ) * (lam'.1)⁻¹) • (1 : ℝ →L[ℝ] ℝ) := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hv] with lam' hlam'
    rw [fderiv_psi_normalUnknownVarLogLik ν_assumed ψ hlam' y, div_eq_mul_inv]
  have hd := (((hasDerivAt_inv hv.ne').const_mul (y.1 - y.2 - 2 * ψ)).comp_hasFDerivAt lam
    (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ F) lam)).smul_const
    (1 : ℝ →L[ℝ] ℝ)
  change HasFDerivAt (fun lam' : ℝ × F ↦ ((y.1 - y.2 - 2 * ψ) * (lam'.1)⁻¹) • (1 : ℝ →L[ℝ] ℝ))
    _ lam at hd; rw [hev.fderiv_eq, hd.fderiv]
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; apply ContinuousLinearMap.ext; intro w
  simp [smul_eq_mul]; ring

/-- Failure of a global parameter cut between `ψ` and `lam = (v, lam_γ)` when `v` is unknown. -/
theorem normalUnknownVar_not_hasParameterCut {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν_assumed : F → Measure ℝ) [∀ l, IsProbabilityMeasure (ν_assumed l)]
    {Ψ V : Set ℝ} {Λ_γ : Set F} (hΨ : Ψ.Nonempty) (hV : (V ∩ Set.Ioi (0 : ℝ)).Nonempty)
    (hΛ_γ : Λ_γ.Nonempty) : ¬ HasParameterCut (normalUnknownVarLogLik ν_assumed) Ψ (V ×ˢ Λ_γ) := by
  rcases hΨ with ⟨ψ, hψ⟩; rcases hV with ⟨v, hvV, hv0⟩; rcases hΛ_γ with ⟨lam_γ, hlam_γ⟩
  have hv_pos : 0 < v := Set.mem_Ioi.mp hv0; intro hcut
  have h0 := (hasParameterCut_iff _ _ _).mp hcut ψ hψ (v, lam_γ) ⟨hvV, hlam_γ⟩ (2 * ψ + 1, 0)
  rw [fderiv_lam_fderiv_psi_normalUnknownVarLogLik ν_assumed ψ hv_pos (2 * ψ + 1, 0)] at h0
  have hval := congrArg (fun T : ℝ × F →L[ℝ] (ℝ →L[ℝ] ℝ) ↦ T (1, 0) 1) h0
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    one_apply_eq_self, smul_eq_mul, mul_one, zero_apply] at hval
  rw [show -((2 * ψ + 1) - 0 - 2 * ψ) / v ^ 2 = -1 / v ^ 2 by ring] at hval
  exact (div_ne_zero (by norm_num) (pow_ne_zero 2 hv_pos.ne')) hval

private lemma normal_marginal_integral_affine_div {v_true : ℝ≥0} (hv_true : v_true ≠ 0)
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true] (ψ ψStar c : ℝ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2 - 2 * ψ) * c ∂(marginalPairMeasure ν_true (fun ψ' γ y₁ ↦
        gaussianPDFReal (γ + ψ') v_true y₁) (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀)
        ψStar) = 2 * (ψStar - ψ) * c := by
  simp_rw [show ∀ p : ℝ × ℝ, (p.1 - p.2 - 2 * ψ) * c =
    ((p.1 - p.2 - 2 * ψStar) + 2 * (ψStar - ψ)) * c from fun _ ↦ by ring]
  rw [marginal_integral_diff_func hv_true ν_true (g := fun d ↦ (d + 2 * (ψStar - ψ)) * c)
      ((measurable_id.add_const _).mul_const _) ψStar, integral_mul_const, integral_add
      ((memLp_sub_gaussian_prod v_true).integrable one_le_two) (integrable_const _),
    integral_sub_gaussian_prod v_true]; simp

/-- Exact expected `ψ`-score `((2(ψStar - ψ)) / v) • 1` under true variance `v_true ≠ 0`. -/
theorem normalUnknownVar_expectedScorePsi_eq {F : Type*} {v_true : ℝ≥0} (hv_true : v_true ≠ 0)
    (ν_true : Measure ℝ) [IsProbabilityMeasure ν_true] (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψ ψStar : ℝ) {lam : ℝ × F} (hv : 0 < lam.1) :
    expectedScorePsi (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') v_true y₁)
        (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀) ψStar)
      (normalUnknownVarLogLik ν_assumed) ψ lam = ((2 * (ψStar - ψ)) / lam.1) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [expectedScorePsi_def]; simp_rw [fderiv_psi_normalUnknownVarLogLik ν_assumed ψ hv,
    div_eq_mul_inv]
  rw [integral_smul_const, normal_marginal_integral_affine_div hv_true ν_true ψ ψStar lam.1⁻¹]

/-- Exact expected cross-partial derivative `𝔼_m[∇²_{ψλ} ℓ(ψ, (v, lam_γ))]` under `v_true ≠ 0`. -/
theorem normalUnknownVar_expectedCrossDeriv_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v_true : ℝ≥0} (hv_true : v_true ≠ 0) (ν_true : Measure ℝ)
    [IsProbabilityMeasure ν_true] (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψ ψStar : ℝ) {lam : ℝ × F} (hv : 0 < lam.1) :
    expectedCrossDeriv (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ')
        v_true y₁) (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀) ψStar)
      (normalUnknownVarLogLik ν_assumed) ψ lam = (-(2 * (ψStar - ψ)) / lam.1 ^ 2) •
        ((ContinuousLinearMap.fst ℝ ℝ F).smulRight (1 : ℝ →L[ℝ] ℝ)) := by
  rw [expectedCrossDeriv_def]; simp_rw [fderiv_lam_fderiv_psi_normalUnknownVarLogLik ν_assumed ψ hv]
  rw [integral_smul_const (𝕜 := ℝ) (f := fun y : ℝ × ℝ ↦ -(y.1 - y.2 - 2 * ψ) / lam.1 ^ 2)
    (c := (ContinuousLinearMap.fst ℝ ℝ F).smulRight (1 : ℝ →L[ℝ] ℝ))]; congr 1
  simp_rw [show ∀ p : ℝ × ℝ, -(p.1 - p.2 - 2 * ψ) / lam.1 ^ 2 = (p.1 - p.2 - 2 * ψ) *
    (-(lam.1 ^ 2)⁻¹) from fun _ ↦ by ring]
  rw [normal_marginal_integral_affine_div hv_true ν_true ψ ψStar (-(lam.1 ^ 2)⁻¹)]; ring

/-- Local parameter `m`-orthogonality `ψStar ⊥_m (Ioi 0 ×ˢ Λ_γ)` with unknown variance `v > 0`. -/
theorem normalUnknownVar_isLocalMOrthogonalPsi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v_true : ℝ≥0} (hv_true : v_true ≠ 0) (ν_true : Measure ℝ)
    [IsProbabilityMeasure ν_true] (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] (ψStar : ℝ) (Λ_γ : Set F) :
    IsLocalMOrthogonalPsi (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ')
        v_true y₁) (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀) ψStar)
      (normalUnknownVarLogLik ν_assumed) ψStar (Set.Ioi (0 : ℝ) ×ˢ Λ_γ) := by
  rw [isLocalMOrthogonalPsi_iff]; intro lam hlam
  rw [isMOrthogonalAt_iff, normalUnknownVar_expectedCrossDeriv_eq hv_true ν_true ν_assumed ψStar
    ψStar hlam.1]; simp [zero_smul]

/-- Normal matched-pairs consistency with unknown variance (`main.tex:463`): `ψStar ⊥_m Λ`,
`expectedScorePsi` vanishes at `ψStar`, and every score limit `(ψ₀, (v₀, lam_γ0))` gives
`ψ₀ = ψStar`. -/
theorem exNormalMP_unknownVariance_consistent {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v_true : ℝ≥0} (hv_true : v_true ≠ 0) (ν_true : Measure ℝ)
    [IsProbabilityMeasure ν_true] (ν_assumed : F → Measure ℝ)
    [∀ l, IsProbabilityMeasure (ν_assumed l)] {Ψ : Set ℝ} {Λ_γ : Set F} {ψ₀ ψStar : ℝ}
    {lam₀ : ℝ × F} (hlim : IsScoreLimit (marginalPairMeasure ν_true (fun ψ' γ y₁ ↦
        gaussianPDFReal (γ + ψ') v_true y₁) (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀)
        ψStar) (normalUnknownVarLogLik ν_assumed) Ψ (Set.Ioi (0 : ℝ) ×ˢ Λ_γ) ψ₀ lam₀) :
    let μ_pair := marginalPairMeasure ν_true (fun ψ' γ y₁ ↦ gaussianPDFReal (γ + ψ') v_true y₁)
      (fun ψ' γ y₀ ↦ gaussianPDFReal (γ - ψ') v_true y₀) ψStar
    IsLocalMOrthogonalPsi μ_pair (normalUnknownVarLogLik ν_assumed) ψStar
        (Set.Ioi (0 : ℝ) ×ˢ Λ_γ) ∧ (∀ lam ∈ Set.Ioi (0 : ℝ) ×ˢ Λ_γ,
        expectedScorePsi μ_pair (normalUnknownVarLogLik ν_assumed) ψStar lam = 0) ∧ ψ₀ = ψStar := by
  refine ⟨normalUnknownVar_isLocalMOrthogonalPsi hv_true ν_true ν_assumed ψStar Λ_γ, fun l hl ↦
    by rw [normalUnknownVar_expectedScorePsi_eq hv_true ν_true ν_assumed ψStar ψStar hl.1]; simp,
      ?_⟩
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨_, hlam₀, hscore, _⟩
  rw [normalUnknownVar_expectedScorePsi_eq hv_true ν_true ν_assumed ψ₀ ψStar hlam₀.1] at hscore
  have hval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hscore
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, zero_apply] at hval
  linarith [(div_eq_zero_iff.mp hval).resolve_right hlam₀.1.ne']

/-- Non-vacuity witness for `exNormalMP_unknownVariance_consistent` (`v_true = 1`,
`ν_true = N(0,1)`, `ψStar = 0`, `ν_assumed μ = Dirac μ`, score limit `(0, (2, 0))`). -/
theorem normalUnknownVar_scoreLimit_witness :
    let ν_assumed : ℝ → Measure ℝ := fun μ ↦ Measure.dirac μ
    let μ_pair := marginalPairMeasure (gaussianReal 0 1) (fun ψ γ y₁ ↦ gaussianPDFReal (γ + ψ)
      1 y₁) (fun ψ γ y₀ ↦ gaussianPDFReal (γ - ψ) 1 y₀) 0
    IsScoreLimit μ_pair (normalUnknownVarLogLik ν_assumed) Set.univ
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) 0 (2, 0) ∧
      IsLocalMOrthogonalPsi μ_pair (normalUnknownVarLogLik ν_assumed) 0
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧ ¬ HasParameterCut (normalUnknownVarLogLik ν_assumed)
        Set.univ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro ν_assumed μ_pair
  let μ₀ := gaussianReal (0 : ℝ) 1; let μ_s := normalPairSampleMeasure μ₀
  have hμs : μ_s = μ₀.prod (μ₀.prod μ₀) := normalPairSampleMeasure_def μ₀
  have hΦ := measurable_normalPairProj 0
  have hmap : μ_s.map (fun ω ↦ (normalY₁ 0 ω, normalY₀ 0 ω)) = μ_pair :=
    normalPairSampleMeasure_map_eq μ₀ 0
  have hprob : IsProbabilityMeasure μ_pair :=
    ⟨by rw [← hmap, Measure.map_apply hΦ MeasurableSet.univ]; simp⟩
  have hmem : MemLp (fun x : ℝ ↦ x) 2 μ₀ := memLp_id_gaussianReal 2
  have hG : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.1) 2 μ_s := hμs ▸ hmem.comp_fst _
  have hE1 : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) 2 μ_s := hμs ▸ (hmem.comp_fst _).comp_snd _
  have hE0 : MemLp (fun ω : ℝ × ℝ × ℝ ↦ ω.2.2) 2 μ_s := hμs ▸ (hmem.comp_snd _).comp_snd _
  have hFst_lp : MemLp Prod.fst 2 μ_pair := by
    rw [← hmap, memLp_map_measure_iff measurable_fst.aestronglyMeasurable hΦ.aemeasurable,
      show (Prod.fst ∘ fun ω : ℝ × ℝ × ℝ ↦ (normalY₁ 0 ω, normalY₀ 0 ω)) = fun ω ↦ ω.1 + ω.2.1
        from funext fun _ ↦ by simp]; exact hG.add hE1
  have hSnd_lp : MemLp Prod.snd 2 μ_pair := by
    rw [← hmap, memLp_map_measure_iff measurable_snd.aestronglyMeasurable hΦ.aemeasurable,
      show (Prod.snd ∘ fun ω : ℝ × ℝ × ℝ ↦ (normalY₁ 0 ω, normalY₀ 0 ω)) = fun ω ↦ ω.1 + ω.2.2
        from funext fun _ ↦ by simp]; exact hG.add hE0
  have h01 : ∫ y : ℝ × ℝ, y.1 ∂(μ₀.prod μ₀) = 0 := by
    rw [integral_prod _ ((hmem.comp_fst μ₀).integrable one_le_two)]
    simp [integral_const, μ₀, integral_id_gaussianReal]
  have h02 : ∫ y : ℝ × ℝ, y.2 ∂(μ₀.prod μ₀) = 0 := by
    rw [integral_prod _ ((hmem.comp_snd μ₀).integrable one_le_two)]
    simp [μ₀, integral_id_gaussianReal]
  have hmean1 : ∫ y : ℝ × ℝ, y.1 ∂μ_pair = 0 := by
    rw [← hmap, integral_map hΦ.aemeasurable measurable_fst.aestronglyMeasurable]
    simp only [normalY₁_apply, add_zero]
    rw [integral_add (hG.integrable one_le_two) (hE1.integrable one_le_two), hμs, integral_prod _
      (hμs ▸ hG.integrable one_le_two), integral_prod _ (hμs ▸ hE1.integrable one_le_two)]
    simp [h01, integral_const, μ₀, integral_id_gaussianReal]
  have hmean0 : ∫ y : ℝ × ℝ, y.2 ∂μ_pair = 0 := by
    rw [← hmap, integral_map hΦ.aemeasurable measurable_snd.aestronglyMeasurable]
    simp only [normalY₀_apply, sub_zero]
    rw [integral_add (hG.integrable one_le_two) (hE0.integrable one_le_two), hμs, integral_prod _
      (hμs ▸ hG.integrable one_le_two), integral_prod _ (hμs ▸ hE0.integrable one_le_two)]
    simp [h02, integral_const, μ₀, integral_id_gaussianReal]
  have hsq1 : ∫ y : ℝ × ℝ, y.1 ^ 2 ∂μ_pair = 2 := by
    rw [← variance_of_integral_eq_zero measurable_fst.aemeasurable hmean1,
      variance_fst_marginalPairMeasure_normal hmem 0, variance_id_gaussianReal]; norm_num
  have hsq0 : ∫ y : ℝ × ℝ, y.2 ^ 2 ∂μ_pair = 2 := by
    rw [← variance_of_integral_eq_zero measurable_snd.aemeasurable hmean0,
      variance_snd_marginalPairMeasure_normal hmem 0, variance_id_gaussianReal]; norm_num
  have hfd_lam : ∀ y : ℝ × ℝ,
      fderiv ℝ (fun lam' : ℝ × ℝ ↦ normalUnknownVarLogLik ν_assumed 0 lam' y) (2, 0) =
        (-1 / 2 + (y.1 ^ 2 + y.2 ^ 2) / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((y.1 + y.2) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := fun y ↦ by
    have hev : (fun lam' : ℝ × ℝ ↦ normalUnknownVarLogLik ν_assumed 0 lam' y) =ᶠ[𝓝 (2, 0)]
        fun lam' : ℝ × ℝ ↦ (-Real.log (2 * Real.pi * lam'.1) - (y.1 ^ 2 + y.2 ^ 2) / 2 *
          (lam'.1)⁻¹) + (-lam'.2 ^ 2 + lam'.2 * (y.1 + y.2)) * (lam'.1)⁻¹ := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (by norm_num : (0 : ℝ) < 2)]
        with l hl; rw [normalUnknownVarLogLik_eq ν_assumed 0 hl y]
      simp only [ν_assumed, integral_dirac, Real.log_exp, sub_zero, add_zero]; ring
    have hdv : HasDerivAt (fun v : ℝ ↦ -Real.log (2 * Real.pi * v) -
        (y.1 ^ 2 + y.2 ^ 2) / 2 * v⁻¹) (-1 / 2 + (y.1 ^ 2 + y.2 ^ 2) / 8) 2 :=
      (((((hasDerivAt_id' (2 : ℝ)).const_mul (2 * Real.pi)).log (by positivity)).neg).sub
        ((hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).const_mul ((y.1 ^ 2 + y.2 ^ 2) / 2))
        ).congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
    have hdnum : HasDerivAt (fun μ : ℝ ↦ -μ ^ 2 + μ * (y.1 + y.2)) (y.1 + y.2) 0 :=
      (((hasDerivAt_pow 2 (0 : ℝ)).neg).add ((hasDerivAt_id' (0 : ℝ)).mul_const (y.1 + y.2))
        ).congr_deriv (by ring)
    have hfull := (hdv.comp_hasFDerivAt (2, 0) (hasFDerivAt_fst : HasFDerivAt Prod.fst
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (2, 0))).fun_add ((hdnum.comp_hasFDerivAt (2, 0)
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (2, 0))).fun_mul
      ((hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).comp_hasFDerivAt (2, 0)
        (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (2, 0))))
    change HasFDerivAt (fun lam' : ℝ × ℝ ↦ (-Real.log (2 * Real.pi * lam'.1) -
      (y.1 ^ 2 + y.2 ^ 2) / 2 * (lam'.1)⁻¹) + (-lam'.2 ^ 2 + lam'.2 * (y.1 + y.2)) *
      (lam'.1)⁻¹) _ (2, 0) at hfull
    rw [hev.fderiv_eq, hfull.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
  have hscore_psi : expectedScorePsi μ_pair (normalUnknownVarLogLik ν_assumed) 0 (2, 0) = 0 := by
    rw [normalUnknownVar_expectedScorePsi_eq one_ne_zero μ₀ ν_assumed 0 0 (by norm_num)]; simp
  have hscore_lam : expectedScoreLambda μ_pair (normalUnknownVarLogLik ν_assumed) 0 (2, 0) = 0 := by
    rw [expectedScoreLambda_def]; simp_rw [hfd_lam]
    have hI1 := hFst_lp.integrable_sq; have hI2 := hSnd_lp.integrable_sq
    have hJ1 := hFst_lp.integrable one_le_two; have hJ2 := hSnd_lp.integrable one_le_two
    have hint1 : Integrable (fun y : ℝ × ℝ ↦
        (-1 / 2 + (y.1 ^ 2 + y.2 ^ 2) / 8) • ContinuousLinearMap.fst ℝ ℝ ℝ) μ_pair :=
      ((integrable_const (-1 / 2 : ℝ)).add ((hI1.add hI2).div_const 8)).smul_const _
    have hint2 : Integrable (fun y : ℝ × ℝ ↦ ((y.1 + y.2) / 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) μ_pair := (((hJ1.add hJ2).div_const 2).smul_const _)
    rw [integral_add hint1 hint2, integral_smul_const, integral_smul_const,
      integral_add (f := fun _ ↦ (-1 / 2 : ℝ)) (g := fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) / 8)
        (integrable_const _) ((hI1.add hI2).div_const 8), integral_const, integral_div,
      integral_add (f := fun y : ℝ × ℝ ↦ y.1 ^ 2) (g := fun y : ℝ × ℝ ↦ y.2 ^ 2) hI1 hI2,
      hsq1, hsq0, integral_div, integral_add (f := fun y : ℝ × ℝ ↦ y.1)
        (g := fun y : ℝ × ℝ ↦ y.2) hJ1 hJ2, hmean1, hmean0]; norm_num
  refine ⟨(isScoreLimit_iff _ _ _ _ _ _).mpr ⟨Set.mem_univ _, ⟨by norm_num, Set.mem_univ _⟩,
    hscore_psi, hscore_lam⟩, normalUnknownVar_isLocalMOrthogonalPsi one_ne_zero μ₀ ν_assumed 0
    Set.univ, normalUnknownVar_not_hasParameterCut ν_assumed ⟨0, Set.mem_univ _⟩ ⟨1, one_pos,
    one_pos⟩ ⟨0, Set.mem_univ _⟩⟩

end UnknownVariance

end

end Papers.arxiv_2402_05708
