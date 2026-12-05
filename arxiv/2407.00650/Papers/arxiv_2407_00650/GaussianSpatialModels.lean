module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Pic, Clément Dombry, Philippe
   Naveau, Maxime Taillardat, "Proper Scoring Rules for Multivariate Probabilistic Forecasts
   based on Aggregation and Transformation", arXiv:2407.00650 (v1),
   https://arxiv.org/abs/2407.00650v1, DOI: https://doi.org/10.5194/ascmo-11-23-2025. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2407_00650.SpatialDefs
public import Papers.arxiv_2407_00650.UnivariateScores
public import TauCeti.Probability.Distributions.StudentT.Basic
import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.StudentT.Moments
import TauCeti.Probability.Quantile.Map

/-!
# Spatial Gaussian Random Fields, Marginals Rankings, Anisotropy, and Nugget Smoothing

This module formalizes the spatial random field models and analytical verification properties
from Section 5 of Pic, Dombry, Naveau, and Taillardat, *Proper Scoring Rules for Multivariate
Probabilistic Forecasts based on Aggregation and Transformation* (`arXiv:2407.00650v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_00650.isProbabilityMeasure_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.mem_probMomentClass_powerExpGaussianField`,
  `Papers.arxiv_2407_00650.map_siteProj_powerExpGaussianField`, and
  `Papers.arxiv_2407_00650.tauCeti_covMatrix_powerExpGaussianField`: finite-moment, marginal,
  mean, and covariance properties of power-exponential Gaussian random fields.
* `Papers.arxiv_2407_00650.uniformMarginalScore`, `Papers.arxiv_2407_00650.simIdealForecast`,
  `Papers.arxiv_2407_00650.simBiasedForecast`,
  `Papers.arxiv_2407_00650.simOverdispersedForecast`,
  `Papers.arxiv_2407_00650.simUnderdispersedForecast`,
  `Papers.arxiv_2407_00650.simStudentMarginal`, `Papers.arxiv_2407_00650.simStudentField`,
  `Papers.arxiv_2407_00650.tauCeti_covMatrix_simStudentField`,
  `Papers.arxiv_2407_00650.expectedScore_agg_univariateSE_zero_mean_eq`,
  `Papers.arxiv_2407_00650.expectedScore_agg_univariateSE_ideal_lt_biased`,
  `Papers.arxiv_2407_00650.expectedScore_univariateDSS_biased_lt_simStudentField`, and
  `Papers.arxiv_2407_00650.isEfficientForecast_agg_quantileScore_half_simStudentField`:
  competing marginal forecasts (including the concrete $\mathrm{df}=5$ Student-$t$ marginal and
  correlated scale-mixture spatial field), analytical squared-error and Dawid–Sebastiani
  rankings, and median efficiency.
* `Papers.arxiv_2407_00650.simSmallRangeForecast`,
  `Papers.arxiv_2407_00650.simLargeRangeForecast`,
  `Papers.arxiv_2407_00650.simUnderSmoothForecast`,
  `Papers.arxiv_2407_00650.simOverSmoothForecast`,
  `Papers.arxiv_2407_00650.mem_probMomentClass_patchesForecasts`, and
  `Papers.arxiv_2407_00650.expectedScore_uniformMarginalScore_patchesForecasts`: range- and
  smoothness-misspecified Gaussian forecasts and their marginal indistinguishability.
* `Papers.arxiv_2407_00650.anisotropyMatrix`, `Papers.arxiv_2407_00650.literalAnisotropicQuad`,
  `Papers.arxiv_2407_00650.literalAnisotropicCovMatrix`,
  `Papers.arxiv_2407_00650.not_posSemidef_literalAnisotropicCovMatrix_largeAngle`,
  `Papers.arxiv_2407_00650.literalAnisotropicCovMatrix_isotropic_ratio_ne_powerExpCovMatrix`,
  `Papers.arxiv_2407_00650.anisotropicNorm`,
  `Papers.arxiv_2407_00650.repairedAnisotropicCovMatrix`,
  `Papers.arxiv_2407_00650.posSemidef_repairedAnisotropicCovMatrix`,
  `Papers.arxiv_2407_00650.anisotropicNorm_one_eq_norm`,
  `Papers.arxiv_2407_00650.anisotropicGaussianField`,
  `Papers.arxiv_2407_00650.invNormWeights`, `Papers.arxiv_2407_00650.invAnisoWeights`,
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialVariogramScore_invNormWeights`, and
  `Papers.arxiv_2407_00650.isProperScoringRule_spatialVariogramScore_invAnisoWeights`: geometric
  anisotropy, erratum counterexamples, repaired seminorm covariance, isotropic recovery, competing
  anisotropic forecasts, and inverse-distance variogram weight schemes.
* `Papers.arxiv_2407_00650.additiveNoisedField`,
  `Papers.arxiv_2407_00650.multiplicativeNoisedCovMatrix`,
  `Papers.arxiv_2407_00650.posSemidef_multiplicativeNoisedCovMatrix`,
  `Papers.arxiv_2407_00650.multiplicativeNoisedField`,
  `Papers.arxiv_2407_00650.variance_patchMean_eq_div_card`, and
  `Papers.arxiv_2407_00650.variance_patchMean_strictAnti_card`: nugget-noised Gaussian field
  models and $1 / |P|$ variance smoothing of spatial patch means.

## Source correspondence

* Section 5, Eq. (20) (`\label{eq:obs_simu}`, lines 499–504): power-exponential Gaussian field
  API.
* Section 5.1 (lines 550–568): competing marginal forecasts, concrete Student-$t$ forecast, SE/DSS
  rankings, and median efficiency.
* Section 5.2 (lines 572–579): range- and smoothness-misspecified Gaussian forecasts and marginal
  indistinguishability.
* Section 5.3 (lines 626–666): geometric anisotropy model, errata counterexamples, repair, and
  inverse-distance variogram weight schemes.
* Section 5.4 (lines 690–710): additive/multiplicative nugget models and patch variance reduction.

## Formalization Notes

* Section 5.3 (line 633) prints $\|s - s'\|_A = (s - s')^\top A (s - s')$ inside
  $\exp(-\|s - s'\|_A / \lambda_0)$. That signed quadratic form is neither positive semidefinite
  at $\lambda_0 = 3, \rho_0 = 2, \theta_{\mathrm{large}} = \pi / 2$ on `Grid2D 20`
  (`not_posSemidef_literalAnisotropicCovMatrix_largeAngle`) nor equal to the isotropic model at
  $\rho = 1, \theta_0 = \pi / 4$
  (`literalAnisotropicCovMatrix_isotropic_ratio_ne_powerExpCovMatrix`). Replacing $(s - s')^\top A
  (s - s')$ by $\|A(s - s')\|_2$ (`anisotropicNorm`) restores positive semidefiniteness for all
  $\lambda > 0$ (`posSemidef_repairedAnisotropicCovMatrix`) and exact isotropic recovery at
  $\rho = 1$ (`repairedAnisotropicCovMatrix_isotropic_eq_powerExpCovMatrix`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00650

/-! ### Section 5, Eq. (20): Power-Exponential Gaussian Random Field Properties -/

section PowerExpGaussianProperties

private theorem siteProj_eq_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι) :
    siteProj s = fun x : EuclideanSpace ℝ ι ↦ ⟪EuclideanSpace.single s (1 : ℝ), x⟫ := by
  ext x; simp [siteProj_apply, EuclideanSpace.inner_single_left]

private theorem inner_single_toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s : ι) :
    ⟪EuclideanSpace.single s (1 : ℝ), M.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))⟫ =
      M s s := by
  have hmul : (M.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))).ofLp =
      M.mulVec (EuclideanSpace.single s (1 : ℝ)).ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) M (EuclideanSpace.single s (1 : ℝ))
  simp only [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [show (M.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))) s =
    (M.toEuclideanLin (EuclideanSpace.single s (1 : ℝ))).ofLp s from rfl, hmul,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Every `powerExpGaussianField` is a Gaussian measure on `EuclideanSpace ℝ (Grid2D d)`. -/
instance isGaussian_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ lam β : ℝ) : IsGaussian (powerExpGaussianField μ σ lam β) := by
  rw [powerExpGaussianField_def]; infer_instance

/-- Every `powerExpGaussianField` is a probability measure on `EuclideanSpace ℝ (Grid2D d)`. -/
instance isProbabilityMeasure_powerExpGaussianField {d : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D d)) (σ lam β : ℝ) :
    IsProbabilityMeasure (powerExpGaussianField μ σ lam β) := inferInstance

/-- By Fernique's theorem, `powerExpGaussianField μ σ lam β` belongs to `probMomentClass p` for
every finite exponent `p ≠ ∞`. -/
theorem mem_probMomentClass_powerExpGaussianField {d : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D d)) (σ lam β : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    powerExpGaussianField μ σ lam β ∈ probMomentClass p (EuclideanSpace ℝ (Grid2D d)) :=
  ⟨inferInstance, IsGaussian.memLp_id _ p hp⟩

/-- Univariate marginal distribution of `powerExpGaussianField`: for $\lambda > 0$ and
$\beta \in (0, 2]$, projecting at site `s` yields $\mathcal{N}(\mu_s, \sigma^2)$. -/
theorem map_siteProj_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s : Grid2D d) :
    (powerExpGaussianField μ σ lam β).map (siteProj s) =
      gaussianReal (μ s) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [powerExpGaussianField_def, siteProj_eq_inner_single s,
    TauCeti.Probability.map_inner_multivariateGaussian μ _
      (posSemidef_powerExpCovMatrix d σ hlam hβ₀ hβ₂),
    inner_single_toEuclideanLin_single, powerExpCovMatrix_diag σ lam hβ₀ s,
    Real.toNNReal_of_nonneg (sq_nonneg σ)]
  simp [EuclideanSpace.inner_single_left]

/-- Coordinatewise expectation of `powerExpGaussianField μ σ lam β` recovers `μ s`. -/
theorem integral_siteProj_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ lam β : ℝ) (s : Grid2D d) :
    ∫ x, x s ∂(powerExpGaussianField μ σ lam β) = μ s :=
  powerExpGaussianField_def μ σ lam β ▸ TauCeti.Probability.integral_eval_multivariateGaussian μ _ s

/-- Covariance matrix recovery for `powerExpGaussianField` when $\lambda > 0$ and
$\beta \in (0, 2]$. -/
theorem tauCeti_covMatrix_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    TauCeti.covMatrix (powerExpGaussianField μ σ lam β) = powerExpCovMatrix d σ lam β :=
  powerExpGaussianField_def μ σ lam β ▸ TauCeti.Probability.covMatrix_multivariateGaussian μ
    (posSemidef_powerExpCovMatrix d σ hlam hβ₀ hβ₂)

/-- Pairwise site covariance of `powerExpGaussianField` equals `powerExpCovMatrix d σ lam β s s'`
when $\lambda > 0$ and $\beta \in (0, 2]$. -/
theorem covariance_siteProj_powerExpGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (σ : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s s' : Grid2D d) :
    covariance (siteProj s) (siteProj s') (powerExpGaussianField μ σ lam β) =
      powerExpCovMatrix d σ lam β s s' := by
  have hcov := congr_fun (congr_fun
    (tauCeti_covMatrix_powerExpGaussianField μ σ hlam hβ₀ hβ₂) s) s'
  rw [TauCeti.covMatrix_apply] at hcov
  rwa [funext (siteProj_def s), funext (siteProj_def s')]

end PowerExpGaussianProperties

/-! ### Section 5.1: Competing Marginal Forecasts and Analytical Score Rankings -/

section MarginalsExperiment

/-- Uniformly weighted aggregation of a univariate scoring rule `S` across `Grid2D d`. -/
noncomputable def uniformMarginalScore (d : ℕ) (S : ScoringRule ℝ) :
    ScoringRule (EuclideanSpace ℝ (Grid2D d)) :=
  aggregateTransformScoringRule Finset.univ
    (fun _ : Grid2D d ↦ ((Fintype.card (Grid2D d) : ℝ))⁻¹) siteProj S

/-- Unfolding lemma for `uniformMarginalScore`. -/
theorem uniformMarginalScore_def (d : ℕ) (S : ScoringRule ℝ) :
    uniformMarginalScore d S = aggregateTransformScoringRule Finset.univ
      (fun _ : Grid2D d ↦ ((Fintype.card (Grid2D d) : ℝ))⁻¹) siteProj S := by rfl

/-- Pointwise evaluation of `uniformMarginalScore`. -/
@[grind =]
theorem uniformMarginalScore_apply (d : ℕ) (S : ScoringRule ℝ)
    (F : Measure (EuclideanSpace ℝ (Grid2D d))) (y : EuclideanSpace ℝ (Grid2D d)) :
    uniformMarginalScore d S F y =
      ∑ s : Grid2D d, ((Fintype.card (Grid2D d) : ℝ))⁻¹ * S (F.map (siteProj s)) (y s) := by
  simp [uniformMarginalScore_def]

/-- When every site marginal pair `(F_s, G_s)` has expected score `v` on `Grid2D d` (`0 < d`), the
expected `uniformMarginalScore d S` equals `v`. -/
theorem expectedScore_uniformMarginalScore_of_const {d : ℕ} (hd : 0 < d) {S : ScoringRule ℝ}
    {F G : Measure (EuclideanSpace ℝ (Grid2D d))} {v : ℝ}
    (hint : ∀ s : Grid2D d, Integrable (S (F.map (siteProj s))) (G.map (siteProj s)))
    (hval : ∀ s : Grid2D d, expectedScore S (F.map (siteProj s)) (G.map (siteProj s)) = v) :
    expectedScore (uniformMarginalScore d S) F G = v := by
  rw [uniformMarginalScore_def, expectedScore_aggregateTransformScoringRule
    (fun s _ ↦ measurable_siteProj s) (fun s _ ↦ hint s)]
  have hpos : 0 < Fintype.card (Grid2D d) := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hd hd
  have hcard : (Fintype.card (Grid2D d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul]

/-- Reference isotropic Gaussian observation and ideal forecast ($\sigma_0 = 1, \lambda_0 = 3,
\beta_0 = 1$). -/
noncomputable def simIdealForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 1 3 1

/-- Unfolding lemma for `simIdealForecast`. -/
theorem simIdealForecast_def (d : ℕ) :
    simIdealForecast d = powerExpGaussianField 0 1 3 1 := by rfl

/-- Biased Gaussian forecast with constant site mean `c` and $\sigma = 1, \lambda = 3,
\beta = 1$. -/
noncomputable def simBiasedForecast (d : ℕ) (c : ℝ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField (WithLp.toLp 2 fun _ ↦ c) 1 3 1

/-- Unfolding lemma for `simBiasedForecast`. -/
theorem simBiasedForecast_def (d : ℕ) (c : ℝ) :
    simBiasedForecast d c = powerExpGaussianField (WithLp.toLp 2 fun _ ↦ c) 1 3 1 := by rfl

/-- Overdispersed zero-mean Gaussian forecast ($\sigma = 7 / 5 = 1.4, \lambda = 3, \beta = 1$). -/
noncomputable def simOverdispersedForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 (7 / 5) 3 1

/-- Unfolding lemma for `simOverdispersedForecast`. -/
theorem simOverdispersedForecast_def (d : ℕ) :
    simOverdispersedForecast d = powerExpGaussianField 0 (7 / 5) 3 1 := by rfl

/-- Underdispersed zero-mean Gaussian forecast ($\sigma = 2 / 3, \lambda = 3, \beta = 1$). -/
noncomputable def simUnderdispersedForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 (2 / 3) 3 1

/-- Unfolding lemma for `simUnderdispersedForecast`. -/
theorem simUnderdispersedForecast_def (d : ℕ) :
    simUnderdispersedForecast d = powerExpGaussianField 0 (2 / 3) 3 1 := by rfl

/-- Univariate site marginal of `simIdealForecast d` is $\mathcal{N}(0, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simIdealForecast {d : ℕ} (s : Grid2D d) :
    (simIdealForecast d).map (siteProj s) = gaussianReal 0 1 := by
  rw [simIdealForecast_def,
    map_siteProj_powerExpGaussianField _ 1 (by norm_num) zero_lt_one one_le_two s]; simp

/-- Univariate site marginal of `simBiasedForecast d c` is $\mathcal{N}(c, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simBiasedForecast {d : ℕ} (c : ℝ) (s : Grid2D d) :
    (simBiasedForecast d c).map (siteProj s) = gaussianReal c 1 := by
  rw [simBiasedForecast_def,
    map_siteProj_powerExpGaussianField _ 1 (by norm_num) zero_lt_one one_le_two s]; simp

/-- Univariate site marginal of `simOverdispersedForecast d` is $\mathcal{N}(0, (7/5)^2)$. -/
@[simp, grind =]
theorem map_siteProj_simOverdispersedForecast {d : ℕ} (s : Grid2D d) :
    (simOverdispersedForecast d).map (siteProj s) =
      gaussianReal 0 (NNReal.mk ((7 / 5 : ℝ) ^ 2) (sq_nonneg _)) := by
  rw [simOverdispersedForecast_def,
    map_siteProj_powerExpGaussianField _ (7 / 5) (by norm_num) zero_lt_one one_le_two s]; simp

/-- Univariate site marginal of `simUnderdispersedForecast d` is $\mathcal{N}(0, (2/3)^2)$. -/
@[simp, grind =]
theorem map_siteProj_simUnderdispersedForecast {d : ℕ} (s : Grid2D d) :
    (simUnderdispersedForecast d).map (siteProj s) =
      gaussianReal 0 (NNReal.mk ((2 / 3 : ℝ) ^ 2) (sq_nonneg _)) := by
  rw [simUnderdispersedForecast_def,
    map_siteProj_powerExpGaussianField _ (2 / 3) (by norm_num) zero_lt_one one_le_two s]; simp

/-- Every forecast `F ∈ probMomentClass 1 _` whose 1D marginals all have mean `0` achieves expected
aggregated squared error `1` under `simIdealForecast d` (`0 < d`), matching `simIdealForecast`,
`simOverdispersedForecast`, and `simUnderdispersedForecast`. -/
theorem expectedScore_agg_univariateSE_zero_mean_eq {d : ℕ} (hd : 0 < d)
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
    (hmean : ∀ s : Grid2D d, mean1D (F.map (siteProj s)) = 0) :
    expectedScore (uniformMarginalScore d univariateSE) F (simIdealForecast d) = 1 ∧
      expectedScore (uniformMarginalScore d univariateSE) (simIdealForecast d)
        (simIdealForecast d) = 1 ∧
      expectedScore (uniformMarginalScore d univariateSE) (simOverdispersedForecast d)
        (simIdealForecast d) = 1 ∧
      expectedScore (uniformMarginalScore d univariateSE) (simUnderdispersedForecast d)
        (simIdealForecast d) = 1 := by
  have hzero : ∀ {H : Measure (EuclideanSpace ℝ (Grid2D d))},
      H ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)) →
      (∀ s : Grid2D d, mean1D (H.map (siteProj s)) = 0) →
      expectedScore (uniformMarginalScore d univariateSE) H (simIdealForecast d) = 1 := by
    intro H _ hH
    refine expectedScore_uniformMarginalScore_of_const hd (fun _ ↦ by
      rw [map_siteProj_simIdealForecast]
      exact integrable_univariateSE _ (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top))
      fun s ↦ by
        rw [map_siteProj_simIdealForecast, expectedScore_univariateSE _
          (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top), hH s, mean1D_gaussianReal,
          variance_id_gaussianReal]; norm_num
  have hm := fun {μ σ lam β} ↦ mem_probMomentClass_powerExpGaussianField (d := d) μ σ lam β
    ENNReal.one_ne_top
  exact ⟨hzero hF hmean, hzero (by rw [simIdealForecast_def]; exact hm) (fun _ ↦ by simp),
    hzero (by rw [simOverdispersedForecast_def]; exact hm) (fun _ ↦ by simp),
    hzero (by rw [simUnderdispersedForecast_def]; exact hm) (fun _ ↦ by simp)⟩

/-- For `0 < d` and any nonzero bias `c ≠ 0`, `simIdealForecast d` achieves strictly smaller
expected aggregated `univariateSE` than `simBiasedForecast d c` (including on `Grid2D 20` at
`c = 255 / 1000`). -/
theorem expectedScore_agg_univariateSE_ideal_lt_biased {d : ℕ} (hd : 0 < d) {c : ℝ}
    (hc : c ≠ 0) :
    expectedScore (uniformMarginalScore d univariateSE) (simIdealForecast d)
        (simIdealForecast d) <
      expectedScore (uniformMarginalScore d univariateSE) (simBiasedForecast d c)
        (simIdealForecast d) := by
  have hm : simIdealForecast d ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)) :=
    simIdealForecast_def d ▸ mem_probMomentClass_powerExpGaussianField _ _ _ _ ENNReal.one_ne_top
  have hbias : expectedScore (uniformMarginalScore d univariateSE) (simBiasedForecast d c)
      (simIdealForecast d) = c ^ 2 + 1 :=
    expectedScore_uniformMarginalScore_of_const hd (fun _ ↦ by
      rw [map_siteProj_simIdealForecast]
      exact integrable_univariateSE _ (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top))
      fun s ↦ by
        rw [map_siteProj_simBiasedForecast, map_siteProj_simIdealForecast,
          expectedScore_univariateSE _ (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top),
          mean1D_gaussianReal, mean1D_gaussianReal, variance_id_gaussianReal]; norm_num
  rw [(expectedScore_agg_univariateSE_zero_mean_eq hd hm (fun _ ↦ by simp)).1, hbias]
  linarith [sq_pos_of_ne_zero hc]

/-- Closed-form expected univariate Dawid–Sebastiani score of any 1D forecast `F ∈ probMomentClass
2 ℝ` with mean `c` and positive standard deviation `σ` evaluated under $\mathcal{N}(0, 1)$. -/
theorem expectedScore_univariateDSS_against_stdNormal {F : Measure ℝ}
    (hF : F ∈ probMomentClass 2 ℝ) {c σ : ℝ} (hmean : mean1D F = c) (hstd : stdDev1D F = σ)
    (hσ : 0 < σ) :
    expectedScore univariateDSS F (gaussianReal 0 1) =
      (c ^ 2 + 1) / σ ^ 2 + 2 * Real.log σ := by
  have hvar : variance id F = σ ^ 2 := by rw [← sq_stdDev1D F, hstd]
  have hG2 := gaussianReal_mem_posVarMomentClass2 0 one_pos
  have hdiv := scoreDivergence_univariateDSS
    (⟨hF, hvar ▸ sq_pos_of_pos hσ⟩ : F ∈ posVarMomentClass2) hG2
  rw [scoreDivergence_def, scoreEntropy_univariateDSS hG2, stdDev1D_def,
    variance_id_gaussianReal, NNReal.coe_one, Real.sqrt_one, Real.log_one, mul_zero, add_zero,
    hmean, mean1D_gaussianReal, sub_zero, hvar, Real.log_div one_ne_zero (pow_ne_zero 2 hσ.ne'),
    Real.log_one, zero_sub, Real.log_pow, Nat.cast_ofNat] at hdiv
  rw [add_div]; linarith

private theorem log_bound_inv_sub_one {σ : ℝ} (hσ : 0 < σ) : 1 - σ⁻¹ ≤ Real.log σ := by
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hσ); rw [Real.log_inv] at hle; linarith

private theorem mem_probMomentClass_map_siteProj {d : ℕ} {p : ℝ≥0∞}
    {H : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hH : H ∈ probMomentClass p (EuclideanSpace ℝ (Grid2D d))) (s : Grid2D d) :
    H.map (siteProj s) ∈ probMomentClass p ℝ := by
  refine ⟨map_mem_probClass (siteProj s) hH.1, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_siteProj s).aemeasurable,
    funext (siteProj_def s)]
  exact hH.2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj s)

private theorem expectedScore_agg_dss_eq {d : ℕ} (hd : 0 < d)
    {H : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hH : H ∈ probMomentClass 2 (EuclideanSpace ℝ (Grid2D d))) {c σ : ℝ} (hσ : 0 < σ)
    (hm : ∀ s : Grid2D d, mean1D (H.map (siteProj s)) = c)
    (hsd : ∀ s : Grid2D d, stdDev1D (H.map (siteProj s)) = σ) :
    expectedScore (uniformMarginalScore d univariateDSS) H (simIdealForecast d) =
      (c ^ 2 + 1) / σ ^ 2 + 2 * Real.log σ := by
  refine expectedScore_uniformMarginalScore_of_const hd (fun s ↦ by
    rw [map_siteProj_simIdealForecast]
    have hF2 : H.map (siteProj s) ∈ posVarMomentClass2 :=
      ⟨mem_probMomentClass_map_siteProj hH s, by
        rw [← sq_stdDev1D, hsd s]; exact sq_pos_of_pos hσ⟩
    exact integrable_univariateDSS hF2 (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top))
    fun s ↦ by
      rw [map_siteProj_simIdealForecast]
      exact expectedScore_univariateDSS_against_stdNormal (mem_probMomentClass_map_siteProj hH s)
        (hm s) (hsd s) hσ

/-- Analytical Dawid–Sebastiani ranking on `Grid2D 20` (and any `Grid2D d` with `0 < d`): at bias
$c = 255 / 1000$, overdispersed $\sigma_{\mathrm{over}} = 7 / 5$, underdispersed
$\sigma_{\mathrm{under}} = 2 / 3$, and any zero-mean Student-$t$-variance forecast
`F_stu ∈ probMomentClass 2 _` whose site marginals have standard deviation $\sigma_t = 745 / 1000$,
the biased forecast achieves strictly smaller expected aggregated `univariateDSS` than all three
dispersion-misspecified competitors (while remaining strictly above `simIdealForecast`). -/
theorem expectedScore_univariateDSS_biased_lt_competitors {d : ℕ} (hd : 0 < d)
    {F_stu : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hstu : F_stu ∈ probMomentClass 2 (EuclideanSpace ℝ (Grid2D d)))
    (hstu_mean : ∀ s : Grid2D d, mean1D (F_stu.map (siteProj s)) = 0)
    (hstu_std : ∀ s : Grid2D d, stdDev1D (F_stu.map (siteProj s)) = 745 / 1000) :
    let S := uniformMarginalScore d univariateDSS
    let G := simIdealForecast d
    let F_bias := simBiasedForecast d (255 / 1000)
    expectedScore S G G < expectedScore S F_bias G ∧
      expectedScore S F_bias G < expectedScore S (simOverdispersedForecast d) G ∧
      expectedScore S F_bias G < expectedScore S (simUnderdispersedForecast d) G ∧
      expectedScore S F_bias G < expectedScore S F_stu G := by
  dsimp only
  have hm2 : ∀ {μ σ lam β}, powerExpGaussianField (d := d) μ σ lam β ∈
      probMomentClass 2 (EuclideanSpace ℝ (Grid2D d)) :=
    fun {_ _ _ _} ↦ mem_probMomentClass_powerExpGaussianField _ _ _ _ ENNReal.ofNat_ne_top
  rw [expectedScore_agg_dss_eq hd (by rw [simIdealForecast_def]; exact hm2) (c := 0) (σ := 1)
      zero_lt_one (fun _ ↦ by simp) (fun _ ↦ by simp),
    expectedScore_agg_dss_eq hd (by rw [simBiasedForecast_def]; exact hm2) (c := 255 / 1000)
      (σ := 1) zero_lt_one (fun _ ↦ by simp) (fun _ ↦ by simp),
    expectedScore_agg_dss_eq hd (by rw [simOverdispersedForecast_def]; exact hm2) (c := 0)
      (σ := 7 / 5) (by norm_num) (fun _ ↦ by simp)
      (fun _ ↦ by simp [NNReal.coe_mk, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]),
    expectedScore_agg_dss_eq hd (by rw [simUnderdispersedForecast_def]; exact hm2) (c := 0)
      (σ := 2 / 3) (by norm_num) (fun _ ↦ by simp)
      (fun _ ↦ by simp [NNReal.coe_mk, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]),
    expectedScore_agg_dss_eq hd hstu (c := 0) (σ := 745 / 1000) (by norm_num) hstu_mean hstu_std,
    Real.log_one]
  exact ⟨by norm_num, by linarith [log_bound_inv_sub_one (by norm_num : (0 : ℝ) < 7 / 5)],
    by linarith [log_bound_inv_sub_one (by norm_num : (0 : ℝ) < 2 / 3)],
    by linarith [log_bound_inv_sub_one (by norm_num : (0 : ℝ) < 745 / 1000)]⟩

/-- The median of any 1D Gaussian distribution `gaussianReal m v` equals its mean `m`. -/
@[simp, grind =]
theorem median1D_gaussianReal (m : ℝ) (v : ℝ≥0) : median1D (gaussianReal m v) = m := by
  rw [median1D_def, TauCeti.Probability.quantile_gaussianReal m v ⟨by norm_num, by norm_num⟩,
    show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, Real.erfInv_zero, mul_zero, add_zero]

private theorem measureReal_Iic_add_Ioo (ν : Measure ℝ) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    ν.real (Set.Iic (-r)) + ν.real (Set.Ioo (-r) r) = ν.real (Set.Iio r) := by
  have hd : Disjoint (Set.Iic (-r)) (Set.Ioo (-r) r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
  rw [← measureReal_union hd measurableSet_Ioo, Set.Iic_union_Ioo_eq_Iio (by linarith)]

/-- Any 1D probability measure `ν` symmetric around `0` (`ν.map Neg.neg = ν`) that assigns
positive mass to every open interval `(-r, r)` (`r > 0`) has median `median1D ν = 0`. -/
theorem median1D_eq_zero_of_symmetric {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) (hpos : ∀ r : ℝ, 0 < r → ν (Set.Ioo (-r) r) ≠ 0) :
    median1D ν = 0 := by
  rw [median1D_def]
  have hneg : ν.quantile (1 / 2) = -ν.upperQuantile (1 / 2) := by
    have hq := Measure.quantile_neg (μ := ν) (t := 1 / 2) (by norm_num) (by norm_num)
    rw [Measure.neg_def, hsym] at hq; convert hq using 2; norm_num
  by_contra hne
  have hlt : ν.quantile (1 / 2) < 0 := lt_of_le_of_ne
    (by linarith [ν.quantile_le_upperQuantile (t := 1 / 2) (by norm_num) (by norm_num)]) hne
  let r : ℝ := -ν.quantile (1 / 2) / 2; have hr : 0 < r := by dsimp [r]; linarith
  have hc1 : 1 / 2 ≤ ν.real (Set.Iic (-r)) := by
    rw [← cdf_eq_real]
    exact (ν.le_cdf_quantile (by norm_num)).trans (monotone_cdf ν (by dsimp [r]; linarith))
  have hc2 : ν.real (Set.Iio r) ≤ 1 / 2 :=
    (ν.le_upperQuantile_iff (by norm_num) (by norm_num)).mp (by dsimp [r]; linarith)
  have hpos_r : 0 < ν.real (Set.Ioo (-r) r) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hpos r hr) (measure_ne_top ν _)
  linarith [measureReal_Iic_add_Ioo ν hr]

/-- Every centered 1D Gaussian `gaussianReal 0 v` is symmetric around `0` and assigns positive
mass to every open interval `(-r, r)` (`r > 0`). -/
theorem map_neg_and_Ioo_ne_zero_gaussianReal (v : ℝ≥0) :
    (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v ∧
      ∀ r : ℝ, 0 < r → gaussianReal 0 v (Set.Ioo (-r) r) ≠ 0 := by
  have hsym : (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
    rw [show (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x by ext x; ring,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul]; simp
  refine ⟨hsym, fun r hr hzero ↦ ?_⟩
  have hq0 : (gaussianReal 0 v).quantile (1 / 2) = 0 := by
    rw [← median1D_def]; exact median1D_gaussianReal 0 v
  have hu0 : (gaussianReal 0 v).upperQuantile (1 / 2) = 0 := by
    have hq := Measure.quantile_neg (μ := gaussianReal 0 v) (t := 1 / 2) (by norm_num) (by norm_num)
    rw [Measure.neg_def, hsym, hq0, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring] at hq; linarith
  have hc1 : (gaussianReal 0 v).real (Set.Iic (-r)) < 1 / 2 :=
    cdf_eq_real (gaussianReal 0 v) (-r) ▸
      ((gaussianReal 0 v).lt_quantile_iff (by norm_num) (by norm_num)).mp (by linarith)
  have hc2 : 1 / 2 < (gaussianReal 0 v).real (Set.Iio r) :=
    ((gaussianReal 0 v).upperQuantile_lt_iff (by norm_num) (by norm_num)).mp (by linarith)
  have hz0 : (gaussianReal 0 v).real (Set.Ioo (-r) r) = 0 := by simp [Measure.real, hzero]
  linarith [measureReal_Iic_add_Ioo (gaussianReal 0 v) hr]

/-- **Median Efficiency of Symmetric Zero-Centered Marginals (`quantileScore (1/2)`)**: any
forecast `F ∈ probMomentClass 1` whose 1D marginals are symmetric around `0` with positive mass
around `0` has site medians `0` and minimizes expected `uniformMarginalScore d (quantileScore
(1 / 2))` against `simIdealForecast d`. -/
theorem isEfficientForecast_agg_quantileScore_half_of_symmetric {d : ℕ}
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
    (hsym : ∀ s : Grid2D d, (F.map (siteProj s)).map Neg.neg = F.map (siteProj s))
    (hpos : ∀ s : Grid2D d, ∀ r : ℝ, 0 < r → F.map (siteProj s) (Set.Ioo (-r) r) ≠ 0) :
    (∀ s : Grid2D d, median1D (F.map (siteProj s)) = 0) ∧
      IsEfficientForecast (uniformMarginalScore d (quantileScore (1 / 2)))
        (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d))) (simIdealForecast d) F := by
  have hmed : ∀ s : Grid2D d, median1D (F.map (siteProj s)) = 0 := fun s ↦ by
    have : IsProbabilityMeasure (F.map (siteProj s)) := map_mem_probClass (siteProj s) hF.1
    exact median1D_eq_zero_of_symmetric (hsym s) (hpos s)
  have hprop : IsProperScoringRule (uniformMarginalScore d (quantileScore (1 / 2)))
      (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d))) := by
    rw [uniformMarginalScore_def]
    refine isProperScoringRule_aggregateTransformScoringRule (fun _ _ ↦ by positivity)
      (fun s _ ↦ measurable_siteProj s) fun s _ ↦
      (isProperScoringRule_quantileScore ⟨by norm_num, by norm_num⟩).mono ?_
    rintro _ ⟨H, hH, rfl⟩; exact mem_probMomentClass_map_siteProj hH s
  have hG : simIdealForecast d ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)) := by
    rw [simIdealForecast_def]
    exact mem_probMomentClass_powerExpGaussianField 0 1 3 1 ENNReal.one_ne_top
  refine ⟨hmed, (hprop.isEfficientForecast_iff_expectedScore_eq hG).mpr ⟨hF, ?_⟩⟩
  rw [expectedScore_def, expectedScore_def]; congr 1 with y; simp only [uniformMarginalScore_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; refine congr_fun (quantileScore_eq_of_quantile_eq ?_) _
  rw [← median1D_def, ← median1D_def, map_siteProj_simIdealForecast, median1D_gaussianReal, hmed s]

/-- **Median Efficiency of Symmetric Zero-Centered Marginals (`absoluteErrorScore`)**: under the
same symmetry hypothesis around `0`, `F` is an efficient forecast for
`uniformMarginalScore d absoluteErrorScore` under `simIdealForecast d`. -/
theorem isEfficientForecast_agg_absoluteErrorScore_of_symmetric {d : ℕ}
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : F ∈ probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
    (hsym : ∀ s : Grid2D d, (F.map (siteProj s)).map Neg.neg = F.map (siteProj s))
    (hpos : ∀ s : Grid2D d, ∀ r : ℝ, 0 < r → F.map (siteProj s) (Set.Ioo (-r) r) ≠ 0) :
    IsEfficientForecast (uniformMarginalScore d absoluteErrorScore)
      (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d))) (simIdealForecast d) F := by
  have heff := (isEfficientForecast_agg_quantileScore_half_of_symmetric hF hsym hpos).2
  have htwo : ∀ H y, uniformMarginalScore d absoluteErrorScore H y =
      2 * uniformMarginalScore d (quantileScore (1 / 2)) H y := fun H y ↦ by
    simp only [uniformMarginalScore_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [absoluteErrorScore_eq_two_mul_quantileScore_half]; ring
  refine ⟨hF, fun H hH ↦ ?_⟩
  simp_rw [expectedScore_def, htwo, integral_const_mul, ← expectedScore_def]
  exact mul_le_mul_of_nonneg_left (heff.2 H hH) zero_le_two

/-- Concrete 1D marginal distribution of the Section 5.1 location-scale Student-$t$ forecast:
mean `0`, `df = 5` degrees of freedom, and scale $\tau = 0.745 \sqrt{3 / 5}$ yielding standard
deviation $0.745$. -/
noncomputable def simStudentMarginal : Measure ℝ :=
  (TauCeti.Probability.studentTMeasure 5).map
    (fun x ↦ 0 + (745 / 1000 * Real.sqrt (3 / 5)) * x)

/-- Unfolding lemma for `simStudentMarginal`. -/
theorem simStudentMarginal_def : simStudentMarginal = (TauCeti.Probability.studentTMeasure 5).map
    (fun x ↦ 0 + (745 / 1000 * Real.sqrt (3 / 5)) * x) := by rfl

private theorem isProbabilityMeasure_studentT5 :
    IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 5) :=
  TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num : (0 : ℝ) < 5)

/-- `simStudentMarginal` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_simStudentMarginal : IsProbabilityMeasure simStudentMarginal := by
  have := isProbabilityMeasure_studentT5; rw [simStudentMarginal_def]; infer_instance

/-- `simStudentMarginal` has finite second moment (`MemLp id 2`). -/
theorem memLp_simStudentMarginal_two : MemLp id 2 simStudentMarginal := by
  have := isProbabilityMeasure_studentT5
  rw [simStudentMarginal_def, TauCeti.Probability.memLp_id_map_affine_iff (by positivity)]
  simpa using (TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff (ν := 5)
    (by norm_num) 2).mpr (by norm_num)

/-- For every `p ≤ 2` (in particular `p = 1` and `p = 2`), `simStudentMarginal ∈ probMomentClass
p ℝ`. -/
theorem mem_probMomentClass_simStudentMarginal {p : ℝ≥0∞} (hp : p ≤ 2) :
    simStudentMarginal ∈ probMomentClass p ℝ :=
  ⟨inferInstance, memLp_simStudentMarginal_two.mono_exponent hp⟩

/-- The 1D mean of `simStudentMarginal` is `0`. -/
@[simp, grind =]
theorem mean1D_simStudentMarginal : mean1D simStudentMarginal = 0 := by
  have := isProbabilityMeasure_studentT5
  have hint := (TauCeti.Probability.integrable_id_studentTMeasure_iff
    (by norm_num : (0 : ℝ) < 5)).mpr (by norm_num)
  rw [mean1D_def, simStudentMarginal_def, TauCeti.Probability.integral_id_map_affine hint,
    TauCeti.Probability.integral_id_studentTMeasure]; ring

/-- The 1D variance of `simStudentMarginal` is $(745 / 1000)^2$. -/
@[simp, grind =]
theorem variance_simStudentMarginal : variance id simStudentMarginal = (745 / 1000 : ℝ) ^ 2 := by
  have := isProbabilityMeasure_studentT5
  rw [simStudentMarginal_def, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_studentTMeasure (by norm_num : (2 : ℝ) < 5), mul_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

/-- The 1D standard deviation of `simStudentMarginal` is `745 / 1000`. -/
@[simp, grind =]
theorem stdDev1D_simStudentMarginal : stdDev1D simStudentMarginal = 745 / 1000 := by
  rw [stdDev1D_def, variance_simStudentMarginal, Real.sqrt_sq (by norm_num)]

/-- `simStudentMarginal` is symmetric around `0`: pushing forward by `Neg.neg` leaves it
unchanged. -/
theorem map_neg_simStudentMarginal : simStudentMarginal.map Neg.neg = simStudentMarginal := by
  rw [simStudentMarginal_def, Measure.map_map measurable_neg (by fun_prop),
    show (Neg.neg ∘ fun x : ℝ ↦ 0 + (745 / 1000 * Real.sqrt (3 / 5)) * x) =
      (fun x : ℝ ↦ 0 + (745 / 1000 * Real.sqrt (3 / 5)) * x) ∘ (fun x : ℝ ↦ -x) by ext; simp,
    ← Measure.map_map (by fun_prop) measurable_neg, TauCeti.Probability.studentTMeasure_map_neg 5]

/-- `simStudentMarginal` assigns strictly positive mass to every open interval `(-r, r)` (`r >
0`). -/
theorem simStudentMarginal_Ioo_ne_zero :
    ∀ r : ℝ, 0 < r → simStudentMarginal (Set.Ioo (-r) r) ≠ 0 := by
  intro r hr; let c : ℝ := 745 / 1000 * Real.sqrt (3 / 5); have hc : 0 < c := by positivity
  rw [simStudentMarginal_def, Measure.map_apply (by fun_prop) measurableSet_Ioo]
  have hpre : (fun x : ℝ ↦ 0 + c * x) ⁻¹' Set.Ioo (-r) r = Set.Ioo (-r / c) (r / c) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo, zero_add, div_lt_iff₀' hc, lt_div_iff₀' hc]
  rw [hpre, TauCeti.Probability.studentTMeasure_def, ne_eq,
    MeasureTheory.withDensity_apply_eq_zero (TauCeti.Probability.measurable_studentTPDF 5)]
  have huniv : {x : ℝ | TauCeti.Probability.studentTPDF 5 x ≠ 0} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ne_eq,
      TauCeti.Probability.studentTPDF_eq_ofReal]
    exact (ENNReal.ofReal_pos.mpr (TauCeti.Probability.studentTPDFReal_pos (by norm_num) x)).ne'
  rw [huniv, Set.univ_inter, Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (by rw [neg_div, sub_neg_eq_add]; positivity)).ne'

/-- Concrete correlated Student-$t_5$ spatial forecast on `EuclideanSpace ℝ (Grid2D d)` defined
as the Gaussian scale mixture $W^{-1/2} \sqrt{5}\,\bm{Z}$ with $W \sim \mathrm{Gamma}(5/2, 1/2)$
and $\bm{Z} \sim \mathrm{powerExpGaussianField}\,0\,(0.745\sqrt{3/5})\,3\,1$, matching the spatial
correlation structure of Eq. (20) (`powerExpCovMatrix`) with `df = 5` marginals
`simStudentMarginal` and marginal variance $0.745^2$. -/
noncomputable def simStudentField (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  ((gammaMeasure (5 / 2) (1 / 2)).prod
    (powerExpGaussianField 0 (745 / 1000 * Real.sqrt (3 / 5)) 3 1)).map
    fun p ↦ Real.sqrt (5 / p.1) • p.2

/-- Unfolding lemma for `simStudentField`. -/
theorem simStudentField_def (d : ℕ) :
    simStudentField d = ((gammaMeasure (5 / 2) (1 / 2)).prod
      (powerExpGaussianField 0 (745 / 1000 * Real.sqrt (3 / 5)) 3 1)).map
      fun p ↦ Real.sqrt (5 / p.1) • p.2 := by rfl

private theorem measurable_studentScale (d : ℕ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Grid2D d) ↦ Real.sqrt (5 / p.1) • p.2) :=
  (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst)).smul measurable_snd

private theorem isProbabilityMeasure_gamma52 :
    IsProbabilityMeasure (gammaMeasure (5 / 2 : ℝ) (1 / 2)) :=
  isProbabilityMeasure_gammaMeasure (a := (5 / 2 : ℝ)) (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)

/-- `simStudentField d` is a probability measure on `EuclideanSpace ℝ (Grid2D d)`. -/
instance isProbabilityMeasure_simStudentField (d : ℕ) :
    IsProbabilityMeasure (simStudentField d) := by
  have := isProbabilityMeasure_gamma52
  exact ⟨by rw [simStudentField_def, Measure.map_apply (measurable_studentScale d) .univ,
    Set.preimage_univ, measure_univ]⟩

private theorem gammaPDF_mul_gaussianPDF_eq_studentTPDF_mul_gammaPDF {w x : ℝ} (hw : 0 < w) :
    gammaPDF (5 / 2) (1 / 2) w * gaussianPDF 0 (Real.toNNReal (5 / w)) x =
      TauCeti.Probability.studentTPDF 5 x * gammaPDF 3 ((1 + x ^ 2 / 5) / 2) w := by
  let b : ℝ := (1 + x ^ 2 / 5) / 2; have hb : 0 < b := by positivity
  have hΓ52 : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓ3 : Real.Gamma 3 ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [gammaPDF_of_nonneg hw.le, gammaPDF_of_nonneg hw.le, gaussianPDF_def,
    TauCeti.Probability.studentTPDF_eq_ofReal]; dsimp only
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (TauCeti.Probability.studentTPDFReal_nonneg 5 x)]; congr 1
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity),
    TauCeti.Probability.studentTPDFReal_of_pos (by norm_num)]
  have hpow : w ^ ((5 / 2 : ℝ) - 1) * Real.sqrt w = w ^ ((3 : ℝ) - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw]; congr 1; norm_num
  have hsqrt : Real.sqrt (2 * Real.pi * (5 / w)) =
      Real.sqrt 2 * Real.sqrt (5 * Real.pi) / Real.sqrt w := by
    rw [show 2 * Real.pi * (5 / w) = 2 * (5 * Real.pi) / w by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
  have hhalf : (1 / 2 : ℝ) ^ (5 / 2 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp; linarith
  have hb3 : (1 + x ^ 2 / 5) ^ (-(3 : ℝ)) * b ^ (3 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) := by
    rw [show -(3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp [b]; field_simp
  have hexp : Real.exp (-(1 / 2 * w)) * Real.exp (-(x - 0) ^ 2 / (2 * (5 / w))) =
      Real.exp (-(b * w)) := by rw [← Real.exp_add]; congr 1; dsimp [b]; field_simp; ring
  calc _ = ((1 / 2 : ℝ) ^ (3 : ℕ) / (Real.sqrt (5 * Real.pi) * Real.Gamma (5 / 2))) *
        w ^ ((3 : ℝ) - 1) * Real.exp (-(b * w)) := by
        rw [← hpow, ← hexp, hsqrt, hhalf]; field_simp
    _ = _ := by rw [← hb3, show ((5 + 1) / 2 : ℝ) = 3 by norm_num]; dsimp [b]; field_simp

private theorem gamma_prod_stdGaussian_map_student :
    ((gammaMeasure (5 / 2) (1 / 2)).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ Real.sqrt (5 / p.1) * p.2) = TauCeti.Probability.studentTMeasure 5 := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (5 / p.1) * p.2
  have hφ : Measurable φ :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst)).mul measurable_snd
  have := isProbabilityMeasure_gamma52; ext A hA
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA),
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_gammaPDF _ _)
      (measurable_measure_prodMk_left (hφ hA))]
  simp only [Pi.mul_apply]
  have hslice : ∫⁻ w in Ioi (0 : ℝ), gammaPDF (5 / 2) (1 / 2) w *
      gaussianReal 0 1 (Prod.mk w ⁻¹' (φ ⁻¹' A)) = ∫⁻ w in Ioi (0 : ℝ), ∫⁻ x in A,
        gammaPDF (5 / 2) (1 / 2) w * gaussianPDF 0 (Real.toNNReal (5 / w)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    have hv : NNReal.mk (Real.sqrt (5 / w) ^ 2) (sq_nonneg _) * 1 = Real.toNNReal (5 / w) :=
      NNReal.eq <| by rw [NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk,
        Real.sq_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]
    rw [show Prod.mk w ⁻¹' (φ ⁻¹' A) = (fun x : ℝ ↦ 0 + Real.sqrt (5 / w) * x) ⁻¹' A by
      ext x; simp [φ], ← Measure.map_apply (by fun_prop) hA,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul, zero_add, mul_zero, hv,
      gaussianReal_apply _ (Real.toNNReal_pos.mpr (by positivity)).ne',
      ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  have hK : Measurable (Function.uncurry fun w x : ℝ ↦
      gammaPDF (5 / 2) (1 / 2) w * gaussianPDF 0 (Real.toNNReal (5 / w)) x) :=
    ((TauCeti.Probability.measurable_gammaPDF _ _).comp measurable_fst).mul <|
      measurable_uncurry_gaussianPDF.comp <| measurable_const.prodMk
        ((continuous_real_toNNReal.measurable.comp (measurable_const.div measurable_fst)).prodMk
          measurable_snd)
  rw [hslice, lintegral_lintegral_swap hK.aemeasurable,
    TauCeti.Probability.studentTMeasure_def, withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  have hb : 0 < (1 + x ^ 2 / 5) / 2 := by positivity
  have hgamma1 : ∫⁻ w in Ioi (0 : ℝ), gammaPDF 3 ((1 + x ^ 2 / 5) / 2) w = 1 := by
    have := isProbabilityMeasure_gammaMeasure (a := (3 : ℝ)) (r := _) (by norm_num) hb
    have h1 := measure_univ (μ := gammaMeasure 3 ((1 + x ^ 2 / 5) / 2))
    rwa [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      withDensity_apply _ .univ, Measure.restrict_univ] at h1
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ hw ↦
    gammaPDF_mul_gaussianPDF_eq_studentTPDF_mul_gammaPDF hw),
    lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF _ _), hgamma1, mul_one]

/-- Every site projection of `simStudentField d` equals `simStudentMarginal`. -/
@[simp, grind =]
theorem map_siteProj_simStudentField {d : ℕ} (s : Grid2D d) :
    (simStudentField d).map (siteProj s) = simStudentMarginal := by
  let τ : ℝ := 745 / 1000 * Real.sqrt (3 / 5); let f : ℝ → ℝ := fun x ↦ 0 + τ * x
  have hf : Measurable f := by fun_prop
  have hφ : Measurable fun q : ℝ × ℝ ↦ Real.sqrt (5 / q.1) * q.2 :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst)).mul measurable_snd
  have := isProbabilityMeasure_gamma52
  have hmp := Measure.map_prod_map (gammaMeasure (5 / 2 : ℝ) (1 / 2)) (gaussianReal 0 1)
    measurable_id hf
  rw [Measure.map_id] at hmp
  rw [simStudentField_def, Measure.map_map (measurable_siteProj s) (measurable_studentScale d),
    show (siteProj s ∘ fun p : ℝ × EuclideanSpace ℝ (Grid2D d) ↦ Real.sqrt (5 / p.1) • p.2) =
      (fun q : ℝ × ℝ ↦ Real.sqrt (5 / q.1) * q.2) ∘ Prod.map id (siteProj s) by
      ext p; simp [siteProj_apply, smul_eq_mul],
    ← Measure.map_map hφ (measurable_id.prodMap (measurable_siteProj s)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_siteProj s), Measure.map_id,
    map_siteProj_powerExpGaussianField 0 τ (by norm_num) zero_lt_one one_le_two s, PiLp.zero_apply,
    show gaussianReal 0 (NNReal.mk (τ ^ 2) (sq_nonneg τ)) = (gaussianReal 0 1).map f by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]; simp,
    hmp, Measure.map_map hφ (measurable_id.prodMap hf),
    show ((fun q : ℝ × ℝ ↦ Real.sqrt (5 / q.1) * q.2) ∘ Prod.map id f) =
      f ∘ (fun q : ℝ × ℝ ↦ Real.sqrt (5 / q.1) * q.2) by ext q; simp [f]; ring,
    ← Measure.map_map hf hφ, gamma_prod_stdGaussian_map_student, ← simStudentMarginal_def]

/-- `simStudentField d` belongs to `probMomentClass p (EuclideanSpace ℝ (Grid2D d))` for every
`p ≤ 2`. -/
theorem mem_probMomentClass_simStudentField (d : ℕ) {p : ℝ≥0∞} (hp : p ≤ 2) :
    simStudentField d ∈ probMomentClass p (EuclideanSpace ℝ (Grid2D d)) := by
  refine ⟨inferInstance, MemLp.mono_exponent ?_ hp⟩
  rw [simStudentField_def, memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_studentScale d).aemeasurable, Function.id_comp,
    memLp_two_iff_integrable_sq_norm (measurable_studentScale d).aestronglyMeasurable]
  have hγ : Integrable (fun w : ℝ ↦ (5 : ℝ) * (w ^ 1)⁻¹) (gammaMeasure (5 / 2) (1 / 2)) :=
    ((TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (a := 5 / 2) (r := 1 / 2)
      (by norm_num) (by norm_num) 1).mpr (by norm_num)).const_mul 5
  have hGid := IsGaussian.memLp_id
    (powerExpGaussianField (d := d) 0 (745 / 1000 * Real.sqrt (3 / 5)) 3 1)
    2 ENNReal.ofNat_ne_top
  have hG := (memLp_two_iff_integrable_sq_norm hGid.aestronglyMeasurable).mp hGid
  refine (hγ.mul_prod hG).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (TauCeti.Probability.ae_pos_gammaMeasure (5 / 2 : ℝ) (1 / 2))] with q (hq : 0 < q.1)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), pow_one,
    div_eq_mul_inv, id_eq]

private theorem memLp_eval_of_memLp_id {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Grid2D d))}
    (h : MemLp id 2 μ) (t : Grid2D d) :
    MemLp (fun x : EuclideanSpace ℝ (Grid2D d) ↦ x t) 2 μ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    h.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj t)

/-- Covariance matrix of `simStudentField d`: equals $((745 / 1000) ^ 2)$ times the unit-variance
isotropic exponential covariance matrix `powerExpCovMatrix d 1 3 1` (Eq. (20)). -/
theorem tauCeti_covMatrix_simStudentField (d : ℕ) :
    TauCeti.covMatrix (simStudentField d) =
      ((745 / 1000 : ℝ) ^ 2) • powerExpCovMatrix d 1 3 1 := by
  ext s s'; rw [TauCeti.covMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hmem := mem_probMomentClass_simStudentField d le_rfl
  have hzero : ∀ t : Grid2D d, ∫ z, z t ∂(simStudentField d) = 0 := fun t ↦ by
    have hm := integral_map (measurable_siteProj t).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable id ((simStudentField d).map (siteProj t)))
    rw [map_siteProj_simStudentField t] at hm
    simpa [siteProj_apply, ← mean1D_def, mean1D_simStudentMarginal] using hm.symm
  rw [covariance_eq_sub (memLp_eval_of_memLp_id hmem.2 s) (memLp_eval_of_memLp_id hmem.2 s')]
  simp only [Pi.mul_apply, hzero, mul_zero, sub_zero]
  let γ := gammaMeasure (5 / 2 : ℝ) (1 / 2)
  let G := powerExpGaussianField (d := d) 0 (745 / 1000 * Real.sqrt (3 / 5)) 3 1
  have := isProbabilityMeasure_gamma52
  have hae : (fun p : ℝ × EuclideanSpace ℝ (Grid2D d) ↦
        (Real.sqrt (5 / p.1) • p.2) s * (Real.sqrt (5 / p.1) • p.2) s') =ᵐ[γ.prod G]
      fun p ↦ ((5 : ℝ) * (p.1 ^ 1)⁻¹) * (p.2 s * p.2 s') := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (TauCeti.Probability.ae_pos_gammaMeasure (5 / 2 : ℝ) (1 / 2))] with p (hp : 0 < p.1)
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (Real.sqrt (5 / p.1) * p.2 s) * (Real.sqrt (5 / p.1) * p.2 s') =
        Real.sqrt (5 / p.1) ^ 2 * (p.2 s * p.2 s') by ring,
      Real.sq_sqrt (by positivity), div_eq_mul_inv, pow_one]
  have hγint : ∫ w, (5 : ℝ) * (w ^ 1)⁻¹ ∂γ = 5 / 3 := by
    rw [integral_const_mul, TauCeti.Probability.integral_inv_pow_gammaMeasure (a := 5 / 2)
      (r := 1 / 2) (by norm_num) 1 (by norm_num)]
    have hΓ := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
    have hΓpos : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    norm_num at hΓ ⊢; rw [hΓ]; field_simp
  have hGint := covariance_siteProj_powerExpGaussianField (0 : EuclideanSpace ℝ (Grid2D d))
    (745 / 1000 * Real.sqrt (3 / 5)) (lam := 3) (β := 1) (by norm_num) zero_lt_one one_le_two s s'
  have hGL2 := fun t ↦ memLp_eval_of_memLp_id (IsGaussian.memLp_id G 2 ENNReal.ofNat_ne_top) t
  rw [funext (siteProj_def s), funext (siteProj_def s'),
    covariance_eq_sub (hGL2 s) (hGL2 s')] at hGint; dsimp only [G] at hGint
  simp only [Pi.mul_apply, integral_siteProj_powerExpGaussianField, PiLp.zero_apply, mul_zero,
    sub_zero, powerExpCovMatrix_apply] at hGint
  rw [simStudentField_def, integral_map (measurable_studentScale d).aemeasurable (by fun_prop),
    integral_congr_ae hae, integral_prod_mul (fun w : ℝ ↦ (5 : ℝ) * (w ^ 1)⁻¹)
      (fun x : EuclideanSpace ℝ (Grid2D d) ↦ x s * x s'), hγint]
  dsimp only [G]; rw [hGint, powerExpCovMatrix_apply, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Concrete Dawid–Sebastiani ranking of Section 5.1 instantiated on `simStudentField d`
(`0 < d`). -/
theorem expectedScore_univariateDSS_biased_lt_simStudentField {d : ℕ} (hd : 0 < d) :
    let S := uniformMarginalScore d univariateDSS
    let G := simIdealForecast d
    let F_bias := simBiasedForecast d (255 / 1000)
    expectedScore S G G < expectedScore S F_bias G ∧
      expectedScore S F_bias G < expectedScore S (simOverdispersedForecast d) G ∧
      expectedScore S F_bias G < expectedScore S (simUnderdispersedForecast d) G ∧
      expectedScore S F_bias G < expectedScore S (simStudentField d) G :=
  expectedScore_univariateDSS_biased_lt_competitors hd
    (mem_probMomentClass_simStudentField d le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Concrete median efficiency of `simStudentField d` for aggregated `quantileScore (1 / 2)`
against `simIdealForecast d`. -/
theorem isEfficientForecast_agg_quantileScore_half_simStudentField (d : ℕ) :
    (∀ s : Grid2D d, median1D ((simStudentField d).map (siteProj s)) = 0) ∧
      IsEfficientForecast (uniformMarginalScore d (quantileScore (1 / 2)))
        (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
        (simIdealForecast d) (simStudentField d) :=
  isEfficientForecast_agg_quantileScore_half_of_symmetric
    (mem_probMomentClass_simStudentField d one_le_two)
    (fun _ ↦ by simp [map_neg_simStudentMarginal])
    (fun _ r hr ↦ by rw [map_siteProj_simStudentField]; exact simStudentMarginal_Ioo_ne_zero r hr)

/-- Concrete median efficiency of `simStudentField d` for aggregated `absoluteErrorScore`
against `simIdealForecast d`. -/
theorem isEfficientForecast_agg_absoluteErrorScore_simStudentField (d : ℕ) :
    IsEfficientForecast (uniformMarginalScore d absoluteErrorScore)
      (probMomentClass 1 (EuclideanSpace ℝ (Grid2D d)))
      (simIdealForecast d) (simStudentField d) :=
  isEfficientForecast_agg_absoluteErrorScore_of_symmetric
    (mem_probMomentClass_simStudentField d one_le_two)
    (fun _ ↦ by simp [map_neg_simStudentMarginal])
    (fun _ r hr ↦ by rw [map_siteProj_simStudentField]; exact simStudentMarginal_Ioo_ne_zero r hr)

end MarginalsExperiment

/-! ### Section 5.2: Range and Smoothness Forecasts and Marginal Indistinguishability -/

section PatchesExperiment

/-- Small-range Gaussian forecast ($\sigma_0 = 1, \lambda = 1, \beta_0 = 1$). -/
noncomputable def simSmallRangeForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 1 1 1

/-- Unfolding lemma for `simSmallRangeForecast`. -/
theorem simSmallRangeForecast_def (d : ℕ) :
    simSmallRangeForecast d = powerExpGaussianField 0 1 1 1 := by rfl

/-- Large-range Gaussian forecast ($\sigma_0 = 1, \lambda = 5, \beta_0 = 1$). -/
noncomputable def simLargeRangeForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 1 5 1

/-- Unfolding lemma for `simLargeRangeForecast`. -/
theorem simLargeRangeForecast_def (d : ℕ) :
    simLargeRangeForecast d = powerExpGaussianField 0 1 5 1 := by rfl

/-- Under-smooth Gaussian forecast ($\sigma_0 = 1, \lambda_0 = 3, \beta = 1 / 2$). -/
noncomputable def simUnderSmoothForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 1 3 (1 / 2)

/-- Unfolding lemma for `simUnderSmoothForecast`. -/
theorem simUnderSmoothForecast_def (d : ℕ) :
    simUnderSmoothForecast d = powerExpGaussianField 0 1 3 (1 / 2) := by rfl

/-- Over-smooth Gaussian forecast ($\sigma_0 = 1, \lambda_0 = 3, \beta = 2$). -/
noncomputable def simOverSmoothForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField 0 1 3 2

/-- Unfolding lemma for `simOverSmoothForecast`. -/
theorem simOverSmoothForecast_def (d : ℕ) :
    simOverSmoothForecast d = powerExpGaussianField 0 1 3 2 := by rfl

/-- Univariate site marginal of `simSmallRangeForecast d` is $\mathcal{N}(0, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simSmallRangeForecast {d : ℕ} (s : Grid2D d) :
    (simSmallRangeForecast d).map (siteProj s) = gaussianReal 0 1 := by
  rw [simSmallRangeForecast_def,
    map_siteProj_powerExpGaussianField _ 1 zero_lt_one zero_lt_one one_le_two s]; simp

/-- Univariate site marginal of `simLargeRangeForecast d` is $\mathcal{N}(0, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simLargeRangeForecast {d : ℕ} (s : Grid2D d) :
    (simLargeRangeForecast d).map (siteProj s) = gaussianReal 0 1 := by
  rw [simLargeRangeForecast_def,
    map_siteProj_powerExpGaussianField _ 1 (by norm_num) zero_lt_one one_le_two s]; simp

/-- Univariate site marginal of `simUnderSmoothForecast d` is $\mathcal{N}(0, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simUnderSmoothForecast {d : ℕ} (s : Grid2D d) :
    (simUnderSmoothForecast d).map (siteProj s) = gaussianReal 0 1 := by
  rw [simUnderSmoothForecast_def,
    map_siteProj_powerExpGaussianField _ 1 (by norm_num) (by norm_num) (by norm_num) s]; simp

/-- Univariate site marginal of `simOverSmoothForecast d` is $\mathcal{N}(0, 1)$. -/
@[simp, grind =]
theorem map_siteProj_simOverSmoothForecast {d : ℕ} (s : Grid2D d) :
    (simOverSmoothForecast d).map (siteProj s) = gaussianReal 0 1 := by
  rw [simOverSmoothForecast_def,
    map_siteProj_powerExpGaussianField _ 1 (by norm_num) zero_lt_two le_rfl s]; simp

/-- All five competing forecasts of Section 5.2 belong to `probMomentClass p` for every finite
`p ≠ ∞`. -/
theorem mem_probMomentClass_patchesForecasts (d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    let ℱ := probMomentClass p (EuclideanSpace ℝ (Grid2D d))
    simIdealForecast d ∈ ℱ ∧ simSmallRangeForecast d ∈ ℱ ∧ simLargeRangeForecast d ∈ ℱ ∧
      simUnderSmoothForecast d ∈ ℱ ∧ simOverSmoothForecast d ∈ ℱ :=
  have hm := fun lam β ↦ mem_probMomentClass_powerExpGaussianField (d := d) 0 1 lam β hp
  ⟨(simIdealForecast_def d).symm ▸ hm _ _, (simSmallRangeForecast_def d).symm ▸ hm _ _,
   (simLargeRangeForecast_def d).symm ▸ hm _ _, (simUnderSmoothForecast_def d).symm ▸ hm _ _,
   (simOverSmoothForecast_def d).symm ▸ hm _ _⟩

/-- **Marginal Indistinguishability**: any forecast `F` whose 1D marginals are all $\mathcal{N}(0,
1)$ achieves the exact same expected `uniformMarginalScore d S` under `simIdealForecast d` as
`simIdealForecast d` for every univariate scoring rule `S` integrable under $\mathcal{N}(0, 1)$.
-/
theorem expectedScore_uniformMarginalScore_eq_ideal_of_stdNormal (d : ℕ) {S : ScoringRule ℝ}
    (hint : Integrable (S (gaussianReal 0 1)) (gaussianReal 0 1))
    {F : Measure (EuclideanSpace ℝ (Grid2D d))}
    (hF : ∀ s : Grid2D d, F.map (siteProj s) = gaussianReal 0 1) :
    expectedScore (uniformMarginalScore d S) F (simIdealForecast d) =
      expectedScore (uniformMarginalScore d S) (simIdealForecast d) (simIdealForecast d) := by
  rw [uniformMarginalScore_def,
    expectedScore_aggregateTransformScoringRule (fun s _ ↦ measurable_siteProj s)
      (fun s _ ↦ by rwa [hF s, map_siteProj_simIdealForecast]),
    expectedScore_aggregateTransformScoringRule (fun s _ ↦ measurable_siteProj s)
      (fun s _ ↦ by rwa [map_siteProj_simIdealForecast])]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hF s, map_siteProj_simIdealForecast]

/-- All four range- and smoothness-misspecified forecasts in Section 5.2 obtain the exact same
expected `uniformMarginalScore d S` as `simIdealForecast d`. -/
theorem expectedScore_uniformMarginalScore_patchesForecasts (d : ℕ) {S : ScoringRule ℝ}
    (hint : Integrable (S (gaussianReal 0 1)) (gaussianReal 0 1)) :
    let G := simIdealForecast d
    expectedScore (uniformMarginalScore d S) (simSmallRangeForecast d) G =
        expectedScore (uniformMarginalScore d S) G G ∧
      expectedScore (uniformMarginalScore d S) (simLargeRangeForecast d) G =
        expectedScore (uniformMarginalScore d S) G G ∧
      expectedScore (uniformMarginalScore d S) (simUnderSmoothForecast d) G =
        expectedScore (uniformMarginalScore d S) G G ∧
      expectedScore (uniformMarginalScore d S) (simOverSmoothForecast d) G =
        expectedScore (uniformMarginalScore d S) G G :=
  have h := fun {F} hF ↦ expectedScore_uniformMarginalScore_eq_ideal_of_stdNormal d hint (F := F) hF
  ⟨h (fun _ ↦ by simp), h (fun _ ↦ by simp), h (fun _ ↦ by simp), h (fun _ ↦ by simp)⟩

end PatchesExperiment

/-! ### Section 5.3: Geometric Anisotropy Model, Errata Counterexamples, and Sharp Repair -/

section GeometricAnisotropy

/-- Two-dimensional geometric anisotropy transformation matrix
$A(\rho, \theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\
\rho\sin\theta & \rho\cos\theta \end{pmatrix}$. -/
noncomputable def anisotropyMatrix (ρ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; ρ * Real.sin θ, ρ * Real.cos θ]

/-- Unfolding lemma for `anisotropyMatrix`. -/
theorem anisotropyMatrix_def (ρ θ : ℝ) :
    anisotropyMatrix ρ θ = !![Real.cos θ, -Real.sin θ; ρ * Real.sin θ, ρ * Real.cos θ] := by rfl

@[simp, grind =]
theorem anisotropyMatrix_00 (ρ θ : ℝ) : anisotropyMatrix ρ θ 0 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem anisotropyMatrix_01 (ρ θ : ℝ) : anisotropyMatrix ρ θ 0 1 = -Real.sin θ := by rfl

@[simp, grind =]
theorem anisotropyMatrix_10 (ρ θ : ℝ) : anisotropyMatrix ρ θ 1 0 = ρ * Real.sin θ := by rfl

@[simp, grind =]
theorem anisotropyMatrix_11 (ρ θ : ℝ) : anisotropyMatrix ρ θ 1 1 = ρ * Real.cos θ := by rfl

/-- The determinant of `anisotropyMatrix ρ θ` equals the axis ratio `ρ`. -/
@[simp, grind =]
theorem det_anisotropyMatrix (ρ θ : ℝ) : (anisotropyMatrix ρ θ).det = ρ := by
  rw [Matrix.det_fin_two]; simp; linear_combination ρ * Real.cos_sq_add_sin_sq θ

private theorem toEuclideanLin_anisotropyMatrix (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (anisotropyMatrix ρ θ).toEuclideanLin u 0 = u 0 * Real.cos θ - u 1 * Real.sin θ ∧
      (anisotropyMatrix ρ θ).toEuclideanLin u 1 = ρ * (u 0 * Real.sin θ + u 1 * Real.cos θ) := by
  have hmul : ((anisotropyMatrix ρ θ).toEuclideanLin u).ofLp =
      (anisotropyMatrix ρ θ).mulVec u.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (anisotropyMatrix ρ θ) u
  constructor <;> · rw [hmul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp; ring

/-- Literal printed quadratic expression $u^\top A(\rho, \theta) u$ on $\mathbb{R}^2$. -/
noncomputable def literalAnisotropicQuad (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪u, (anisotropyMatrix ρ θ).toEuclideanLin u⟫

/-- Unfolding lemma for `literalAnisotropicQuad`. -/
theorem literalAnisotropicQuad_def (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    literalAnisotropicQuad ρ θ u = ⟪u, (anisotropyMatrix ρ θ).toEuclideanLin u⟫ := by rfl

/-- Explicit coordinate formula for `literalAnisotropicQuad`. -/
theorem literalAnisotropicQuad_eq (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    literalAnisotropicQuad ρ θ u =
      (u 0 ^ 2 + ρ * u 1 ^ 2) * Real.cos θ + (ρ - 1) * u 0 * u 1 * Real.sin θ := by
  obtain ⟨h0, h1⟩ := toEuclideanLin_anisotropyMatrix ρ θ u
  rw [literalAnisotropicQuad_def, PiLp.inner_apply, Fin.sum_univ_two, h0, h1]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Literal matrix obtained by inserting `literalAnisotropicQuad` into
$\exp(-u^\top A u / \lambda)$ on `Grid2D d`. -/
noncomputable def literalAnisotropicCovMatrix (d : ℕ) (lam ρ θ : ℝ) :
    Matrix (Grid2D d) (Grid2D d) ℝ :=
  Matrix.of fun s s' ↦ Real.exp (-literalAnisotropicQuad ρ θ (gridPoint s - gridPoint s') / lam)

/-- Unfolding lemma for `literalAnisotropicCovMatrix`. -/
theorem literalAnisotropicCovMatrix_def (d : ℕ) (lam ρ θ : ℝ) :
    literalAnisotropicCovMatrix d lam ρ θ = Matrix.of fun s s' ↦
      Real.exp (-literalAnisotropicQuad ρ θ (gridPoint s - gridPoint s') / lam) := by rfl

/-- Entrywise evaluation of `literalAnisotropicCovMatrix`. -/
@[grind =]
theorem literalAnisotropicCovMatrix_apply {d : ℕ} (lam ρ θ : ℝ) (s s' : Grid2D d) :
    literalAnisotropicCovMatrix d lam ρ θ s s' =
      Real.exp (-literalAnisotropicQuad ρ θ (gridPoint s - gridPoint s') / lam) := by rfl

/-- **First Anisotropy Counterexample (Failure of Positive Semidefiniteness)**: on `Grid2D 20` at
$\lambda_0 = 3$, $\rho_0 = 2$, $\theta_{\mathrm{large}} = \pi / 2 \in [-\pi / 2, \pi / 2]$,
`literalAnisotropicCovMatrix 20 3 2 (Real.pi / 2)` is not positive semidefinite. -/
theorem not_posSemidef_literalAnisotropicCovMatrix_largeAngle :
    ¬ (literalAnisotropicCovMatrix 20 3 2 (Real.pi / 2)).PosSemidef := by
  intro hpsd
  let M := literalAnisotropicCovMatrix 20 3 2 (Real.pi / 2)
  let s₁ : Grid2D 20 := (0, 1); let s₂ : Grid2D 20 := (1, 0)
  let v : Grid2D 20 → ℝ := Pi.single s₁ 1 - Pi.single s₂ 1
  have hnonneg : 0 ≤ star v ⬝ᵥ M.mulVec v := hpsd.dotProduct_mulVec_nonneg v
  have hquad : star v ⬝ᵥ M.mulVec v = M s₁ s₁ - M s₁ s₂ - M s₂ s₁ + M s₂ s₂ := by
    have hmul : M.mulVec v = fun s ↦ M s s₁ - M s s₂ := by ext s; simp [v, Matrix.mulVec_sub]
    rw [star_trivial, hmul]; simp only [v, sub_dotProduct, single_dotProduct, one_mul]; ring
  have hdiag : ∀ s : Grid2D 20, M s s = 1 := fun s ↦ by
    simp [M, literalAnisotropicCovMatrix_apply, literalAnisotropicQuad_eq]
  have hoff : M s₁ s₂ = Real.exp (1 / 3) ∧ M s₂ s₁ = Real.exp (1 / 3) := by
    constructor <;>
      · simp [M, literalAnisotropicCovMatrix_apply, literalAnisotropicQuad_eq, s₁, s₂]; ring
  rw [hquad, hdiag s₁, hdiag s₂, hoff.1, hoff.2] at hnonneg
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 3)]

/-- **Second Anisotropy Counterexample (Failure of Isotropic Recovery at $\rho = 1$)**: on
`Grid2D 20` at $\lambda_0 = 3$, $\rho = 1$, $\theta_0 = \pi / 4$,
`literalAnisotropicCovMatrix 20 3 1 (Real.pi / 4)` does not equal `powerExpCovMatrix 20 1 3 1`. -/
theorem literalAnisotropicCovMatrix_isotropic_ratio_ne_powerExpCovMatrix :
    literalAnisotropicCovMatrix 20 3 1 (Real.pi / 4) ≠ powerExpCovMatrix 20 1 3 1 := by
  intro hEq; let s₁ : Grid2D 20 := (1, 0); let s₂ : Grid2D 20 := (0, 0)
  have hentry := congr_fun (congr_fun hEq s₁) s₂
  have hnorm : ‖gridPoint s₁ - gridPoint s₂‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [s₁, s₂]
  rw [literalAnisotropicCovMatrix_apply, powerExpCovMatrix_apply, hnorm, Real.rpow_one, one_pow,
    one_mul, Real.exp_eq_exp, literalAnisotropicQuad_eq] at hentry
  simp only [s₁, s₂, PiLp.sub_apply, gridPoint_zero, gridPoint_one, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, Real.cos_pi_div_four] at hentry
  nlinarith [Real.sq_sqrt zero_le_two, show Real.sqrt 2 / 2 = 1 by linarith]

/-- Repaired geometric-anisotropy Euclidean seminorm $\|u\|_{A(\rho, \theta)} =
\|A(\rho, \theta) u\|_2$ on $\mathbb{R}^2$. -/
noncomputable def anisotropicNorm (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖(anisotropyMatrix ρ θ).toEuclideanLin u‖

/-- Unfolding lemma for `anisotropicNorm`. -/
theorem anisotropicNorm_def (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    anisotropicNorm ρ θ u = ‖(anisotropyMatrix ρ θ).toEuclideanLin u‖ := by rfl

/-- Evaluation of `anisotropicNorm`. -/
@[simp, grind =]
theorem anisotropicNorm_apply (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    anisotropicNorm ρ θ u = ‖(anisotropyMatrix ρ θ).toEuclideanLin u‖ := by rfl

/-- Explicit squared coordinate formula for `anisotropicNorm`. -/
theorem anisotropicNorm_sq (ρ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    anisotropicNorm ρ θ u ^ 2 =
      (u 0 * Real.cos θ - u 1 * Real.sin θ) ^ 2 +
        ρ ^ 2 * (u 0 * Real.sin θ + u 1 * Real.cos θ) ^ 2 := by
  obtain ⟨h0, h1⟩ := toEuclideanLin_anisotropyMatrix ρ θ u
  rw [anisotropicNorm_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
  simp only [Real.norm_eq_abs, sq_abs]; ring

/-- **Orthogonal Rotation Invariance at $\rho = 1$**: for every angle $\theta \in \mathbb{R}$ and
displacement $u \in \mathbb{R}^2$, `anisotropicNorm 1 θ u = ‖u‖`. -/
@[grind =]
theorem anisotropicNorm_one_eq_norm (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    anisotropicNorm 1 θ u = ‖u‖ := by
  have hsq : anisotropicNorm 1 θ u ^ 2 = ‖u‖ ^ 2 := by
    rw [anisotropicNorm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, one_pow, one_mul]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  have h1 : 0 ≤ anisotropicNorm 1 θ u := by rw [anisotropicNorm_def]; exact norm_nonneg _
  rw [← Real.sqrt_sq h1, hsq, Real.sqrt_sq (norm_nonneg u)]

/-- Repaired geometric-anisotropy spatial covariance matrix on `Grid2D d`:
$\Sigma^{\mathrm{ani}}(s, s') = \exp(-\|s - s'\|_{A(\rho, \theta)} / \lambda)$. -/
noncomputable def repairedAnisotropicCovMatrix (d : ℕ) (lam ρ θ : ℝ) :
    Matrix (Grid2D d) (Grid2D d) ℝ :=
  Matrix.of fun s s' ↦ Real.exp (-anisotropicNorm ρ θ (gridPoint s - gridPoint s') / lam)

/-- Unfolding lemma for `repairedAnisotropicCovMatrix`. -/
theorem repairedAnisotropicCovMatrix_def (d : ℕ) (lam ρ θ : ℝ) :
    repairedAnisotropicCovMatrix d lam ρ θ = Matrix.of fun s s' ↦
      Real.exp (-anisotropicNorm ρ θ (gridPoint s - gridPoint s') / lam) := by rfl

/-- Entrywise evaluation of `repairedAnisotropicCovMatrix`. -/
@[grind =]
theorem repairedAnisotropicCovMatrix_apply {d : ℕ} (lam ρ θ : ℝ) (s s' : Grid2D d) :
    repairedAnisotropicCovMatrix d lam ρ θ s s' =
      Real.exp (-anisotropicNorm ρ θ (gridPoint s - gridPoint s') / lam) := by rfl

/-- Diagonal entries of `repairedAnisotropicCovMatrix` equal `1`. -/
@[grind =]
theorem repairedAnisotropicCovMatrix_diag {d : ℕ} (lam ρ θ : ℝ) (s : Grid2D d) :
    repairedAnisotropicCovMatrix d lam ρ θ s s = 1 := by simp [repairedAnisotropicCovMatrix_apply]

/-- **Positive Semidefiniteness of `repairedAnisotropicCovMatrix`**: for every range $\lambda > 0$
and all $(\rho, \theta) \in \mathbb{R}^2$,
`(repairedAnisotropicCovMatrix d lam ρ θ).PosSemidef`. -/
theorem posSemidef_repairedAnisotropicCovMatrix (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ρ θ : ℝ) : (repairedAnisotropicCovMatrix d lam ρ θ).PosSemidef := by
  let g : Grid2D d → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (anisotropyMatrix ρ θ).toEuclideanLin (gridPoint s)
  have hcnd : TauCeti.IsConditionallyNegDef
      (fun s s' : Grid2D d ↦ anisotropicNorm ρ θ (gridPoint s - gridPoint s')) := by
    refine ((TauCeti.isConditionallyNegDef_norm_sub_rpow
      (V := EuclideanSpace ℝ (Fin 2)) zero_lt_one one_le_two).comp g).congr fun s s' ↦ ?_
    rw [Real.rpow_one, anisotropicNorm_def]; simp [g, map_sub]
  have hEq : repairedAnisotropicCovMatrix d lam ρ θ = fun s s' : Grid2D d ↦
      Real.exp (-(lam⁻¹ * anisotropicNorm ρ θ (gridPoint s - gridPoint s'))) := by
    ext s s'; simp [repairedAnisotropicCovMatrix_apply, div_eq_inv_mul]
  rw [hEq]; exact hcnd.posSemidef_real_exp_of_nonneg (inv_nonneg.mpr hlam.le)

/-- **Exact Isotropic Recovery at $\rho = 1$**: for every $\lambda, \theta \in \mathbb{R}$,
`repairedAnisotropicCovMatrix d lam 1 θ = powerExpCovMatrix d 1 lam 1`. -/
theorem repairedAnisotropicCovMatrix_isotropic_eq_powerExpCovMatrix (d : ℕ) (lam θ : ℝ) :
    repairedAnisotropicCovMatrix d lam 1 θ = powerExpCovMatrix d 1 lam 1 := by
  ext s s'; rw [repairedAnisotropicCovMatrix_apply, powerExpCovMatrix_apply,
    anisotropicNorm_one_eq_norm, Real.rpow_one, one_pow, one_mul, neg_div]

/-- Gaussian random field measure $\mathcal{N}(\bm{\mu}, \Sigma^{\mathrm{ani}}_{\lambda, \rho,
\theta})$ on `EuclideanSpace ℝ (Grid2D d)` with repaired geometric-anisotropy covariance. -/
noncomputable def anisotropicGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (lam ρ θ : ℝ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  multivariateGaussian μ (repairedAnisotropicCovMatrix d lam ρ θ)

/-- Unfolding lemma for `anisotropicGaussianField`. -/
theorem anisotropicGaussianField_def {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d)) (lam ρ θ : ℝ) :
    anisotropicGaussianField μ lam ρ θ =
      multivariateGaussian μ (repairedAnisotropicCovMatrix d lam ρ θ) := by rfl

/-- Every `anisotropicGaussianField` is a Gaussian measure. -/
instance isGaussian_anisotropicGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    (lam ρ θ : ℝ) : IsGaussian (anisotropicGaussianField μ lam ρ θ) := by
  rw [anisotropicGaussianField_def]; infer_instance

/-- Every `anisotropicGaussianField` is a probability measure. -/
instance isProbabilityMeasure_anisotropicGaussianField {d : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D d)) (lam ρ θ : ℝ) :
    IsProbabilityMeasure (anisotropicGaussianField μ lam ρ θ) := inferInstance

/-- `anisotropicGaussianField μ lam ρ θ` belongs to `probMomentClass p` for every `p ≠ ∞`. -/
theorem mem_probMomentClass_anisotropicGaussianField {d : ℕ}
    (μ : EuclideanSpace ℝ (Grid2D d)) (lam ρ θ : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    anisotropicGaussianField μ lam ρ θ ∈ probMomentClass p (EuclideanSpace ℝ (Grid2D d)) :=
  ⟨inferInstance, IsGaussian.memLp_id _ p hp⟩

/-- Univariate marginal of `anisotropicGaussianField`: for $\lambda > 0$, projecting at site `s`
yields $\mathcal{N}(\mu_s, 1)$ independently of $(\rho, \theta)$. -/
theorem map_siteProj_anisotropicGaussianField {d : ℕ} (μ : EuclideanSpace ℝ (Grid2D d))
    {lam : ℝ} (hlam : 0 < lam) (ρ θ : ℝ) (s : Grid2D d) :
    (anisotropicGaussianField μ lam ρ θ).map (siteProj s) = gaussianReal (μ s) 1 := by
  have hpsd := posSemidef_repairedAnisotropicCovMatrix d hlam ρ θ
  rw [anisotropicGaussianField_def, siteProj_eq_inner_single s,
    TauCeti.Probability.map_inner_multivariateGaussian μ _ hpsd,
    inner_single_toEuclideanLin_single, repairedAnisotropicCovMatrix_diag, Real.toNNReal_one]
  simp [EuclideanSpace.inner_single_left]

/-- Ideal anisotropic Gaussian forecast ($\lambda_0 = 3, \rho_0 = 2, \theta_0 = \pi / 4$). -/
noncomputable def anisoIdealForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  anisotropicGaussianField 0 3 2 (Real.pi / 4)

theorem anisoIdealForecast_def (d : ℕ) :
    anisoIdealForecast d = anisotropicGaussianField 0 3 2 (Real.pi / 4) := by rfl

/-- Small-angle anisotropic Gaussian forecast ($\lambda_0 = 3, \rho_0 = 2, \theta = 0$). -/
noncomputable def anisoSmallAngleForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  anisotropicGaussianField 0 3 2 0

theorem anisoSmallAngleForecast_def (d : ℕ) :
    anisoSmallAngleForecast d = anisotropicGaussianField 0 3 2 0 := by rfl

/-- Large-angle anisotropic Gaussian forecast ($\lambda_0 = 3, \rho_0 = 2, \theta = \pi / 2$). -/
noncomputable def anisoLargeAngleForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  anisotropicGaussianField 0 3 2 (Real.pi / 2)

theorem anisoLargeAngleForecast_def (d : ℕ) :
    anisoLargeAngleForecast d = anisotropicGaussianField 0 3 2 (Real.pi / 2) := by rfl

/-- Isotropic forecast within the anisotropic family ($\lambda_0 = 3, \rho = 1,
\theta_0 = \pi / 4$). -/
noncomputable def anisoIsotropicForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  anisotropicGaussianField 0 3 1 (Real.pi / 4)

theorem anisoIsotropicForecast_def (d : ℕ) :
    anisoIsotropicForecast d = anisotropicGaussianField 0 3 1 (Real.pi / 4) := by rfl

/-- Over-anisotropic Gaussian forecast ($\lambda_0 = 3, \rho = 3, \theta_0 = \pi / 4$). -/
noncomputable def anisoOverForecast (d : ℕ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  anisotropicGaussianField 0 3 3 (Real.pi / 4)

theorem anisoOverForecast_def (d : ℕ) :
    anisoOverForecast d = anisotropicGaussianField 0 3 3 (Real.pi / 4) := by rfl

/-- `anisoIsotropicForecast d` coincides identically with `simIdealForecast d`. -/
theorem anisoIsotropicForecast_eq_simIdealForecast (d : ℕ) :
    anisoIsotropicForecast d = simIdealForecast d := by
  rw [anisoIsotropicForecast_def, anisotropicGaussianField_def, simIdealForecast_def,
    powerExpGaussianField_def, repairedAnisotropicCovMatrix_isotropic_eq_powerExpCovMatrix]

/-- All five competing anisotropic forecasts belong to `probMomentClass p` for every finite
`p ≠ ∞`. -/
theorem mem_probMomentClass_anisoForecasts (d : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    let ℱ := probMomentClass p (EuclideanSpace ℝ (Grid2D d))
    anisoIdealForecast d ∈ ℱ ∧ anisoSmallAngleForecast d ∈ ℱ ∧ anisoLargeAngleForecast d ∈ ℱ ∧
      anisoIsotropicForecast d ∈ ℱ ∧ anisoOverForecast d ∈ ℱ :=
  have hm := fun ρ θ ↦ mem_probMomentClass_anisotropicGaussianField (d := d) 0 3 ρ θ hp
  ⟨by rw [anisoIdealForecast_def]; exact hm _ _, by rw [anisoSmallAngleForecast_def]; exact hm _ _,
   by rw [anisoLargeAngleForecast_def]; exact hm _ _,
   by rw [anisoIsotropicForecast_def]; exact hm _ _, by rw [anisoOverForecast_def]; exact hm _ _⟩

/-- Inverse Euclidean distance variogram weight scheme: $w_{s, s'} = \|s - s'\|_2^{-1}$ for
$s \neq s'$ and $0$ on the diagonal $s = s'$ (Section 5.3). -/
noncomputable def invNormWeights {d : ℕ} (s s' : Grid2D d) : ℝ :=
  if s = s' then 0 else ‖gridPoint s - gridPoint s'‖⁻¹

/-- Unfolding lemma for `invNormWeights`. -/
theorem invNormWeights_def {d : ℕ} (s s' : Grid2D d) :
    invNormWeights s s' = if s = s' then 0 else ‖gridPoint s - gridPoint s'‖⁻¹ := by rfl

/-- Inverse anisotropic distance variogram weight scheme:
$w_{s, s'} = \|s - s'\|_{A(\rho, \theta)}^{-1}$ for $s \neq s'$ and $0$ on the diagonal $s = s'$
(Section 5.3). -/
noncomputable def invAnisoWeights {d : ℕ} (ρ θ : ℝ) (s s' : Grid2D d) : ℝ :=
  if s = s' then 0 else (anisotropicNorm ρ θ (gridPoint s - gridPoint s'))⁻¹

/-- Unfolding lemma for `invAnisoWeights`. -/
theorem invAnisoWeights_def {d : ℕ} (ρ θ : ℝ) (s s' : Grid2D d) :
    invAnisoWeights ρ θ s s' =
      if s = s' then 0 else (anisotropicNorm ρ θ (gridPoint s - gridPoint s'))⁻¹ := by rfl

/-- `invNormWeights` is everywhere nonnegative. -/
theorem invNormWeights_nonneg {d : ℕ} (s s' : Grid2D d) : 0 ≤ invNormWeights s s' := by
  rw [invNormWeights_def]; split_ifs <;> positivity

/-- `invAnisoWeights` is everywhere nonnegative. -/
theorem invAnisoWeights_nonneg {d : ℕ} (ρ θ : ℝ) (s s' : Grid2D d) :
    0 ≤ invAnisoWeights ρ θ s s' := by
  rw [invAnisoWeights_def]; split_ifs; exacts [le_rfl, inv_nonneg.mpr (norm_nonneg _)]

/-- At isotropic axis ratio $\rho = 1$, `invAnisoWeights 1 θ` reduces identically to
`invNormWeights`. -/
theorem invAnisoWeights_one_eq_invNormWeights {d : ℕ} (θ : ℝ) (s s' : Grid2D d) :
    invAnisoWeights 1 θ s s' = invNormWeights s s' := by
  rw [invAnisoWeights_def, invNormWeights_def, anisotropicNorm_one_eq_norm]

private theorem isProperScoringRule_spatialVariogramScore_of_nonneg {d : ℕ} {p : ℝ} (hp : 0 < p)
    {w : Grid2D d → Grid2D d → ℝ} (hw : ∀ s s', 0 ≤ w s s') :
    IsProperScoringRule (spatialVariogramScore p w)
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Grid2D d))) := by
  have hEq : spatialVariogramScore p w = aggregateScoringRule Finset.univ (fun _ ↦ 1) (fun s ↦
      aggregateTransformScoringRule Finset.univ (w s)
        (fun s' ↦ spatialVariogramTransform p s s') univariateSE) := by
    ext F y; rw [spatialVariogramScore_def, aggregateScoringRule_apply]
    simp_rw [one_mul, aggregateTransformScoringRule_apply]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    have hmean : mean1D (F.map (spatialVariogramTransform p s s')) = ∫ x, |x s - x s'| ^ p ∂F := by
      simpa [mean1D_def, spatialVariogramTransform_apply] using integral_map
        (measurable_spatialVariogramTransform p s s').aemeasurable aestronglyMeasurable_id
    rw [univariateSE_apply, hmean, spatialVariogramTransform_apply]
  rw [hEq]
  refine isProperScoringRule_aggregateScoringRule (fun _ _ ↦ zero_le_one) fun s _ ↦
    isProperScoringRule_aggregateTransformScoringRule (fun s' _ ↦ hw s s')
      (fun s' _ ↦ measurable_spatialVariogramTransform p s s') fun s' _ ↦
      isProperScoringRule_univariateSE.mono ?_
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨map_mem_probClass (spatialVariogramTransform p s s') hF.1, ?_⟩
  rw [memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_spatialVariogramTransform p s s').aemeasurable]
  have hrpow := hF.2.norm_rpow_div (ENNReal.ofReal p)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hrpow
  refine ((hrpow.congr_norm (continuous_norm.measurable.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal hp.le])).const_mul (2 ^ p)).mono'
    (measurable_spatialVariogramTransform p s s').aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Function.comp_apply, id_eq, spatialVariogramTransform_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact (Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans <|
    (add_le_add (PiLp.norm_apply_le x s) (PiLp.norm_apply_le x s')).trans_eq (by ring))
    hp.le).trans_eq (Real.mul_rpow zero_le_two (norm_nonneg x))

/-- Propriety of `spatialVariogramScore` with inverse Euclidean distance weights `invNormWeights`
on $\mathcal{P}_{2p}(\mathbb{R}^{\mathcal{D}})$ for `0 < p`. -/
theorem isProperScoringRule_spatialVariogramScore_invNormWeights {d : ℕ} {p : ℝ} (hp : 0 < p) :
    IsProperScoringRule (spatialVariogramScore p (invNormWeights (d := d)))
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Grid2D d))) :=
  isProperScoringRule_spatialVariogramScore_of_nonneg hp invNormWeights_nonneg

/-- Propriety of `spatialVariogramScore` with inverse anisotropic distance weights
`invAnisoWeights ρ θ` on $\mathcal{P}_{2p}(\mathbb{R}^{\mathcal{D}})$ for `0 < p`. -/
theorem isProperScoringRule_spatialVariogramScore_invAnisoWeights {d : ℕ} {p : ℝ} (hp : 0 < p)
    (ρ θ : ℝ) :
    IsProperScoringRule (spatialVariogramScore p (invAnisoWeights (d := d) ρ θ))
      (probMomentClass (ENNReal.ofReal (2 * p)) (EuclideanSpace ℝ (Grid2D d))) :=
  isProperScoringRule_spatialVariogramScore_of_nonneg hp (invAnisoWeights_nonneg ρ θ)

end GeometricAnisotropy

/-! ### Section 5.4: Double-Penalty Nugget Models and Patch Variance Reduction -/

section DoublePenaltyModels

/-- Additive-noised Gaussian random field forecast with sitewise mean shifts `μ_eps`. -/
noncomputable def additiveNoisedField {d : ℕ} (μ_eps : EuclideanSpace ℝ (Grid2D d))
    (σ lam β : ℝ) : Measure (EuclideanSpace ℝ (Grid2D d)) :=
  powerExpGaussianField μ_eps σ lam β

/-- Unfolding lemma for `additiveNoisedField`. -/
theorem additiveNoisedField_def {d : ℕ} (μ_eps : EuclideanSpace ℝ (Grid2D d)) (σ lam β : ℝ) :
    additiveNoisedField μ_eps σ lam β = powerExpGaussianField μ_eps σ lam β := by rfl

/-- Site marginal of `additiveNoisedField` at `s` is $\mathcal{N}(\epsilon_s, \sigma^2)$ when
$\lambda > 0$ and $\beta \in (0, 2]$. -/
theorem map_siteProj_additiveNoisedField {d : ℕ} (μ_eps : EuclideanSpace ℝ (Grid2D d))
    (σ : ℝ) {lam β : ℝ} (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (s : Grid2D d) :
    (additiveNoisedField μ_eps σ lam β).map (siteProj s) =
      gaussianReal (μ_eps s) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) :=
  additiveNoisedField_def μ_eps σ lam β ▸ map_siteProj_powerExpGaussianField μ_eps σ hlam hβ₀ hβ₂ s

/-- Multiplicative-noised spatial covariance matrix $D_\eta \Sigma D_\eta$ with diagonal scaling
$D_\eta = \mathrm{diag}(1 + \eta_s)_{s \in \mathcal{D}}$. -/
noncomputable def multiplicativeNoisedCovMatrix (d : ℕ) (σ lam β : ℝ) (η : Grid2D d → ℝ) :
    Matrix (Grid2D d) (Grid2D d) ℝ :=
  Matrix.diagonal (fun s ↦ 1 + η s) * powerExpCovMatrix d σ lam β *
    Matrix.diagonal (fun s ↦ 1 + η s)

/-- Unfolding lemma for `multiplicativeNoisedCovMatrix`. -/
theorem multiplicativeNoisedCovMatrix_def (d : ℕ) (σ lam β : ℝ) (η : Grid2D d → ℝ) :
    multiplicativeNoisedCovMatrix d σ lam β η =
      Matrix.diagonal (fun s ↦ 1 + η s) * powerExpCovMatrix d σ lam β *
        Matrix.diagonal (fun s ↦ 1 + η s) := by rfl

/-- Entrywise evaluation of `multiplicativeNoisedCovMatrix`. -/
@[grind =]
theorem multiplicativeNoisedCovMatrix_apply {d : ℕ} (σ lam β : ℝ) (η : Grid2D d → ℝ)
    (s s' : Grid2D d) :
    multiplicativeNoisedCovMatrix d σ lam β η s s' =
      (1 + η s) * powerExpCovMatrix d σ lam β s s' * (1 + η s') := by
  rw [multiplicativeNoisedCovMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, mul_assoc]

/-- Positive semidefiniteness of `multiplicativeNoisedCovMatrix` for $\lambda > 0$ and
$\beta \in (0, 2]$. -/
theorem posSemidef_multiplicativeNoisedCovMatrix (d : ℕ) (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (η : Grid2D d → ℝ) :
    (multiplicativeNoisedCovMatrix d σ lam β η).PosSemidef := by
  rw [multiplicativeNoisedCovMatrix_def]
  simpa [Matrix.diagonal_conjTranspose, star_trivial] using
    (posSemidef_powerExpCovMatrix d σ hlam hβ₀ hβ₂).mul_mul_conjTranspose_same
      (Matrix.diagonal (fun s : Grid2D d ↦ 1 + η s))

/-- Zero-mean Gaussian random field forecast with multiplicative-noised covariance. -/
noncomputable def multiplicativeNoisedField {d : ℕ} (σ lam β : ℝ) (η : Grid2D d → ℝ) :
    Measure (EuclideanSpace ℝ (Grid2D d)) :=
  multivariateGaussian 0 (multiplicativeNoisedCovMatrix d σ lam β η)

/-- Unfolding lemma for `multiplicativeNoisedField`. -/
theorem multiplicativeNoisedField_def {d : ℕ} (σ lam β : ℝ) (η : Grid2D d → ℝ) :
    multiplicativeNoisedField σ lam β η =
      multivariateGaussian 0 (multiplicativeNoisedCovMatrix d σ lam β η) := by rfl

/-- Site marginal of `multiplicativeNoisedField` at `s` is
$\mathcal{N}(0, \sigma^2 (1 + \eta_s)^2)$ when $\lambda > 0$ and $\beta \in (0, 2]$. -/
theorem map_siteProj_multiplicativeNoisedField {d : ℕ} (σ : ℝ) {lam β : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (η : Grid2D d → ℝ) (s : Grid2D d) :
    (multiplicativeNoisedField σ lam β η).map (siteProj s) =
      gaussianReal 0
        (NNReal.mk (σ ^ 2 * (1 + η s) ^ 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) := by
  have hpsd := posSemidef_multiplicativeNoisedCovMatrix d σ hlam hβ₀ hβ₂ η
  rw [multiplicativeNoisedField_def, siteProj_eq_inner_single s,
    TauCeti.Probability.map_inner_multivariateGaussian 0 _ hpsd, inner_zero_right,
    inner_single_toEuclideanLin_single, multiplicativeNoisedCovMatrix_apply,
    powerExpCovMatrix_diag σ lam hβ₀ s,
    show (1 + η s) * σ ^ 2 * (1 + η s) = σ ^ 2 * (1 + η s) ^ 2 by ring,
    Real.toNNReal_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- Centeredness of `patchMean P (ε ·)` when every site noise variable `ε · s` (`s ∈ P`) is
centered. -/
theorem integral_patchMean_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Finset ι} {ε : Ω → EuclideanSpace ℝ ι}
    (hint : ∀ s ∈ P, Integrable (fun ω ↦ ε ω s) μ) (hmean : ∀ s ∈ P, ∫ ω, ε ω s ∂μ = 0) :
    ∫ ω, patchMean P (ε ω) ∂μ = 0 := by
  simp_rw [patchMean_apply]
  rw [integral_const_mul, integral_finsetSum P hint, Finset.sum_eq_zero hmean, mul_zero]

/-- **Patch-Averaging Variance Reduction Identity**: for pairwise independent site noise variables
`ε · s` across a nonempty patch `P` with common variance `v_noise`, the variance of
`patchMean P (ε ·)` equals `v_noise / |P|`. -/
theorem variance_patchMean_eq_div_card {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Finset ι} (hP : P.Nonempty)
    {ε : Ω → EuclideanSpace ℝ ι} {v_noise : ℝ}
    (hL2 : ∀ s ∈ P, MemLp (fun ω ↦ ε ω s) 2 μ)
    (hindep : Set.Pairwise (P : Set ι) fun s s' ↦ IndepFun (fun ω ↦ ε ω s) (fun ω ↦ ε ω s') μ)
    (hvar : ∀ s ∈ P, variance (fun ω ↦ ε ω s) μ = v_noise) :
    variance (fun ω ↦ patchMean P (ε ω)) μ = v_noise / (P.card : ℝ) := by
  classical
  have hEq : (fun ω ↦ patchMean P (ε ω)) =
      fun ω ↦ (P.card : ℝ)⁻¹ * (∑ s ∈ P, fun ω' ↦ ε ω' s) ω :=
    funext fun ω ↦ by simp [patchMean_apply]
  rw [hEq, variance_const_mul, variance_sum' hL2]
  have hinner : ∀ s ∈ P, (∑ s' ∈ P, covariance (fun ω ↦ ε ω s) (fun ω ↦ ε ω s') μ) =
      v_noise := fun s hs ↦ by
    rw [Finset.sum_eq_single s (fun s' hs' hne ↦
      (hindep hs hs' hne.symm).covariance_eq_zero (hL2 s hs) (hL2 s' hs'))
      (fun hnot ↦ absurd hs hnot), covariance_self (hL2 s hs).aemeasurable, hvar s hs]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  field_simp

/-- **Strict Monotone Decrease of Patch-Mean Noise Variance with Patch Size**: for independent
site noise of positive variance `0 < v_noise`, enlarging patch cardinality from `|P₁|` (`P₁`
nonempty) to `|P₂| > |P₁|` strictly reduces the variance of `patchMean`. -/
theorem variance_patchMean_strictAnti_card {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P₁ P₂ : Finset ι} (hP₁ : P₁.Nonempty)
    (hcard : P₁.card < P₂.card) {ε : Ω → EuclideanSpace ℝ ι} {v_noise : ℝ} (hv : 0 < v_noise)
    (hL2₁ : ∀ s ∈ P₁, MemLp (fun ω ↦ ε ω s) 2 μ) (hL2₂ : ∀ s ∈ P₂, MemLp (fun ω ↦ ε ω s) 2 μ)
    (hindep₁ : Set.Pairwise (P₁ : Set ι) fun s s' ↦ IndepFun (fun ω ↦ ε ω s) (fun ω ↦ ε ω s') μ)
    (hindep₂ : Set.Pairwise (P₂ : Set ι) fun s s' ↦ IndepFun (fun ω ↦ ε ω s) (fun ω ↦ ε ω s') μ)
    (hvar₁ : ∀ s ∈ P₁, variance (fun ω ↦ ε ω s) μ = v_noise)
    (hvar₂ : ∀ s ∈ P₂, variance (fun ω ↦ ε ω s) μ = v_noise) :
    variance (fun ω ↦ patchMean P₂ (ε ω)) μ < variance (fun ω ↦ patchMean P₁ (ε ω)) μ := by
  rw [variance_patchMean_eq_div_card (Finset.card_pos.mp (lt_trans hP₁.card_pos hcard))
      hL2₂ hindep₂ hvar₂, variance_patchMean_eq_div_card hP₁ hL2₁ hindep₁ hvar₁]
  exact div_lt_div_of_pos_left hv (Nat.cast_pos.mpr hP₁.card_pos) (Nat.cast_lt.mpr hcard)

end DoublePenaltyModels

end Papers.arxiv_2407_00650
