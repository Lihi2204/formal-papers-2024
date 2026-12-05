module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Edwin Fong, David T.
   Frazier, Jeremias Knoblauch, "Predictive performance of power posteriors", arXiv:2408.08806,
   https://arxiv.org/abs/2408.08806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2408_08806.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Tempered Linear Regression, Conjugate Beta-Binomial Prediction, and Small-Sample Plug-In Unsafety

Analytical derivations and exact measure-theoretic identities under standard Lean axioms for
tempered Bayesian linear regression under outlier contamination, conjugate tempered Beta-Bernoulli /
Beta-Binomial prediction, leave-one-out cross-validation scores, and the small-sample unsafety of
the maximum-likelihood plug-in predictive distribution relative to every finite temperature.

## Main declarations

* `Papers.arxiv_2408_08806.linRegOutlierTarget`,
  `Papers.arxiv_2408_08806.linRegOutlierTargetDensity`,
  `Papers.arxiv_2408_08806.linRegLikelihood`: outlier-contaminated Gaussian mixture target law
  $(1 - \epsilon)\mathcal{N}(X_i^\top \beta^\star, {\sigma^\star}^2) +
  \epsilon \mathcal{N}(0, \delta^2)$ and Gaussian linear-regression sample likelihood.
* `Papers.arxiv_2408_08806.linRegPosteriorPrecision`,
  `Papers.arxiv_2408_08806.linRegPosteriorCov`,
  `Papers.arxiv_2408_08806.linRegPosteriorMean`,
  `Papers.arxiv_2408_08806.linRegCompletionConst`: tempered posterior precision
  $\Sigma_n^{-1} = (\tau / {\sigma^\star}^2) X^\top X + \Sigma_0^{-1}$, positive-definite posterior
  covariance $\Sigma_n$, posterior mean $\beta_n = (\tau / {\sigma^\star}^2) \Sigma_n X^\top y$,
  and exact quadratic completion of the square (`linReg_completion_of_square_dotProduct` and
  `linReg_completion_of_square_euclidean`).
* `Papers.arxiv_2408_08806.powerPosterior_linReg_eq_multivariateGaussian`,
  `Papers.arxiv_2408_08806.predictiveMeasure_multivariateGaussian_linReg`,
  `Papers.arxiv_2408_08806.predictiveDensity_multivariateGaussian_linReg`,
  `Papers.arxiv_2408_08806.predictiveMeasure_powerPosterior_linReg`,
  `Papers.arxiv_2408_08806.linRegLooElpd`: exact multivariate Gaussian identity for the tempered
  linear-regression `powerPosterior`, exact univariate Gaussian posterior `predictiveMeasure` and
  `predictiveDensity` at a new covariate $\tilde{X}$, and leave-one-out log predictive score.
* `Papers.arxiv_2408_08806.bernoulliKernelDensity`,
  `Papers.arxiv_2408_08806.powerPosterior_betaMeasure_eq`,
  `Papers.arxiv_2408_08806.predictiveMeasure_betaMeasure_eq_bernoulliMeasure`,
  `Papers.arxiv_2408_08806.predictiveMeasure_temperedBeta_eq_bernoulliMeasure`,
  `Papers.arxiv_2408_08806.betaBinomialLooElpd`: conjugate tempered Beta posterior identity
  $\mathrm{Beta}(\tau x + \alpha, \tau z + \beta)$, Beta-Binomial(1) posterior `predictiveMeasure`
  on `Bool`, and leave-one-out cross-validation score.
* `Papers.arxiv_2408_08806.predictiveTvDist_bernoulliMeasure`,
  `Papers.arxiv_2408_08806.measureReal_pi_bernoulliMeasure_all_false`,
  `Papers.arxiv_2408_08806.measureReal_pi_bernoulliMeasure_all_false_pos`,
  `Papers.arxiv_2408_08806.predictiveTvDist_le_plugIn_all_false`,
  `Papers.arxiv_2408_08806.klDiv_bernoulliMeasure_zero_right_eq_top`,
  `Papers.arxiv_2408_08806.predictiveTvDist_temperedAllFailures_lt`,
  `Papers.arxiv_2408_08806.klDiv_temperedAllFailures_lt_top`,
  `Papers.arxiv_2408_08806.plugIn_unsafe_and_finite_temperature_strictly_better`: small-sample
  unsafety of the plug-in predictive on the all-failures event (occurring with probability
  $(1 - \theta^\star)^n$) for $1 / 2 < \theta^\star \le 1$, and strict superiority of every finite
  temperature $0 < \tau < \infty$ in both total variation and Kullback–Leibler divergence.

## Source correspondence

* `tex/body.tex` (arXiv:2408.08806):
  Section 5 (`sec:additional-numerical-experiments`, lines 160–196), including the small-sample
  Bernoulli all-failures analysis for $0.5 < \theta^\star \le 1$ (lines 165–170).
* `tex/supp.tex` (arXiv:2408.08806):
  Appendix B.4 (lines 456–526, outlier-contaminated linear regression, quadratic completion of the
  square, tempered Gaussian posterior, posterior predictive `eq:linreg-posterior-pred`, and
  leave-one-out `ELPD`) and Appendix B.5 (lines 527–551, conjugate tempered Beta-Bernoulli
  posterior, Beta-Binomial(1) posterior predictive, and leave-one-out `ELPD`).

## Formalization Notes

None.
-/

public section

open Complex Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_08806

/-! ### 1. Tempered Bayesian Linear Regression and Outlier Misspecification -/

section LinearRegression
variable {m p : Type*}

/-- Outlier-contaminated univariate Gaussian mixture target distribution
$(1 - \epsilon)\mathcal{N}(x^\top \beta^\star, {\sigma^\star}^2) +
\epsilon \mathcal{N}(0, \delta^2)$ for a covariate vector `x`. -/
noncomputable def linRegOutlierTarget [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - (ε : ℝ)) •
      gaussianReal (dotProduct x βStar.ofLp) (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) +
    ENNReal.ofReal (ε : ℝ) • gaussianReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ))
/-- Definitional unfolding of `linRegOutlierTarget`. -/
theorem linRegOutlierTarget_def [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) :
    linRegOutlierTarget ε x βStar σStar δ =
      ENNReal.ofReal (1 - (ε : ℝ)) •
          gaussianReal (dotProduct x βStar.ofLp) (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) +
        ENNReal.ofReal (ε : ℝ) • gaussianReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ)) := by rfl
/-- At $\epsilon = 0$, `linRegOutlierTarget` reduces to $\mathcal{N}(x^\top \beta^\star,
{\sigma^\star}^2)$. -/
@[simp, grind =] theorem linRegOutlierTarget_zero [Fintype p] (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) :
    linRegOutlierTarget 0 x βStar σStar δ =
      gaussianReal (dotProduct x βStar.ofLp) (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) := by
  simp [linRegOutlierTarget_def]
/-- At $\epsilon = 1$, `linRegOutlierTarget` reduces to $\mathcal{N}(0, \delta^2)$. -/
@[simp, grind =] theorem linRegOutlierTarget_one [Fintype p] (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) :
    linRegOutlierTarget 1 x βStar σStar δ =
      gaussianReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ)) := by
  simp [linRegOutlierTarget_def]
/-- `linRegOutlierTarget` is a probability measure on `ℝ` for every `ε : unitInterval`. -/
instance instIsProbabilityMeasureLinRegOutlierTarget [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) :
    IsProbabilityMeasure (linRegOutlierTarget ε x βStar σStar δ) where
  measure_univ := by
    have hε0 : 0 ≤ (ε : ℝ) := unitInterval.nonneg ε
    have hε1 : 0 ≤ 1 - (ε : ℝ) := unitInterval.one_sub_nonneg ε
    simp [linRegOutlierTarget_def, ← ENNReal.ofReal_add hε1 hε0]

/-- Lebesgue density of the outlier-contaminated target distribution when both component standard
deviations are nonzero. -/
noncomputable def linRegOutlierTargetDensity [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ y : ℝ) : ℝ :=
  (1 - (ε : ℝ)) * gaussianPDFReal (dotProduct x βStar.ofLp)
      (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) y +
    (ε : ℝ) * gaussianPDFReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ)) y
/-- Definitional unfolding of `linRegOutlierTargetDensity`. -/
theorem linRegOutlierTargetDensity_def [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) (σStar δ : ℝ) :
    linRegOutlierTargetDensity ε x βStar σStar δ = fun y ↦
      (1 - (ε : ℝ)) * gaussianPDFReal (dotProduct x βStar.ofLp)
          (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) y +
        (ε : ℝ) * gaussianPDFReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ)) y := by rfl
/-- Pointwise evaluation of `linRegOutlierTargetDensity`. -/
@[simp, grind =] theorem linRegOutlierTargetDensity_apply [Fintype p] (ε : unitInterval)
    (x : p → ℝ) (βStar : EuclideanSpace ℝ p) (σStar δ y : ℝ) :
    linRegOutlierTargetDensity ε x βStar σStar δ y =
      (1 - (ε : ℝ)) * gaussianPDFReal (dotProduct x βStar.ofLp)
          (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) y +
        (ε : ℝ) * gaussianPDFReal 0 (NNReal.mk (δ ^ 2) (sq_nonneg δ)) y := by rfl
/-- When $\sigma^\star \ne 0$ and $\delta \ne 0$, `linRegOutlierTarget` has Lebesgue density
`linRegOutlierTargetDensity`. -/
theorem linRegOutlierTarget_eq_withDensity [Fintype p] (ε : unitInterval) (x : p → ℝ)
    (βStar : EuclideanSpace ℝ p) {σStar δ : ℝ} (hσ : σStar ≠ 0) (hδ : δ ≠ 0) :
    linRegOutlierTarget ε x βStar σStar δ =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (linRegOutlierTargetDensity ε x βStar σStar δ y)) := by
  set v₁ : ℝ≥0 := NNReal.mk (σStar ^ 2) (sq_nonneg σStar)
  set v₂ : ℝ≥0 := NNReal.mk (δ ^ 2) (sq_nonneg δ)
  have hv₁ : v₁ ≠ 0 := fun h ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hv₂ : v₂ ≠ 0 := fun h ↦ hδ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hε0 : 0 ≤ (ε : ℝ) := unitInterval.nonneg ε
  have hε1 : 0 ≤ 1 - (ε : ℝ) := unitInterval.one_sub_nonneg ε
  ext s hs
  have happly : linRegOutlierTarget ε x βStar σStar δ s =
      ENNReal.ofReal (1 - (ε : ℝ)) * gaussianReal (dotProduct x βStar.ofLp) v₁ s +
        ENNReal.ofReal (ε : ℝ) * gaussianReal 0 v₂ s := by
    simp [linRegOutlierTarget_def, v₁, v₂]
  rw [happly, gaussianReal_apply _ hv₁ s, gaussianReal_apply _ hv₂ s, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _),
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _),
    ← lintegral_add_left ((measurable_gaussianPDF _ _).const_mul _)]
  refine lintegral_congr fun y ↦ ?_
  simp only [gaussianPDF_def, linRegOutlierTargetDensity_apply, v₁, v₂]
  rw [← ENNReal.ofReal_mul hε1, ← ENNReal.ofReal_mul hε0,
    ← ENNReal.ofReal_add (mul_nonneg hε1 (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg hε0 (gaussianPDFReal_nonneg _ _ _))]

/-- Gaussian linear-regression sample likelihood
$f_\beta(y \mid X) = \prod_{i \in m} \mathcal{N}(y_i;\, X_i^\top \beta, {\sigma^\star}^2)$. -/
noncomputable def linRegLikelihood [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (σStar : ℝ) (β : EuclideanSpace ℝ p) : ℝ :=
  ∏ i : m, gaussianPDFReal (dotProduct (X i) β.ofLp) (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) (y i)
/-- Definitional unfolding of `linRegLikelihood`. -/
theorem linRegLikelihood_def [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ) (σStar : ℝ) :
    linRegLikelihood X y σStar = fun β : EuclideanSpace ℝ p ↦
      ∏ i : m, gaussianPDFReal (dotProduct (X i) β.ofLp)
        (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) (y i) := by rfl
/-- Pointwise evaluation of `linRegLikelihood`. -/
@[simp, grind =] theorem linRegLikelihood_apply [Fintype m] [Fintype p] (X : Matrix m p ℝ)
    (y : m → ℝ) (σStar : ℝ) (β : EuclideanSpace ℝ p) :
    linRegLikelihood X y σStar β =
      ∏ i : m, gaussianPDFReal (dotProduct (X i) β.ofLp)
        (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) (y i) := by rfl
/-- Nonnegativity of `linRegLikelihood`. -/
theorem linRegLikelihood_nonneg [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    (σStar : ℝ) (β : EuclideanSpace ℝ p) : 0 ≤ linRegLikelihood X y σStar β :=
  Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
/-- Strict positivity of `linRegLikelihood` whenever $\sigma^\star > 0$. -/
theorem linRegLikelihood_pos [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    {σStar : ℝ} (hσ : 0 < σStar) (β : EuclideanSpace ℝ p) :
    0 < linRegLikelihood X y σStar β :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ (y i)
    (fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h)))
/-- Measurability of `linRegLikelihood`. -/
@[fun_prop] theorem measurable_linRegLikelihood [Fintype m] [Fintype p] (X : Matrix m p ℝ)
    (y : m → ℝ) (σStar : ℝ) : Measurable (linRegLikelihood X y σStar) := by
  rw [linRegLikelihood_def]
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have hlin : Measurable fun β : EuclideanSpace ℝ p ↦ dotProduct (X i) β.ofLp := by
    simp only [dotProduct]; fun_prop
  exact measurable_uncurry_gaussianPDFReal.comp
    (hlin.prodMk (measurable_const.prodMk measurable_const))

/-- Tempered posterior precision $\Sigma_n^{-1} = (\tau / {\sigma^\star}^2) X^\top X +
\Sigma_0^{-1}$. -/
noncomputable def linRegPosteriorPrecision [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) : Matrix p p ℝ :=
  (τ / σStar ^ 2) • (Xᵀ * X) + S₀⁻¹
/-- Definitional unfolding of `linRegPosteriorPrecision`. -/
theorem linRegPosteriorPrecision_def [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) :
    linRegPosteriorPrecision S₀ X σStar τ = (τ / σStar ^ 2) • (Xᵀ * X) + S₀⁻¹ := by rfl
/-- Entrywise evaluation of `linRegPosteriorPrecision`. -/
@[simp, grind =] theorem linRegPosteriorPrecision_apply [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (j k : p) :
    linRegPosteriorPrecision S₀ X σStar τ j k = (τ / σStar ^ 2) * (Xᵀ * X) j k + S₀⁻¹ j k := by rfl
/-- Equivalence of `linRegPosteriorPrecision` with $(\tau \, {\sigma^\star}^{-2}) X^\top X +
\Sigma_0^{-1}$. -/
theorem linRegPosteriorPrecision_eq_zpow [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) :
    linRegPosteriorPrecision S₀ X σStar τ = (τ * σStar ^ (-2 : ℤ)) • (Xᵀ * X) + S₀⁻¹ := by
  rw [linRegPosteriorPrecision_def, _root_.zpow_neg, zpow_ofNat, div_eq_mul_inv]
/-- At $\tau = 0$, `linRegPosteriorPrecision` reduces to `S₀⁻¹`. -/
@[simp, grind =] theorem linRegPosteriorPrecision_zero_temp [Fintype m] [Fintype p]
    [DecidableEq p] (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar : ℝ) :
    linRegPosteriorPrecision S₀ X σStar 0 = S₀⁻¹ := by simp [linRegPosteriorPrecision_def]
/-- Positive definiteness of `linRegPosteriorPrecision` when `S₀.PosDef` and `0 ≤ τ`. -/
theorem posDef_linRegPosteriorPrecision [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : (linRegPosteriorPrecision S₀ X σStar τ).PosDef := by
  rw [linRegPosteriorPrecision_def]
  have hgram : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact hS₀.inv.posSemidef_add (hgram.smul (div_nonneg hτ (sq_nonneg σStar)))
/-- Symmetry of `linRegPosteriorPrecision` when `S₀.PosDef` and `0 ≤ τ`. -/
theorem isSymm_linRegPosteriorPrecision [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : (linRegPosteriorPrecision S₀ X σStar τ).IsSymm := by
  simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
    (posDef_linRegPosteriorPrecision hS₀ X σStar hτ).isHermitian

/-- Tempered posterior covariance $\Sigma_n = ((\tau / {\sigma^\star}^2) X^\top X +
\Sigma_0^{-1})^{-1}$. -/
noncomputable def linRegPosteriorCov [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) : Matrix p p ℝ :=
  (linRegPosteriorPrecision S₀ X σStar τ)⁻¹
/-- Definitional unfolding of `linRegPosteriorCov`. -/
theorem linRegPosteriorCov_def [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) :
    linRegPosteriorCov S₀ X σStar τ = (linRegPosteriorPrecision S₀ X σStar τ)⁻¹ := by rfl
/-- Positive definiteness of `linRegPosteriorCov` for `S₀.PosDef` and `0 ≤ τ`. -/
theorem posDef_linRegPosteriorCov [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) : (linRegPosteriorCov S₀ X σStar τ).PosDef :=
  (posDef_linRegPosteriorPrecision hS₀ X σStar hτ).inv
/-- Invertibility identity `(linRegPosteriorCov S₀ X σStar τ)⁻¹ = linRegPosteriorPrecision ...`. -/
theorem inv_linRegPosteriorCov [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (σStar : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (linRegPosteriorCov S₀ X σStar τ)⁻¹ = linRegPosteriorPrecision S₀ X σStar τ := by
  have hM := posDef_linRegPosteriorPrecision hS₀ X σStar hτ
  exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
/-- At $\tau = 0$ with `S₀.PosDef`, `linRegPosteriorCov` recovers `S₀`. -/
theorem linRegPosteriorCov_zero_temp [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (σStar : ℝ) :
    linRegPosteriorCov S₀ X σStar 0 = S₀ := by
  rw [linRegPosteriorCov_def, linRegPosteriorPrecision_zero_temp]
  exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')

/-- Tempered posterior mean $\beta_n = (\tau / {\sigma^\star}^2) \Sigma_n X^\top y$. -/
noncomputable def linRegPosteriorMean [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) : p → ℝ :=
  (τ / σStar ^ 2) • (linRegPosteriorCov S₀ X σStar τ).mulVec (Xᵀ.mulVec y)
/-- Definitional unfolding of `linRegPosteriorMean`. -/
theorem linRegPosteriorMean_def [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) :
    linRegPosteriorMean S₀ X y σStar τ =
      (τ / σStar ^ 2) • (linRegPosteriorCov S₀ X σStar τ).mulVec (Xᵀ.mulVec y) := by rfl
/-- Coordinatewise evaluation of `linRegPosteriorMean`. -/
@[simp, grind =] theorem linRegPosteriorMean_apply [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) (j : p) :
    linRegPosteriorMean S₀ X y σStar τ j =
      (τ / σStar ^ 2) * ((linRegPosteriorCov S₀ X σStar τ).mulVec (Xᵀ.mulVec y)) j := by rfl
/-- At $\tau = 0$, `linRegPosteriorMean` vanishes. -/
@[simp, grind =] theorem linRegPosteriorMean_zero_temp [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar : ℝ) :
    linRegPosteriorMean S₀ X y σStar 0 = 0 := by simp [linRegPosteriorMean_def]
/-- At $y = 0$, `linRegPosteriorMean` vanishes. -/
@[simp, grind =] theorem linRegPosteriorMean_zero_resp [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) :
    linRegPosteriorMean S₀ X 0 σStar τ = 0 := by simp [linRegPosteriorMean_def]
/-- Normal equation $\Sigma_n^{-1} \beta_n = (\tau / {\sigma^\star}^2) X^\top y$. -/
theorem linRegPosteriorPrecision_mulVec_mean [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    (linRegPosteriorPrecision S₀ X σStar τ).mulVec (linRegPosteriorMean S₀ X y σStar τ) =
      (τ / σStar ^ 2) • (Xᵀ.mulVec y) := by
  have hM := posDef_linRegPosteriorPrecision hS₀ X σStar hτ
  have hMM_inv : linRegPosteriorPrecision S₀ X σStar τ *
      (linRegPosteriorPrecision S₀ X σStar τ)⁻¹ = 1 :=
    (linRegPosteriorPrecision S₀ X σStar τ).mul_nonsing_inv
      (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  rw [linRegPosteriorMean_def, linRegPosteriorCov_def, mulVec_smul, mulVec_mulVec, hMM_inv,
    one_mulVec]

/-- Constant term $C_n = \frac{1}{2} \beta_n^\top \Sigma_n^{-1} \beta_n -
\frac{\tau}{2{\sigma^\star}^2} y^\top y$ in the linear-regression completion of the square. -/
noncomputable def linRegCompletionConst [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (linRegPosteriorMean S₀ X y σStar τ)
      ((linRegPosteriorPrecision S₀ X σStar τ).mulVec (linRegPosteriorMean S₀ X y σStar τ)) -
    (τ / (2 * σStar ^ 2)) * dotProduct y y
/-- Definitional unfolding of `linRegCompletionConst`. -/
theorem linRegCompletionConst_def [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) :
    linRegCompletionConst S₀ X y σStar τ =
      (1 / 2 : ℝ) * dotProduct (linRegPosteriorMean S₀ X y σStar τ)
          ((linRegPosteriorPrecision S₀ X σStar τ).mulVec (linRegPosteriorMean S₀ X y σStar τ)) -
        (τ / (2 * σStar ^ 2)) * dotProduct y y := by rfl

/-- **Quadratic completion of the square (matrix/vector form)**: for `S₀.PosDef` and `0 ≤ τ`,
$-\frac{1}{2} \beta^\top \Sigma_0^{-1} \beta - \frac{\tau}{2{\sigma^\star}^2} (X\beta - y)^\top
(X\beta - y) = -\frac{1}{2} (\beta - \beta_n)^\top \Sigma_n^{-1} (\beta - \beta_n) + C_n$. -/
theorem linReg_completion_of_square_dotProduct [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (β : p → ℝ) :
    -(1 / 2 : ℝ) * dotProduct β (S₀⁻¹.mulVec β) -
        (τ / (2 * σStar ^ 2)) * dotProduct (X.mulVec β - y) (X.mulVec β - y) =
      -(1 / 2 : ℝ) * dotProduct (β - linRegPosteriorMean S₀ X y σStar τ)
          ((linRegPosteriorPrecision S₀ X σStar τ).mulVec
            (β - linRegPosteriorMean S₀ X y σStar τ)) +
        linRegCompletionConst S₀ X y σStar τ := by
  set M := linRegPosteriorPrecision S₀ X σStar τ
  set βn := linRegPosteriorMean S₀ X y σStar τ
  have hMsym : Mᵀ = M := isSymm_linRegPosteriorPrecision hS₀ X σStar hτ
  have hMβn : M.mulVec βn = (τ / σStar ^ 2) • (Xᵀ.mulVec y) :=
    linRegPosteriorPrecision_mulVec_mean hS₀ X y σStar hτ
  have hxt : dotProduct (X.mulVec β) (X.mulVec β) = dotProduct β ((Xᵀ * X).mulVec β) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hxy : dotProduct (X.mulVec β) y = dotProduct β (Xᵀ.mulVec y) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hyx : dotProduct y (X.mulVec β) = dotProduct β (Xᵀ.mulVec y) := by rw [dotProduct_comm, hxy]
  have hβMβn : dotProduct β (M.mulVec βn) = (τ / σStar ^ 2) * dotProduct β (Xᵀ.mulVec y) := by
    rw [hMβn, dotProduct_smul, smul_eq_mul]
  have hβnMβ : dotProduct βn (M.mulVec β) = (τ / σStar ^ 2) * dotProduct β (Xᵀ.mulVec y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMsym, hMβn, dotProduct_comm, dotProduct_smul,
      smul_eq_mul]
  have hlhs : -(1 / 2 : ℝ) * dotProduct β (S₀⁻¹.mulVec β) -
      (τ / (2 * σStar ^ 2)) * dotProduct (X.mulVec β - y) (X.mulVec β - y) =
      -(1 / 2 : ℝ) * dotProduct β (M.mulVec β) +
        (τ / σStar ^ 2) * dotProduct β (Xᵀ.mulVec y) -
        (τ / (2 * σStar ^ 2)) * dotProduct y y := by
    have hM_expand : dotProduct β (M.mulVec β) =
        (τ / σStar ^ 2) * dotProduct β ((Xᵀ * X).mulVec β) + dotProduct β (S₀⁻¹.mulVec β) := by
      simp [M, linRegPosteriorPrecision_def, add_mulVec, smul_mulVec, dotProduct_add,
        dotProduct_smul]
    have hdiv : τ / (2 * σStar ^ 2) = (1 / 2 : ℝ) * (τ / σStar ^ 2) := by ring
    simp only [sub_dotProduct, dotProduct_sub, hxt, hxy, hyx]
    rw [hM_expand, hdiv]; ring
  have hrhs : -(1 / 2 : ℝ) * dotProduct (β - βn) (M.mulVec (β - βn)) +
      linRegCompletionConst S₀ X y σStar τ =
      -(1 / 2 : ℝ) * dotProduct β (M.mulVec β) +
        (τ / σStar ^ 2) * dotProduct β (Xᵀ.mulVec y) -
        (τ / (2 * σStar ^ 2)) * dotProduct y y := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hβMβn, hβnMβ, linRegCompletionConst_def]
    ring
  rw [hlhs, hrhs]

private lemma inner_toEuclideanLin_eq_dotProduct [Fintype p] [DecidableEq p]
    (A : Matrix p p ℝ) (u v : EuclideanSpace ℝ p) :
    ⟪u, A.toEuclideanLin v⟫ = dotProduct u.ofLp (A.mulVec v.ofLp) := by
  have hv : (A.toEuclideanLin v).ofLp = A.mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v
  rw [PiLp.inner_apply]
  change ∑ j : p, (A.toEuclideanLin v).ofLp j * u.ofLp j =
    ∑ j : p, u.ofLp j * (A.mulVec v.ofLp) j
  rw [hv]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Quadratic completion of the square (`EuclideanSpace` form)** for `S₀.PosDef` and `0 ≤ τ`. -/
theorem linReg_completion_of_square_euclidean [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) (σStar : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (β : EuclideanSpace ℝ p) :
    -(1 / 2 : ℝ) * ⟪β, S₀⁻¹.toEuclideanLin β⟫ -
        (τ / (2 * σStar ^ 2)) * ‖toLp 2 (X.mulVec β.ofLp - y)‖ ^ 2 =
      -(1 / 2 : ℝ) *
          ⟪β - toLp 2 (linRegPosteriorMean S₀ X y σStar τ),
            (linRegPosteriorPrecision S₀ X σStar τ).toEuclideanLin
              (β - toLp 2 (linRegPosteriorMean S₀ X y σStar τ))⟫ +
        linRegCompletionConst S₀ X y σStar τ := by
  have hnorm : ‖toLp 2 (X.mulVec β.ofLp - y)‖ ^ 2 =
      dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct, hnorm]
  exact linReg_completion_of_square_dotProduct hS₀ X y σStar hτ β.ofLp

private lemma linRegLikelihood_rpow_eq [Fintype m] [Fintype p] (X : Matrix m p ℝ) (y : m → ℝ)
    {σStar : ℝ} (hσ : 0 < σStar) (τ : ℝ) (β : EuclideanSpace ℝ p) :
    (linRegLikelihood X y σStar β) ^ τ =
      (((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m) ^ τ *
        Real.exp (-(τ / (2 * σStar ^ 2)) *
          dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y)) := by
  have hc_pos : 0 < (√(2 * Real.pi * σStar ^ 2))⁻¹ := by positivity
  have hprod : linRegLikelihood X y σStar β =
      ((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m *
        Real.exp (-(1 / (2 * σStar ^ 2)) *
          dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y)) := by
    rw [linRegLikelihood_apply]
    simp only [gaussianPDFReal_def, NNReal.coe_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    simp only [dotProduct, Pi.sub_apply, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hσ.ne']; ring
  rw [hprod, Real.mul_rpow (pow_nonneg hc_pos.le _) (Real.exp_nonneg _),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2; ring

private noncomputable def linRegMarginalConst [Fintype m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) : ℝ :=
  (((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m) ^ τ *
    (S₀.det ^ (-(1 : ℝ) / 2) / (linRegPosteriorCov S₀ X σStar τ).det ^ (-(1 : ℝ) / 2)) *
    Real.exp (linRegCompletionConst S₀ X y σStar τ)

private lemma linRegMarginalConst_pos [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < linRegMarginalConst S₀ X y σStar τ := by
  have hdet₀ : 0 < S₀.det := hS₀.det_pos
  have hdet_n : 0 < (linRegPosteriorCov S₀ X σStar τ).det :=
    (posDef_linRegPosteriorCov hS₀ X σStar hτ).det_pos
  rw [linRegMarginalConst]; positivity

private lemma linReg_unnormalized_density_eq [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 ≤ τ) (β : EuclideanSpace ℝ p) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S₀ β *
        (linRegLikelihood X y σStar β) ^ τ =
      linRegMarginalConst S₀ X y σStar τ *
        TauCeti.Probability.multivariateGaussianPDFReal
          (toLp 2 (linRegPosteriorMean S₀ X y σStar τ))
          (linRegPosteriorCov S₀ X σStar τ) β := by
  have hdet_n : 0 < (linRegPosteriorCov S₀ X σStar τ).det :=
    (posDef_linRegPosteriorCov hS₀ X σStar hτ).det_pos
  have hrpow_n_ne : (linRegPosteriorCov S₀ X σStar τ).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hdet_n _).ne'
  have hcov_inv := inv_linRegPosteriorCov hS₀ X σStar hτ
  have hquad := linReg_completion_of_square_euclidean hS₀ X y σStar hτ β
  have hnorm : ‖toLp 2 (X.mulVec β.ofLp - y)‖ ^ 2 =
      dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [hnorm] at hquad
  rw [linRegLikelihood_rpow_eq X y hσ τ β,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hcov_inv, linRegMarginalConst]
  have hexp :
      Real.exp (-⟪β, S₀⁻¹.toEuclideanLin β⟫ / 2) *
          Real.exp (-(τ / (2 * σStar ^ 2)) *
            dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y)) =
        Real.exp (linRegCompletionConst S₀ X y σStar τ) *
          Real.exp (-⟪β - toLp 2 (linRegPosteriorMean S₀ X y σStar τ),
            (linRegPosteriorPrecision S₀ X σStar τ).toEuclideanLin
              (β - toLp 2 (linRegPosteriorMean S₀ X y σStar τ))⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad]
  have hmul : (2 * Real.pi) ^ (-(Fintype.card p : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪β, S₀⁻¹.toEuclideanLin β⟫ / 2) *
        ((((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m) ^ τ *
          Real.exp (-(τ / (2 * σStar ^ 2)) *
            dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y))) =
      (2 * Real.pi) ^ (-(Fintype.card p : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) *
        (((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m) ^ τ *
        (Real.exp (-⟪β, S₀⁻¹.toEuclideanLin β⟫ / 2) *
          Real.exp (-(τ / (2 * σStar ^ 2)) *
            dotProduct (X.mulVec β.ofLp - y) (X.mulVec β.ofLp - y))) := by ring
  rw [hmul, hexp]; field_simp [hrpow_n_ne]

private lemma integral_multivariateGaussianPDFReal_eq_one [Fintype p] [DecidableEq p]
    (m₀ : EuclideanSpace ℝ p) {S : Matrix p p ℝ} (hS : S.PosDef) :
    ∫ β, TauCeti.Probability.multivariateGaussianPDFReal m₀ S β = 1 := by
  have hlint : ∫⁻ β, TauCeti.Probability.multivariateGaussianPDF m₀ S β = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₀, measure_univ]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S).aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hlint, ENNReal.toReal_one]

/-- Exact closed-form partition function (`powerPartition`) of tempered Bayesian linear regression
under prior `multivariateGaussian 0 S₀`. -/
theorem powerPartition_linReg_eq [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 ≤ τ) :
    powerPartition (multivariateGaussian 0 S₀) τ (linRegLikelihood X y σStar) =
      (((√(2 * Real.pi * σStar ^ 2))⁻¹) ^ Fintype.card m) ^ τ *
        (S₀.det ^ (-(1 : ℝ) / 2) / (linRegPosteriorCov S₀ X σStar τ).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (linRegCompletionConst S₀ X y σStar τ) := by
  have hS_n := posDef_linRegPosteriorCov hS₀ X σStar hτ
  rw [powerPartition_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₀ _)]
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
    linReg_unnormalized_density_eq hS₀ X y hσ hτ]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _ hS_n, mul_one,
    linRegMarginalConst]

/-- **Exact Tempered Linear-Regression Posterior Measure Identity**: for positive-definite prior
covariance `S₀`, noise scale `0 < σStar`, and temperature `0 < τ` (more generally `0 ≤ τ`), the
`powerPosterior` with prior `multivariateGaussian 0 S₀` and Gaussian linear-regression likelihood
equals `multivariateGaussian (toLp 2 (linRegPosteriorMean ...)) (linRegPosteriorCov ...)`. -/
theorem powerPosterior_linReg_eq_multivariateGaussian [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 < τ) :
    powerPosterior (multivariateGaussian 0 S₀) τ
        (fun β : EuclideanSpace ℝ p ↦ ∏ i : m, gaussianPDFReal (dotProduct (X i) β.ofLp)
          (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) (y i)) =
      multivariateGaussian (toLp 2 (linRegPosteriorMean S₀ X y σStar τ))
        (linRegPosteriorCov S₀ X σStar τ) := by
  change powerPosterior (multivariateGaussian 0 S₀) τ (linRegLikelihood X y σStar) = _
  have hS_n := posDef_linRegPosteriorCov hS₀ X σStar hτ.le
  have hZ : powerPartition (multivariateGaussian 0 S₀) τ (linRegLikelihood X y σStar) =
      linRegMarginalConst S₀ X y σStar τ := powerPartition_linReg_eq hS₀ X y hσ hτ.le
  have hK_pos : 0 < linRegMarginalConst S₀ X y σStar τ :=
    linRegMarginalConst_pos hS₀ X y hσ hτ.le
  have hd : powerDensity (multivariateGaussian 0 S₀) τ (linRegLikelihood X y σStar) =
      fun β ↦ (linRegMarginalConst S₀ X y σStar τ)⁻¹ * linRegLikelihood X y σStar β ^ τ := by
    ext β; rw [powerDensity_apply, hZ]
  ext s hs
  rw [powerPosterior_def, hd, withDensity_apply _ hs,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ 0,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_n,
    withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₀) (by fun_prop)]
  refine lintegral_congr fun β ↦ ?_
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S₀ β),
    show TauCeti.Probability.multivariateGaussianPDFReal 0 S₀ β *
        ((linRegMarginalConst S₀ X y σStar τ)⁻¹ * linRegLikelihood X y σStar β ^ τ) =
      (linRegMarginalConst S₀ X y σStar τ)⁻¹ *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 S₀ β *
          linRegLikelihood X y σStar β ^ τ) by ring,
    linReg_unnormalized_density_eq hS₀ X y hσ hτ.le β, inv_mul_cancel_left₀ hK_pos.ne']

/-- Version of `powerPosterior_linReg_eq_multivariateGaussian` phrased in terms of
`linRegLikelihood` for all `0 ≤ τ`. -/
theorem powerPosterior_linRegLikelihood_eq_multivariateGaussian [Fintype m] [Fintype p]
    [DecidableEq p] {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ)
    {σStar : ℝ} (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 ≤ τ) :
    powerPosterior (multivariateGaussian 0 S₀) τ (linRegLikelihood X y σStar) =
      multivariateGaussian (toLp 2 (linRegPosteriorMean S₀ X y σStar τ))
        (linRegPosteriorCov S₀ X σStar τ) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · rw [powerPosterior_zero, linRegPosteriorMean_zero_temp, WithLp.toLp_zero,
      linRegPosteriorCov_zero_temp hS₀]
  · exact powerPosterior_linReg_eq_multivariateGaussian hS₀ X y hσ hτ_pos

/-- **Exact Multivariate-to-Univariate Gaussian Predictive Measure Identity**: for any mean
`β_n : EuclideanSpace ℝ p`, positive-semidefinite covariance `S_n : Matrix p p ℝ`, new covariate
`xTilde : EuclideanSpace ℝ p`, and noise scale `0 < σStar`, integrating the single-datum Gaussian
likelihood `β ↦ gaussianPDFReal ⟪β, xTilde⟫ (NNReal.mk (σStar ^ 2) _)` against
`multivariateGaussian β_n S_n` yields
`gaussianReal ⟪β_n, xTilde⟫ (NNReal.mk (dotProduct xTilde (S_n.mulVec xTilde) + σStar ^ 2) _)`. -/
theorem predictiveMeasure_multivariateGaussian_linReg [Fintype p] [DecidableEq p]
    (β_n : EuclideanSpace ℝ p) {S_n : Matrix p p ℝ} (hS_n : S_n.PosSemidef)
    (xTilde : EuclideanSpace ℝ p) {σStar : ℝ} (hσ : 0 < σStar) :
    predictiveMeasure (volume : Measure ℝ)
        (fun β ↦ gaussianPDFReal ⟪β, xTilde⟫ (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)))
        (multivariateGaussian β_n S_n) =
      gaussianReal ⟪β_n, xTilde⟫
        (NNReal.mk (dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2)
          (add_nonneg (hS_n.dotProduct_mulVec_nonneg xTilde.ofLp) (sq_nonneg σStar))) := by
  set v₀ : ℝ≥0 := NNReal.mk (σStar ^ 2) (sq_nonneg σStar)
  set vPred : ℝ≥0 := NNReal.mk (dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2)
    (add_nonneg (hS_n.dotProduct_mulVec_nonneg xTilde.ofLp) (sq_nonneg σStar))
  have hv₀ : v₀ ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  let f : EuclideanSpace ℝ p → ℝ → ℝ := fun β y ↦ gaussianPDFReal ⟪β, xTilde⟫ v₀ y
  set Q := multivariateGaussian β_n S_n
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_uncurry_gaussianPDFReal.comp
      (by fun_prop : Measurable fun q : EuclideanSpace ℝ p × ℝ ↦ (⟪q.1, xTilde⟫, (v₀, q.2)))
  have hf_nn : ∀ β y, 0 ≤ f β y := fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  have hf_int1 : ∀ β, ∫ y, f β y ∂(volume : Measure ℝ) = 1 :=
    fun _ ↦ integral_gaussianPDFReal_eq_one _ hv₀
  have : IsProbabilityMeasure (predictiveMeasure (volume : Measure ℝ) f Q) :=
    isProbabilityMeasure_predictiveMeasure Q hf_meas hf_nn hf_int1
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply_real, charFun_gaussianReal]
  have hp_meas : Measurable (predictiveDensity f Q) := measurable_predictiveDensity Q hf_meas
  have hp_nn : ∀ y, 0 ≤ predictiveDensity f Q y := fun y ↦ predictiveDensity_nonneg Q (hf_nn · y)
  rw [predictiveMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp_nn _)]
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ p × ℝ ↦
      f q.1 q.2 • cexp ((t : ℂ) * (q.2 : ℂ) * I)) (Q.prod (volume : Measure ℝ)) := by
    refine (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1).mono'
      (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf_nn q.1 q.2)]
    have hmod : ‖cexp (↑(t * q.2) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (t * q.2)
    push_cast at hmod
    rw [hmod, mul_one]; exact le_rfl
  have hswap_smul : ∫ y : ℝ, predictiveDensity f Q y • cexp ((t : ℂ) * (y : ℂ) * I) =
      ∫ y : ℝ, (∫ β, f β y • cexp ((t : ℂ) * (y : ℂ) * I) ∂Q) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with y _
    rw [predictiveDensity_apply, ← integral_smul_const]
  rw [hswap_smul, ← integral_integral_swap hprod_int]
  have hinner : ∀ β, (∫ y : ℝ, f β y • cexp ((t : ℂ) * (y : ℂ) * I)) =
      cexp (-(v₀ : ℂ) * (t : ℂ) ^ 2 / 2) * cexp ((⟪β, t • xTilde⟫ : ℂ) * I) := fun β ↦ by
    have hg := charFun_gaussianReal (μ := ⟪β, xTilde⟫) (v := v₀) t
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv₀] at hg
    dsimp only [f]; rw [hg, ← Complex.exp_add, inner_smul_right]; congr 1; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply (t • xTilde),
    charFun_multivariateGaussian hS_n (t • xTilde), ← Complex.exp_add]
  congr 1
  have hquad_t : dotProduct (t • xTilde).ofLp (S_n.mulVec (t • xTilde).ofLp) =
      dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) * t ^ 2 := by
    change dotProduct (t • xTilde.ofLp) (S_n.mulVec (t • xTilde.ofLp)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [inner_smul_left, real_inner_comm xTilde β_n, hquad_t]
  simp only [v₀, vPred, NNReal.coe_mk, RCLike.conj_to_real]; push_cast; ring

/-- **Pointwise Gaussian Predictive Density Identity**: under `multivariateGaussian β_n S_n` with
`S_n.PosSemidef` and `0 < σStar`, `predictiveDensity` coincides at *every* `yTilde : ℝ` with the
univariate Gaussian density of mean `⟪β_n, xTilde⟫` and variance
`dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2`. -/
theorem predictiveDensity_multivariateGaussian_linReg [Fintype p] [DecidableEq p]
    (β_n : EuclideanSpace ℝ p) {S_n : Matrix p p ℝ} (hS_n : S_n.PosSemidef)
    (xTilde : EuclideanSpace ℝ p) {σStar : ℝ} (hσ : 0 < σStar) (yTilde : ℝ) :
    predictiveDensity
        (fun β ↦ gaussianPDFReal ⟪β, xTilde⟫ (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)))
        (multivariateGaussian β_n S_n) yTilde =
      gaussianPDFReal ⟪β_n, xTilde⟫
        (NNReal.mk (dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2)
          (add_nonneg (hS_n.dotProduct_mulVec_nonneg xTilde.ofLp) (sq_nonneg σStar)))
        yTilde := by
  set v₀ : ℝ≥0 := NNReal.mk (σStar ^ 2) (sq_nonneg σStar)
  set vPred : ℝ≥0 := NNReal.mk (dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2)
    (add_nonneg (hS_n.dotProduct_mulVec_nonneg xTilde.ofLp) (sq_nonneg σStar))
  have hvPred : vPred ≠ 0 := fun h ↦ by
    have h0 : dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) + σStar ^ 2 = 0 :=
      congrArg NNReal.toReal h
    have hnn : 0 ≤ dotProduct xTilde.ofLp (S_n.mulVec xTilde.ofLp) := by
      simpa using hS_n.dotProduct_mulVec_nonneg xTilde.ofLp
    linarith [sq_pos_of_pos hσ]
  have hmeas_eq := predictiveMeasure_multivariateGaussian_linReg β_n hS_n xTilde hσ
  rw [predictiveMeasure_def, gaussianReal_of_var_ne_zero _ hvPred] at hmeas_eq
  have hcont_lhs : Continuous (predictiveDensity
      (fun β ↦ gaussianPDFReal ⟪β, xTilde⟫ v₀) (multivariateGaussian β_n S_n)) := by
    rw [predictiveDensity_def]
    refine continuous_of_dominated
      (bound := fun _ ↦ (√(2 * Real.pi * (v₀ : ℝ)))⁻¹) ?_ ?_ (integrable_const _) ?_
    · intro _
      exact (by simp only [gaussianPDFReal_def]; fun_prop : Measurable _).aestronglyMeasurable
    · intro _; refine ae_of_all _ fun _ ↦ ?_
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    · refine ae_of_all _ fun _ ↦ by simp only [gaussianPDFReal_def]; fun_prop
  have hcont_rhs : Continuous (gaussianPDFReal ⟪β_n, xTilde⟫ vPred) := by
    simp only [gaussianPDFReal_def]; fun_prop
  exact congrFun (MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hcont_lhs hcont_rhs
    (fun _ ↦ predictiveDensity_nonneg _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _) hmeas_eq) yTilde

/-- **Exact Tempered Linear-Regression Posterior Predictive Measure Identity**: for `S₀.PosDef`,
`0 < σStar`, `0 < τ`, and any new covariate `xTilde : EuclideanSpace ℝ p`, the `predictiveMeasure`
under the tempered linear-regression `powerPosterior` equals
`gaussianReal ⟪toLp 2 β_n, xTilde⟫ (NNReal.mk (xTildeᵀ Σ_n xTilde + σStar ^ 2) _)`. -/
theorem predictiveMeasure_powerPosterior_linReg [Fintype m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 < τ) (xTilde : EuclideanSpace ℝ p) :
    predictiveMeasure (volume : Measure ℝ)
        (fun β ↦ gaussianPDFReal ⟪β, xTilde⟫ (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)))
        (powerPosterior (multivariateGaussian 0 S₀) τ
          (fun β : EuclideanSpace ℝ p ↦ ∏ i : m, gaussianPDFReal (dotProduct (X i) β.ofLp)
            (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)) (y i))) =
      gaussianReal ⟪toLp 2 (linRegPosteriorMean S₀ X y σStar τ), xTilde⟫
        (NNReal.mk (dotProduct xTilde.ofLp ((linRegPosteriorCov S₀ X σStar τ).mulVec xTilde.ofLp) +
            σStar ^ 2)
          (add_nonneg
            ((posDef_linRegPosteriorCov hS₀ X σStar hτ.le).posSemidef.dotProduct_mulVec_nonneg
              xTilde.ofLp) (sq_nonneg σStar))) := by
  rw [powerPosterior_linReg_eq_multivariateGaussian hS₀ X y hσ hτ]
  exact predictiveMeasure_multivariateGaussian_linReg _
    (posDef_linRegPosteriorCov hS₀ X σStar hτ.le).posSemidef xTilde hσ

/-- Leave-one-out posterior precision $\Sigma_{-i}^{-1}$ obtained by deleting observation `i`. -/
noncomputable def linRegLooPrecision [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (i : m) : Matrix p p ℝ :=
  linRegPosteriorPrecision S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id) σStar τ
/-- Definitional unfolding of `linRegLooPrecision`. -/
theorem linRegLooPrecision_def [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (i : m) :
    linRegLooPrecision S₀ X σStar τ i =
      linRegPosteriorPrecision S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id) σStar τ :=
  by rfl
/-- Rank-one downdate relation $\Sigma_n^{-1} = \Sigma_{-i}^{-1} + (\tau / {\sigma^\star}^2) X_i
X_i^\top$. -/
theorem linRegPosteriorPrecision_eq_loo_add [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (i : m) :
    linRegPosteriorPrecision S₀ X σStar τ =
      linRegLooPrecision S₀ X σStar τ i +
        (τ / σStar ^ 2) • Matrix.of (fun j k : p ↦ X i j * X i k) := by
  refine Matrix.ext fun j k ↦ ?_
  rw [linRegPosteriorPrecision_apply, Matrix.add_apply, linRegLooPrecision_def,
    linRegPosteriorPrecision_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.mul_apply]
  have hsum : (∑ r : m, (Xᵀ) j r * X r k) =
      (∑ r : {r : m // r ≠ i}, ((X.submatrix Subtype.val id)ᵀ) j r *
        (X.submatrix Subtype.val id) r k) + X i j * X i k := by
    simp only [transpose_apply, submatrix_apply, id_eq]
    rw [← Finset.sum_erase_add Finset.univ (fun r : m ↦ X r j * X r k) (Finset.mem_univ i),
      Finset.sum_subtype (p := fun r : m ↦ r ≠ i) (Finset.univ.erase i) (fun _ ↦ by simp)]
  rw [hsum]; ring

/-- Leave-one-out posterior covariance $\Sigma_{-i} = (\Sigma_{-i}^{-1})^{-1}$. -/
noncomputable def linRegLooCov [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (i : m) : Matrix p p ℝ :=
  linRegPosteriorCov S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id) σStar τ
/-- Definitional unfolding of `linRegLooCov`. -/
theorem linRegLooCov_def [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (σStar τ : ℝ) (i : m) :
    linRegLooCov S₀ X σStar τ i =
      linRegPosteriorCov S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id) σStar τ := by rfl
/-- Leave-one-out posterior mean $\beta_{-i} = (\tau / {\sigma^\star}^2) \Sigma_{-i} X_{-i}^\top
y_{-i}$. -/
noncomputable def linRegLooMean [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) (i : m) : p → ℝ :=
  linRegPosteriorMean S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id)
    (fun j ↦ y j.1) σStar τ
/-- Definitional unfolding of `linRegLooMean`. -/
theorem linRegLooMean_def [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) (i : m) :
    linRegLooMean S₀ X y σStar τ i =
      linRegPosteriorMean S₀ (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id)
        (fun j ↦ y j.1) σStar τ := by rfl

/-- Leave-one-out expected log pointwise predictive density (`ELPD`) for tempered Bayesian linear
regression: $\frac{1}{|m|} \sum_{i \in m} \log \mathcal{N}(y_i;\, \beta_{-i}^\top X_i,
X_i^\top \Sigma_{-i} X_i + {\sigma^\star}^2)$. -/
noncomputable def linRegLooElpd [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) : ℝ :=
  (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
    Real.log (gaussianPDFReal (dotProduct (linRegLooMean S₀ X y σStar τ i) (X i))
      (Real.toNNReal
        (dotProduct (X i) ((linRegLooCov S₀ X σStar τ i).mulVec (X i)) + σStar ^ 2))
      (y i))
/-- Definitional unfolding of `linRegLooElpd`. -/
theorem linRegLooElpd_def [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (S₀ : Matrix p p ℝ) (X : Matrix m p ℝ) (y : m → ℝ) (σStar τ : ℝ) :
    linRegLooElpd S₀ X y σStar τ =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
        Real.log (gaussianPDFReal (dotProduct (linRegLooMean S₀ X y σStar τ i) (X i))
          (Real.toNNReal
            (dotProduct (X i) ((linRegLooCov S₀ X σStar τ i).mulVec (X i)) + σStar ^ 2))
          (y i)) := by rfl
/-- Evaluation of `linRegLooElpd` when `S₀.PosDef`, `0 < σStar`, and `0 ≤ τ`, identifying each
leave-one-out summand with the exact log `predictiveDensity` of the leave-one-out
`powerPosterior`. -/
theorem linRegLooElpd_apply [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {S₀ : Matrix p p ℝ} (hS₀ : S₀.PosDef) (X : Matrix m p ℝ) (y : m → ℝ) {σStar : ℝ}
    (hσ : 0 < σStar) {τ : ℝ} (hτ : 0 ≤ τ) :
    linRegLooElpd S₀ X y σStar τ =
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
        Real.log (predictiveDensity
          (fun β ↦ gaussianPDFReal ⟪β, toLp 2 (X i)⟫ (NNReal.mk (σStar ^ 2) (sq_nonneg σStar)))
          (powerPosterior (multivariateGaussian 0 S₀) τ
            (linRegLikelihood (X.submatrix (Subtype.val : {j : m // j ≠ i} → m) id)
              (fun j ↦ y j.1) σStar))
          (y i)) := by
  rw [linRegLooElpd_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [powerPosterior_linRegLikelihood_eq_multivariateGaussian hS₀ _ _ hσ hτ,
    predictiveDensity_multivariateGaussian_linReg _
      (posDef_linRegPosteriorCov hS₀ _ σStar hτ).posSemidef (toLp 2 (X i)) hσ]
  congr 2
  · rw [PiLp.inner_apply]
    change dotProduct (linRegLooMean S₀ X y σStar τ i) (X i) =
      ∑ j : p, X i j * linRegPosteriorMean S₀ _ _ σStar τ j
    rw [linRegLooMean_def, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · ext
    have hnn : 0 ≤ dotProduct (X i) ((linRegLooCov S₀ X σStar τ i).mulVec (X i)) + σStar ^ 2 := by
      simpa [linRegLooCov_def] using add_nonneg
        ((posDef_linRegPosteriorCov hS₀ _ σStar hτ).posSemidef.dotProduct_mulVec_nonneg (X i))
        (sq_nonneg σStar)
    rw [Real.coe_toNNReal _ hnn, linRegLooCov_def]
    rfl

end LinearRegression

/-! ### 2. Conjugate Tempered Beta-Bernoulli / Beta-Binomial Model -/

section BetaBinomial

/-- Bernoulli single-observation density relative to counting measure `Measure.count : Measure Bool`
for parameter $\theta \in [0, 1]$ (vanishing outside $[0, 1]$). -/
noncomputable def bernoulliKernelDensity (θ : ℝ) (b : Bool) : ℝ :=
  if θ ∈ Icc (0 : ℝ) 1 then (if b then θ else 1 - θ) else 0
/-- Definitional unfolding of `bernoulliKernelDensity`. -/
theorem bernoulliKernelDensity_def (θ : ℝ) (b : Bool) :
    bernoulliKernelDensity θ b =
      if θ ∈ Icc (0 : ℝ) 1 then (if b then θ else 1 - θ) else 0 := by rfl
/-- Evaluation of `bernoulliKernelDensity` at `true` on `[0, 1]`. -/
@[simp, grind =] theorem bernoulliKernelDensity_true_of_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliKernelDensity θ true = θ := by simp [bernoulliKernelDensity_def, hθ]
/-- Evaluation of `bernoulliKernelDensity` at `false` on `[0, 1]`. -/
@[simp, grind =] theorem bernoulliKernelDensity_false_of_mem {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliKernelDensity θ false = 1 - θ := by simp [bernoulliKernelDensity_def, hθ]
/-- Pointwise nonnegativity of `bernoulliKernelDensity`. -/
theorem bernoulliKernelDensity_nonneg (θ : ℝ) (b : Bool) : 0 ≤ bernoulliKernelDensity θ b := by
  rw [bernoulliKernelDensity_def]
  split_ifs with hθ
  · exact hθ.1
  · linarith [hθ.2]
  · exact le_rfl
/-- Joint measurability of `bernoulliKernelDensity`. -/
@[fun_prop] theorem measurable_uncurry_bernoulliKernelDensity :
    Measurable (Function.uncurry bernoulliKernelDensity) := by
  have h1 : MeasurableSet {q : ℝ × Bool | q.1 ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × Bool | q.2 = true} :=
    (measurableSet_singleton true).preimage measurable_snd
  exact Measurable.ite h1 (Measurable.ite h2 measurable_fst (measurable_const.sub measurable_fst))
    measurable_const

/-- For every `p : unitInterval`, `bernoulliKernelDensity (p : ℝ)` integrates to `1` against
`Measure.count : Measure Bool`. -/
theorem integral_count_bernoulliKernelDensity (p : unitInterval) :
    ∫ b : Bool, bernoulliKernelDensity (p : ℝ) b ∂(Measure.count : Measure Bool) = 1 := by
  have hp : (p : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨unitInterval.nonneg p, unitInterval.le_one p⟩
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]; simp [hp]

/-- For every `p : unitInterval`, `modelMeasure Measure.count bernoulliKernelDensity (p : ℝ)`
coincides with `ProbabilityTheory.bernoulliMeasure true false p`. -/
theorem modelMeasure_bernoulliKernelDensity_eq_bernoulliMeasure (p : unitInterval) :
    modelMeasure (Measure.count : Measure Bool) bernoulliKernelDensity (p : ℝ) =
      bernoulliMeasure true false p := by
  have hp : (p : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨unitInterval.nonneg p, unitInterval.le_one p⟩
  refine eq_bernoulliMeasure (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
    (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
  · have hs_eq : s = Set.univ := by ext b; cases b <;> simp_all
    rw [hs_eq, modelMeasure_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_fintype, Fintype.sum_bool]
    simp [hp, ← ENNReal.ofReal_add (unitInterval.nonneg p) (unitInterval.one_sub_nonneg p)]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp_all
    rw [hs_eq, modelMeasure_apply _ _ _ (measurableSet_singleton true)]
    simp only [Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
      bernoulliKernelDensity_true_of_mem hp, ENNReal.ofReal]
    congr 1; ext; exact Real.coe_toNNReal (p : ℝ) (unitInterval.nonneg p)
  · have hs_eq : s = {false} := by ext b; cases b <;> simp_all
    rw [hs_eq, modelMeasure_apply _ _ _ (measurableSet_singleton false)]
    simp only [Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
      bernoulliKernelDensity_false_of_mem hp, ENNReal.ofReal]
    congr 1; ext; exact Real.coe_toNNReal (1 - (p : ℝ)) (unitInterval.one_sub_nonneg p)
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp_all
    simp [hs_eq]

/-- Number of successes $x = |\{ i \in \mathrm{Fin}\,n : y_i = \mathrm{true} \}|$ in `y`. -/
def successCount {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ y i = true).card
/-- Definitional unfolding of `successCount`. -/
theorem successCount_def {n : ℕ} (y : Fin n → Bool) :
    successCount y = (Finset.univ.filter fun i ↦ y i = true).card := by rfl
/-- Number of failures $z = |\{ i \in \mathrm{Fin}\,n : y_i = \mathrm{false} \}|$ in `y`. -/
def failureCount {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ y i = false).card
/-- Definitional unfolding of `failureCount`. -/
theorem failureCount_def {n : ℕ} (y : Fin n → Bool) :
    failureCount y = (Finset.univ.filter fun i ↦ y i = false).card := by rfl
/-- Partition identity $x + z = n$ for `successCount` and `failureCount`. -/
@[simp, grind =] theorem successCount_add_failureCount {n : ℕ} (y : Fin n → Bool) :
    successCount y + failureCount y = n := by
  classical
  rw [successCount_def, failureCount_def]
  have hnot : (Finset.univ.filter fun i ↦ y i = false) =
      Finset.univ.filter fun i ↦ ¬ (y i = true) := by ext i; simp
  rw [hnot, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
    Finset.filter_union_filter_not_eq, Finset.card_fin]
/-- Failure count equals $n - x$. -/
theorem failureCount_eq_sub_successCount {n : ℕ} (y : Fin n → Bool) :
    failureCount y = n - successCount y :=
  Nat.eq_sub_of_add_eq' (successCount_add_failureCount y)

/-- On $[0, 1]$, the product of single-datum Bernoulli densities over `y : Fin n → Bool` equals
$\theta^x (1 - \theta)^z$. -/
theorem prod_bernoulliKernelDensity_eq {n : ℕ} (y : Fin n → Bool) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∏ i : Fin n, bernoulliKernelDensity θ (y i)) =
      θ ^ successCount y * (1 - θ) ^ failureCount y := by
  have hpt : ∀ i : Fin n, bernoulliKernelDensity θ (y i) =
      if y i = true then θ else 1 - θ := fun i ↦ by
    cases hy : y i <;> simp [bernoulliKernelDensity_def, hθ]
  simp_rw [hpt]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ y i = true)]
  congr 1
  · rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, successCount_def]
  · have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ y i = true) =
        Finset.univ.filter fun i : Fin n ↦ y i = false := by ext i; simp
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      hnot, Finset.prod_const, failureCount_def]

/-- Exact closed-form partition function (`powerPartition`) of the tempered Beta-Bernoulli model:
$Z_n^{(\tau)} = \mathrm{B}(\tau x + \alpha, \tau z + \beta) / \mathrm{B}(\alpha, \beta)$. -/
theorem powerPartition_betaMeasure_eq {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (x z : ℕ) :
    powerPartition (betaMeasure α β) τ
        (fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then θ ^ x * (1 - θ) ^ z else 0) =
      beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β := by
  let lik : ℝ → ℝ := fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then θ ^ x * (1 - θ) ^ z else 0
  have h1 : powerPartition (betaMeasure α β) τ lik =
      ∫ θ, θ ^ (τ * (x : ℝ)) * (1 - θ) ^ (τ * (z : ℝ)) ∂betaMeasure α β := by
    rw [powerPartition_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with θ hθ
    dsimp only [lik]
    rw [ite_eq_left hθ, Real.mul_rpow (pow_nonneg hθ.1.le x)
      (pow_nonneg (sub_pos.mpr hθ.2).le z), ← Real.rpow_natCast θ x,
      ← Real.rpow_natCast (1 - θ) z, ← Real.rpow_mul hθ.1.le,
      ← Real.rpow_mul (sub_pos.mpr hθ.2).le]
    congr 2 <;> ring
  rw [h1]
  have hq : 0 < α + τ * (x : ℝ) := by positivity
  have hs : 0 < β + τ * (z : ℝ) := by positivity
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ hq hs]
  congr 2 <;> ring

/-- **Tempered Beta Posterior Measure Identity**: for `0 < α`, `0 < β`, and `0 ≤ τ` (in particular
for every `0 < τ`), the `powerPosterior` of `betaMeasure α β` under the Binomial count likelihood
with `x` successes and `z` failures equals `betaMeasure (τ * x + α) (τ * z + β)`. -/
theorem powerPosterior_betaMeasure_eq {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (x z : ℕ) :
    powerPosterior (betaMeasure α β) τ
        (fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then θ ^ x * (1 - θ) ^ z else 0) =
      betaMeasure (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) := by
  let lik : ℝ → ℝ := fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then θ ^ x * (1 - θ) ^ z else 0
  have hα' : 0 < τ * (x : ℝ) + α := by positivity
  have hβ' : 0 < τ * (z : ℝ) + β := by positivity
  have hK_pos : 0 < beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β :=
    div_pos (beta_pos hα' hβ') (beta_pos hα hβ)
  have hZ : powerPartition (betaMeasure α β) τ lik =
      beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β :=
    powerPartition_betaMeasure_eq hα hβ hτ x z
  have hd : powerDensity (betaMeasure α β) τ lik =
      fun θ ↦ (beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β)⁻¹ * lik θ ^ τ := by
    ext θ; rw [powerDensity_apply, hZ]
  have hmeas_lik : Measurable lik :=
    Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
  ext s hs
  rw [powerPosterior_def, hd, withDensity_apply _ hs,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo α β,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo
      (τ * (x : ℝ) + α) (τ * (z : ℝ) + β),
    withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _
      (by rw [funext fun θ ↦ betaPDF_eq α β θ]; exact (Measurable.ite
        (measurableSet_lt measurable_const measurable_id |>.inter
          (measurableSet_lt measurable_id measurable_const))
        (by fun_prop) measurable_const).ennreal_ofReal)
      (by fun_prop)]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : 0 < θ ∧ θ < 1
  · have hmem : θ ∈ Ioo (0 : ℝ) 1 := hθ
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
    simp only [Pi.mul_apply, betaPDF_of_pos_lt_one hθ.1 hθ.2, lik, ite_eq_left hmem]
    have hb_pos : 0 < beta α β := beta_pos hα hβ
    have hb'_pos : 0 < beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) := beta_pos hα' hβ'
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hb_pos.le)
      (Real.rpow_nonneg hθ.1.le _)) (Real.rpow_nonneg h1θ.le _))]
    congr 1
    rw [Real.mul_rpow (pow_nonneg hθ.1.le x) (pow_nonneg h1θ.le z),
      ← Real.rpow_natCast θ x, ← Real.rpow_natCast (1 - θ) z,
      ← Real.rpow_mul hθ.1.le, ← Real.rpow_mul h1θ.le]
    have hx_pow : θ ^ (α - 1) * θ ^ ((x : ℝ) * τ) = θ ^ (τ * (x : ℝ) + α - 1) := by
      rw [← Real.rpow_add hθ.1]; congr 1; ring
    have hz_pow : (1 - θ) ^ (β - 1) * (1 - θ) ^ ((z : ℝ) * τ) =
        (1 - θ) ^ (τ * (z : ℝ) + β - 1) := by
      rw [← Real.rpow_add h1θ]; congr 1; ring
    have hmul : 1 / beta α β * θ ^ (α - 1) * (1 - θ) ^ (β - 1) *
        ((beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β)⁻¹ *
          (θ ^ ((x : ℝ) * τ) * (1 - θ) ^ ((z : ℝ) * τ))) =
        (beta (τ * (x : ℝ) + α) (τ * (z : ℝ) + β) / beta α β)⁻¹ * (1 / beta α β) *
          (θ ^ (α - 1) * θ ^ ((x : ℝ) * τ)) *
          ((1 - θ) ^ (β - 1) * (1 - θ) ^ ((z : ℝ) * τ)) := by ring
    rw [hmul, hx_pow, hz_pow]
    field_simp [hb_pos.ne', hb'_pos.ne']
  · simp only [Pi.mul_apply, betaPDF_eq, hθ, ↓reduceIte, ENNReal.ofReal_zero, zero_mul]

/-- Sample-product form of `powerPosterior_betaMeasure_eq` for a binary sample `y : Fin n → Bool`.
-/
theorem powerPosterior_betaMeasure_sample_eq {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    {n : ℕ} (y : Fin n → Bool) :
    powerPosterior (betaMeasure α β) τ (fun θ ↦ ∏ i : Fin n, bernoulliKernelDensity θ (y i)) =
      betaMeasure (τ * (successCount y : ℝ) + α) (τ * (failureCount y : ℝ) + β) := by
  have hae : (fun θ ↦ ∏ i : Fin n, bernoulliKernelDensity θ (y i)) =ᵐ[betaMeasure α β]
      fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then
        θ ^ successCount y * (1 - θ) ^ failureCount y else 0 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with θ hθ
    rw [ite_eq_left hθ, prod_bernoulliKernelDensity_eq y ⟨hθ.1.le, hθ.2.le⟩]
  have hZ : powerPartition (betaMeasure α β) τ
      (fun θ ↦ ∏ i : Fin n, bernoulliKernelDensity θ (y i)) =
      powerPartition (betaMeasure α β) τ (fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then
        θ ^ successCount y * (1 - θ) ^ failureCount y else 0) := by
    rw [powerPartition_def, powerPartition_def]
    exact integral_congr_ae (hae.mono fun _ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  rw [← powerPosterior_betaMeasure_eq hα hβ hτ (successCount y) (failureCount y),
    powerPosterior_def, powerPosterior_def]
  refine withDensity_congr_ae (hae.mono fun _ hθ ↦ ?_)
  dsimp only at hθ ⊢; simp only [powerDensity_apply, hZ, hθ]

private lemma integral_one_sub_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ : ℝ, (1 - θ) ∂betaMeasure a b = b / (a + b) := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hint_id : Integrable (fun θ : ℝ ↦ θ) (betaMeasure a b) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [TauCeti.Probability.integral_id_betaMeasure ha hb]; positivity
  rw [integral_sub (integrable_const 1) hint_id, integral_const, probReal_univ, smul_eq_mul,
    one_mul, TauCeti.Probability.integral_id_betaMeasure ha hb]
  have hab : (a + b : ℝ) ≠ 0 := (add_pos ha hb).ne'
  field_simp [hab]; ring

/-- Evaluation of `predictiveDensity bernoulliKernelDensity (betaMeasure a b)` at `true`. -/
theorem predictiveDensity_betaMeasure_true {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    predictiveDensity bernoulliKernelDensity (betaMeasure a b) true = a / (a + b) := by
  rw [predictiveDensity_apply, ← TauCeti.Probability.integral_id_betaMeasure ha hb]
  exact integral_congr_ae ((TauCeti.Probability.ae_mem_Ioo_betaMeasure a b).mono fun _ hθ ↦
    bernoulliKernelDensity_true_of_mem ⟨hθ.1.le, hθ.2.le⟩)
/-- Evaluation of `predictiveDensity bernoulliKernelDensity (betaMeasure a b)` at `false`. -/
theorem predictiveDensity_betaMeasure_false {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    predictiveDensity bernoulliKernelDensity (betaMeasure a b) false = b / (a + b) := by
  rw [predictiveDensity_apply, ← integral_one_sub_betaMeasure ha hb]
  exact integral_congr_ae ((TauCeti.Probability.ae_mem_Ioo_betaMeasure a b).mono fun _ hθ ↦
    bernoulliKernelDensity_false_of_mem ⟨hθ.1.le, hθ.2.le⟩)

/-- **Beta-Binomial(1) Posterior Predictive Measure Identity**: for `0 < a` and `0 < b`, the
`predictiveMeasure` wrt `Measure.count : Measure Bool` under `betaMeasure a b` equals
`bernoulliMeasure true false ⟨a / (a + b), _⟩`. -/
theorem predictiveMeasure_betaMeasure_eq_bernoulliMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity (betaMeasure a b) =
      bernoulliMeasure true false
        ⟨a / (a + b), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩ := by
  have hmem : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  rw [← modelMeasure_bernoulliKernelDensity_eq_bernoulliMeasure, predictiveMeasure_def,
    modelMeasure_def]
  congr with obs
  cases obs
  · rw [predictiveDensity_betaMeasure_false ha hb, bernoulliKernelDensity_false_of_mem hmem]
    congr 1; field_simp [(add_pos ha hb).ne']; ring
  · rw [predictiveDensity_betaMeasure_true ha hb, bernoulliKernelDensity_true_of_mem hmem]

/-- **Tempered Beta-Binomial(1) Posterior Predictive Measure Identity**: for `0 < α`, `0 < β`,
`0 ≤ τ` (in particular `0 < τ`), and counts `x + z = n`, the posterior `predictiveMeasure` under
`betaMeasure (τ * x + α) (τ * z + β)` equals
`bernoulliMeasure true false ⟨(τ * x + α) / (τ * n + α + β), _⟩`, assigning probability
$(\tau x + \alpha) / (\tau n + \alpha + \beta)$ to `true` and
$(\tau z + \beta) / (\tau n + \alpha + \beta)$ to `false`. -/
theorem predictiveMeasure_temperedBeta_eq_bernoulliMeasure {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) {x z n : ℕ} (hxz : x + z = n) :
    predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (betaMeasure (τ * (x : ℝ) + α) (τ * (z : ℝ) + β)) =
      bernoulliMeasure true false
        ⟨(τ * (x : ℝ) + α) / (τ * (n : ℝ) + α + β),
          ⟨by positivity,
            div_le_one_of_le₀
              (by
                have hle : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hxz ▸ Nat.le_add_right x z)
                nlinarith)
              (by positivity)⟩⟩ := by
  have hα' : 0 < τ * (x : ℝ) + α := by positivity
  have hβ' : 0 < τ * (z : ℝ) + β := by positivity
  rw [predictiveMeasure_betaMeasure_eq_bernoulliMeasure hα' hβ']
  congr 1; ext
  change (τ * (x : ℝ) + α) / ((τ * (x : ℝ) + α) + (τ * (z : ℝ) + β)) =
    (τ * (x : ℝ) + α) / (τ * (n : ℝ) + α + β)
  have hn : (x : ℝ) + (z : ℝ) = (n : ℝ) := by exact_mod_cast hxz
  congr 1; rw [← hn]; ring

/-- Probability mass of `true` and `false` under the tempered Beta-Binomial(1) predictive measure.
-/
theorem predictiveMeasure_temperedBeta_real_singleton {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) {x z n : ℕ} (hxz : x + z = n) :
    (predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (betaMeasure (τ * (x : ℝ) + α) (τ * (z : ℝ) + β))).real {true} =
      (τ * (x : ℝ) + α) / (τ * (n : ℝ) + α + β) ∧
    (predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (betaMeasure (τ * (x : ℝ) + α) (τ * (z : ℝ) + β))).real {false} =
      (τ * (z : ℝ) + β) / (τ * (n : ℝ) + α + β) := by
  rw [predictiveMeasure_temperedBeta_eq_bernoulliMeasure hα hβ hτ hxz]
  refine ⟨bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
    (by simp), ?_⟩
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
  change 1 - (τ * (x : ℝ) + α) / (τ * (n : ℝ) + α + β) =
    (τ * (z : ℝ) + β) / (τ * (n : ℝ) + α + β)
  have hden : (τ * (n : ℝ) + α + β) ≠ 0 := (by positivity : 0 < τ * (n : ℝ) + α + β).ne'
  have hn : (x : ℝ) + (z : ℝ) = (n : ℝ) := by exact_mod_cast hxz
  field_simp [hden]; rw [← hn]; ring

/-- Leave-one-out success count $x_{-i}$ obtained by deleting datum `i` from `y : Fin n → Bool`. -/
def looSuccessCount {n : ℕ} (y : Fin n → Bool) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter fun j ↦ y j = true).card
/-- Definitional unfolding of `looSuccessCount`. -/
theorem looSuccessCount_def {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    looSuccessCount y i = ((Finset.univ.erase i).filter fun j ↦ y j = true).card := by rfl
/-- Leave-one-out failure count $z_{-i}$ obtained by deleting datum `i` from `y : Fin n → Bool`. -/
def looFailureCount {n : ℕ} (y : Fin n → Bool) (i : Fin n) : ℕ :=
  ((Finset.univ.erase i).filter fun j ↦ y j = false).card
/-- Definitional unfolding of `looFailureCount`. -/
theorem looFailureCount_def {n : ℕ} (y : Fin n → Bool) (i : Fin n) :
    looFailureCount y i = ((Finset.univ.erase i).filter fun j ↦ y j = false).card := by rfl
/-- Leave-one-out count identity $x_{-i} + z_{-i} = n - 1$ for any observation index `i : Fin n`. -/
@[simp, grind =] theorem looSuccessCount_add_looFailureCount {n : ℕ} (y : Fin n → Bool)
    (i : Fin n) : looSuccessCount y i + looFailureCount y i = n - 1 := by
  classical
  rw [looSuccessCount_def, looFailureCount_def]
  have hnot : ((Finset.univ.erase i).filter fun j ↦ y j = false) =
      (Finset.univ.erase i).filter fun j ↦ ¬ (y j = true) := by ext j; simp
  rw [hnot, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
    Finset.filter_union_filter_not_eq, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]
/-- Leave-one-out expected log pointwise predictive density (`ELPD`) for the conjugate tempered
Beta-Binomial model. -/
noncomputable def betaBinomialLooElpd (α β τ : ℝ) {n : ℕ} (y : Fin n → Bool) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (if y i then
      (τ * (looSuccessCount y i : ℝ) + α) / (τ * ((n - 1 : ℕ) : ℝ) + α + β)
    else (τ * (looFailureCount y i : ℝ) + β) / (τ * ((n - 1 : ℕ) : ℝ) + α + β))
/-- Definitional unfolding of `betaBinomialLooElpd`. -/
theorem betaBinomialLooElpd_def (α β τ : ℝ) {n : ℕ} (y : Fin n → Bool) :
    betaBinomialLooElpd α β τ y = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (if y i then
          (τ * (looSuccessCount y i : ℝ) + α) / (τ * ((n - 1 : ℕ) : ℝ) + α + β)
        else (τ * (looFailureCount y i : ℝ) + β) / (τ * ((n - 1 : ℕ) : ℝ) + α + β)) := by rfl
/-- Evaluation of `betaBinomialLooElpd` via the leave-one-out Beta posterior `predictiveDensity`. -/
theorem betaBinomialLooElpd_apply {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    {n : ℕ} (y : Fin n → Bool) :
    betaBinomialLooElpd α β τ y = (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.log (predictiveDensity bernoulliKernelDensity
          (betaMeasure (τ * (looSuccessCount y i : ℝ) + α)
            (τ * (looFailureCount y i : ℝ) + β)) (y i)) := by
  rw [betaBinomialLooElpd_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hα' : 0 < τ * (looSuccessCount y i : ℝ) + α := by positivity
  have hβ' : 0 < τ * (looFailureCount y i : ℝ) + β := by positivity
  have hsum : (looSuccessCount y i : ℝ) + (looFailureCount y i : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast looSuccessCount_add_looFailureCount y i
  have hden : (τ * (looSuccessCount y i : ℝ) + α) + (τ * (looFailureCount y i : ℝ) + β) =
      τ * ((n - 1 : ℕ) : ℝ) + α + β := by rw [← hsum]; ring
  cases hy : y i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [predictiveDensity_betaMeasure_false hα' hβ', hden]
  · simp only [↓reduceIte]; rw [predictiveDensity_betaMeasure_true hα' hβ', hden]
end BetaBinomial

/-! ### 3. Small-Sample Unsafety of Plug-In Prediction and Finite-Temperature Superiority -/
section SmallSamplePlugInUnsafety
private lemma eq_bernoulliMeasure_of_isProbabilityMeasure (ν : Measure Bool)
    [IsProbabilityMeasure ν] :
    ν = bernoulliMeasure true false ⟨ν.real {true}, by simp⟩ := by
  let q : unitInterval := ⟨ν.real {true}, by simp⟩
  have hsum : ν.real {true} + ν.real {false} = 1 := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    rw [← measureReal_union (by simp) (measurableSet_singleton false), huniv, probReal_univ]
  have hfalse : ν.real {false} = 1 - (q : ℝ) := by
    change ν.real {false} = 1 - ν.real {true}; linarith
  refine eq_bernoulliMeasure (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
    (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
  · have hs_eq : s = Set.univ := by ext b; cases b <;> simp_all
    rw [hs_eq, measure_univ]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp_all
    rw [hs_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν {true})]
    change ENNReal.ofReal (q : ℝ) = ↑(unitInterval.toNNReal q)
    rw [ENNReal.ofReal]; congr 1; ext; exact Real.coe_toNNReal (q : ℝ) (unitInterval.nonneg q)
  · have hs_eq : s = {false} := by ext b; cases b <;> simp_all
    rw [hs_eq, ← ENNReal.ofReal_toReal (measure_ne_top ν {false})]
    change ENNReal.ofReal (ν.real {false}) = ↑(unitInterval.toNNReal (unitInterval.symm q))
    rw [hfalse, ENNReal.ofReal]
    congr 1; ext; exact Real.coe_toNNReal (1 - (q : ℝ)) (unitInterval.one_sub_nonneg q)
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp_all
    simp [hs_eq]
/-- **Exact binary total-variation identity**: $d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q)) =
|p - q|$. -/
@[simp, grind =] theorem predictiveTvDist_bernoulliMeasure (p q : unitInterval) :
    predictiveTvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      |(p : ℝ) - (q : ℝ)| := by
  have hp : (p : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨unitInterval.nonneg p, unitInterval.le_one p⟩
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨unitInterval.nonneg q, unitInterval.le_one q⟩
  rw [← modelMeasure_bernoulliKernelDensity_eq_bernoulliMeasure p,
    ← modelMeasure_bernoulliKernelDensity_eq_bernoulliMeasure q, modelMeasure_def, modelMeasure_def,
    show (fun x ↦ ENNReal.ofReal (bernoulliKernelDensity (p : ℝ) x)) =
      ENNReal.ofReal ∘ bernoulliKernelDensity (p : ℝ) from rfl,
    show (fun x ↦ ENNReal.ofReal (bernoulliKernelDensity (q : ℝ) x)) =
      ENNReal.ofReal ∘ bernoulliKernelDensity (q : ℝ) from rfl,
    predictiveTvDist_withDensity_ofReal (Integrable.of_finite) (Integrable.of_finite)
      (ae_of_all _ (bernoulliKernelDensity_nonneg _))
      (ae_of_all _ (bernoulliKernelDensity_nonneg _)),
    integral_fintype (Integrable.of_finite), Fintype.sum_bool]
  simp only [MeasureTheory.count_real_singleton, one_smul,
    bernoulliKernelDensity_true_of_mem hp, bernoulliKernelDensity_true_of_mem hq,
    bernoulliKernelDensity_false_of_mem hp, bernoulliKernelDensity_false_of_mem hq]
  have hsub : (1 - (p : ℝ)) - (1 - (q : ℝ)) = (q : ℝ) - (p : ℝ) := by ring
  rw [hsub, abs_sub_comm (q : ℝ) (p : ℝ)]; ring
/-- **Exact i.i.d. Bernoulli all-failures sample probability**: under `n` independent draws from
`bernoulliMeasure true false θStar`, the probability of all failures is $(1 - \theta^\star)^n$. -/
theorem measureReal_pi_bernoulliMeasure_all_false (n : ℕ) (θStar : unitInterval) :
    (Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false θStar)).real {fun _ ↦ false} =
      (1 - (θStar : ℝ)) ^ n := by
  have hset : ({fun _ : Fin n ↦ false} : Set (Fin n → Bool)) =
      Set.univ.pi (fun _ : Fin n ↦ ({false} : Set Bool)) := by ext y; simp [funext_iff]
  have hfalse : (bernoulliMeasure true false θStar).real {false} = 1 - (θStar : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem θStar (measurableSet_singleton false) (by simp) rfl
  rw [measureReal_def, hset, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hfalse, Finset.prod_const, Finset.card_fin]
/-- Strict positivity of the all-failures probability $(1 - \theta^\star)^n$ for $\theta^\star < 1$.
-/
theorem measureReal_pi_bernoulliMeasure_all_false_pos (n : ℕ) {θStar : unitInterval}
    (hθ1 : (θStar : ℝ) < 1) :
    0 < (Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false θStar)).real {fun _ ↦ false} := by
  rw [measureReal_pi_bernoulliMeasure_all_false]; exact pow_pos (sub_pos.mpr hθ1) n
/-- Boundary vanishing $(1 - \theta^\star)^n = 0$ when $\theta^\star = 1$ and $1 \le n$. -/
theorem measureReal_pi_bernoulliMeasure_all_false_of_eq_one {n : ℕ} (hn : 1 ≤ n)
    {θStar : unitInterval} (hθ1 : (θStar : ℝ) = 1) :
    (Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false θStar)).real {fun _ ↦ false} = 0 := by
  rw [measureReal_pi_bernoulliMeasure_all_false, hθ1, sub_self,
    zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))]
/-- Empirical success proportion (MLE) $\hat{\theta}_n = x / n \in [0, 1]$ on `y : Fin n → Bool`. -/
noncomputable def bernoulliMle {n : ℕ} (y : Fin n → Bool) : unitInterval :=
  ⟨(successCount y : ℝ) / (n : ℝ), by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      exact_mod_cast (successCount_add_failureCount y ▸ Nat.le_add_right (successCount y) _)⟩
/-- Definitional unfolding of `bernoulliMle`. -/
theorem bernoulliMle_def {n : ℕ} (y : Fin n → Bool) :
    (bernoulliMle y : ℝ) = (successCount y : ℝ) / (n : ℝ) := by rfl
/-- On `fun _ : Fin n ↦ false`, `successCount` equals `0`. -/
@[simp, grind =] theorem successCount_all_false (n : ℕ) :
    successCount (fun _ : Fin n ↦ false) = 0 := by simp [successCount_def]
/-- On `fun _ : Fin n ↦ false`, `failureCount` equals `n`. -/
@[simp, grind =] theorem failureCount_all_false (n : ℕ) :
    failureCount (fun _ : Fin n ↦ false) = n := by simp [failureCount_def]
/-- On `fun _ : Fin n ↦ false`, `bernoulliMle` equals `0 : unitInterval`. -/
@[simp, grind =] theorem bernoulliMle_all_false (n : ℕ) :
    bernoulliMle (fun _ : Fin n ↦ false) = 0 := by ext; simp [bernoulliMle_def]
/-- On all-failures (`1 ≤ n`), `θ = 0` strictly maximizes $(1 - \theta)^n$ over $\theta \in [0, 1]$.
-/
theorem all_false_likelihood_lt_at_zero {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ0 : θ ≠ 0) :
    (∏ i : Fin n, bernoulliKernelDensity θ ((fun _ : Fin n ↦ false) i)) <
      ∏ i : Fin n, bernoulliKernelDensity 0 ((fun _ : Fin n ↦ false) i) := by
  rw [prod_bernoulliKernelDensity_eq _ hθ, prod_bernoulliKernelDensity_eq _ ⟨le_rfl, zero_le_one⟩,
    successCount_all_false, failureCount_all_false]
  simp only [pow_zero, one_mul, sub_zero, one_pow]
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 hθ0.symm
  exact pow_lt_one₀ (by linarith [hθ.2]) (by linarith)
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
/-- Total-variation risk $d_{\mathrm{TV}}(\mathrm{Ber}(\theta^\star), \mathrm{Ber}(0)) =
\theta^\star$. -/
theorem predictiveTvDist_bernoulliMeasure_zero_right (θStar : unitInterval) :
    predictiveTvDist (bernoulliMeasure true false θStar) (bernoulliMeasure true false 0) =
      (θStar : ℝ) := by
  rw [predictiveTvDist_bernoulliMeasure, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero,
    abs_of_nonneg (unitInterval.nonneg θStar)]
/-- **Worst-case optimality of the all-failures plug-in predictive**: for $1 / 2 < \theta^\star \le
1$, `bernoulliMeasure true false 0` maximizes `predictiveTvDist` over all probability measures on
`Bool`. -/
theorem predictiveTvDist_le_plugIn_all_false {θStar : unitInterval} (hθ : 1 / 2 < (θStar : ℝ))
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    predictiveTvDist (bernoulliMeasure true false θStar) ν ≤
      predictiveTvDist (bernoulliMeasure true false θStar) (bernoulliMeasure true false 0) := by
  let q : unitInterval := ⟨ν.real {true}, by simp⟩
  have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
  have hq1 : (q : ℝ) ≤ 1 := unitInterval.le_one q
  rw [eq_bernoulliMeasure_of_isProbabilityMeasure ν, predictiveTvDist_bernoulliMeasure,
    predictiveTvDist_bernoulliMeasure_zero_right]
  exact abs_le.mpr ⟨by change _ ≤ (θStar : ℝ) - (q : ℝ); linarith,
    by change (θStar : ℝ) - (q : ℝ) ≤ _; linarith⟩
/-- **Infinite Kullback–Leibler risk of all-failures plug-in prediction** for $0 < \theta^\star$. -/
theorem klDiv_bernoulliMeasure_zero_right_eq_top {θStar : unitInterval}
    (hθ0 : 0 < (θStar : ℝ)) :
    InformationTheory.klDiv (bernoulliMeasure true false θStar)
      (bernoulliMeasure true false 0) = ∞ := by
  rw [← InformationTheory.binaryKL_def, InformationTheory.binaryKL_zero_right,
    ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Subtype.val h) hθ0.ne']
/-- Tempered Beta-Bernoulli posterior predictive success probability
$q_\tau = \alpha / (\tau n + \alpha + \beta) \in (0, 1)$ on all-failures (`x = 0`, `z = n`). -/
noncomputable def temperedAllFailuresProb {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (n : ℕ) : unitInterval :=
  ⟨α / (τ * (n : ℝ) + α + β),
    ⟨by positivity, div_le_one_of_le₀ (by linarith [mul_nonneg hτ (Nat.cast_nonneg n)])
      (by positivity)⟩⟩
/-- Definitional unfolding of `temperedAllFailuresProb`. -/
theorem temperedAllFailuresProb_def {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ) (n : ℕ) :
    (temperedAllFailuresProb hα hβ hτ n : ℝ) = α / (τ * (n : ℝ) + α + β) := by rfl
/-- `temperedAllFailuresProb` lies strictly inside `(0, 1)` for `0 < α`, `0 < β`, `0 ≤ τ`. -/
theorem temperedAllFailuresProb_mem_Ioo {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (n : ℕ) : (temperedAllFailuresProb hα hβ hτ n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rw [temperedAllFailuresProb_def]
  have htn : 0 ≤ τ * (n : ℝ) := mul_nonneg hτ (Nat.cast_nonneg n)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
/-- Posterior `predictiveMeasure` on all-failures equals `bernoulliMeasure true false q_τ`. -/
theorem predictiveMeasure_powerPosterior_all_false {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 ≤ τ) (n : ℕ) :
    predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
        (powerPosterior (betaMeasure α β) τ
          (fun θ ↦ if θ ∈ Ioo (0 : ℝ) 1 then θ ^ 0 * (1 - θ) ^ n else 0)) =
      bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ n) := by
  rw [powerPosterior_betaMeasure_eq hα hβ hτ 0 n,
    predictiveMeasure_temperedBeta_eq_bernoulliMeasure hα hβ hτ (Nat.zero_add n)]
  congr 1; ext; simp [temperedAllFailuresProb_def]
/-- **Strict total-variation superiority of every finite temperature on all-failures** for
$1 / 2 < \theta^\star \le 1$, `0 < α`, `0 < β`, and `0 < τ`. -/
theorem predictiveTvDist_temperedAllFailures_lt {θStar : unitInterval} (hθ : 1 / 2 < (θStar : ℝ))
    {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (n : ℕ) :
    predictiveTvDist (bernoulliMeasure true false θStar)
        (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) =
      |(θStar : ℝ) - α / (τ * (n : ℝ) + α + β)| ∧
    predictiveTvDist (bernoulliMeasure true false θStar)
        (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) <
      predictiveTvDist (bernoulliMeasure true false θStar) (bernoulliMeasure true false 0) := by
  have hmem := temperedAllFailuresProb_mem_Ioo hα hβ hτ.le n
  rw [temperedAllFailuresProb_def] at hmem
  have htv : predictiveTvDist (bernoulliMeasure true false θStar)
      (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) =
      |(θStar : ℝ) - α / (τ * (n : ℝ) + α + β)| := by
    rw [predictiveTvDist_bernoulliMeasure, temperedAllFailuresProb_def]
  refine ⟨htv, ?_⟩
  rw [htv, predictiveTvDist_bernoulliMeasure_zero_right]
  exact abs_lt.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
/-- **Strict Kullback–Leibler superiority of every finite temperature on all-failures** for
$0 < \theta^\star \le 1$, `0 < α`, `0 < β`, and `0 < τ`. -/
theorem klDiv_temperedAllFailures_lt_top {θStar : unitInterval} (hθ0 : 0 < (θStar : ℝ))
    {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) (n : ℕ) :
    InformationTheory.klDiv (bernoulliMeasure true false θStar)
        (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) < ∞ ∧
    InformationTheory.klDiv (bernoulliMeasure true false θStar)
        (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) <
      InformationTheory.klDiv (bernoulliMeasure true false θStar)
        (bernoulliMeasure true false 0) := by
  have hmem := temperedAllFailuresProb_mem_Ioo hα hβ hτ.le n
  have hne_top : InformationTheory.klDiv (bernoulliMeasure true false θStar)
      (bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n)) ≠ ∞ := by
    rw [← InformationTheory.binaryKL_def]
    exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one θStar hmem.1 hmem.2
  have hlt_top := lt_top_iff_ne_top.mpr hne_top
  refine ⟨hlt_top, ?_⟩; rwa [klDiv_bernoulliMeasure_zero_right_eq_top hθ0]
/-- **Master theorem on small-sample unsafety of the plug-in predictive**: for `1 ≤ n` i.i.d.
Bernoulli draws with `1 / 2 < (θStar : ℝ) < 1`, all-failures has positive probability
$(1 - \theta^\star)^n > 0$, the plug-in MLE predictive `Measure.dirac false` incurs maximal TV error
`θStar` and `klDiv = ∞`, and every finite temperature `0 < τ` strictly improves both TV and KL. -/
theorem plugIn_unsafe_and_finite_temperature_strictly_better {n : ℕ} (hn : 1 ≤ n)
    {θStar : unitInterval} (hθ_half : 1 / 2 < (θStar : ℝ)) (hθ_lt_one : (θStar : ℝ) < 1)
    {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    let dgp := Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false θStar)
    let pPlugIn := bernoulliMeasure true false (bernoulliMle (fun _ : Fin n ↦ false))
    let pTempered := predictiveMeasure (Measure.count : Measure Bool) bernoulliKernelDensity
      (powerPosterior (betaMeasure α β) τ
        (fun θ ↦ ∏ i : Fin n, bernoulliKernelDensity θ ((fun _ : Fin n ↦ false) i)))
    dgp.real {fun _ ↦ false} = (1 - (θStar : ℝ)) ^ n ∧
    0 < dgp.real {fun _ ↦ false} ∧
    (∀ θ ∈ Icc (0 : ℝ) 1, θ ≠ 0 →
      (∏ i : Fin n, bernoulliKernelDensity θ ((fun _ : Fin n ↦ false) i)) <
        ∏ i : Fin n, bernoulliKernelDensity 0 ((fun _ : Fin n ↦ false) i)) ∧
    pPlugIn = Measure.dirac false ∧
    predictiveTvDist (bernoulliMeasure true false θStar) pPlugIn = (θStar : ℝ) ∧
    InformationTheory.klDiv (bernoulliMeasure true false θStar) pPlugIn = ∞ ∧
    predictiveTvDist (bernoulliMeasure true false θStar) pTempered =
      |(θStar : ℝ) - α / (τ * (n : ℝ) + α + β)| ∧
    predictiveTvDist (bernoulliMeasure true false θStar) pTempered <
      predictiveTvDist (bernoulliMeasure true false θStar) pPlugIn ∧
    InformationTheory.klDiv (bernoulliMeasure true false θStar) pTempered <
      InformationTheory.klDiv (bernoulliMeasure true false θStar) pPlugIn := by
  intro dgp pPlugIn pTempered
  have hpPlugIn : pPlugIn = bernoulliMeasure true false 0 := by
    dsimp [pPlugIn]; rw [bernoulliMle_all_false]
  have hpTempered : pTempered =
      bernoulliMeasure true false (temperedAllFailuresProb hα hβ hτ.le n) := by
    dsimp [pTempered]
    rw [powerPosterior_betaMeasure_sample_eq hα hβ hτ.le (fun _ : Fin n ↦ false),
      successCount_all_false, failureCount_all_false,
      ← powerPosterior_betaMeasure_eq hα hβ hτ.le 0 n,
      predictiveMeasure_powerPosterior_all_false hα hβ hτ.le n]
  have hθ0 : 0 < (θStar : ℝ) := by linarith
  obtain ⟨htv_eq, htv_lt⟩ := predictiveTvDist_temperedAllFailures_lt hθ_half hα hβ hτ n
  obtain ⟨_, hkl_lt⟩ := klDiv_temperedAllFailures_lt_top hθ0 hα hβ hτ n
  refine ⟨measureReal_pi_bernoulliMeasure_all_false n θStar,
    measureReal_pi_bernoulliMeasure_all_false_pos n hθ_lt_one,
    fun _ hθ hθ0' ↦ all_false_likelihood_lt_at_zero hn hθ hθ0',
    hpPlugIn.trans (bernoulliMeasure_zero true false),
    hpPlugIn ▸ predictiveTvDist_bernoulliMeasure_zero_right θStar,
    hpPlugIn ▸ klDiv_bernoulliMeasure_zero_right_eq_top hθ0,
    hpTempered ▸ htv_eq, by rwa [hpTempered, hpPlugIn], by rwa [hpTempered, hpPlugIn]⟩
end SmallSamplePlugInUnsafety
end Papers.arxiv_2408_08806
