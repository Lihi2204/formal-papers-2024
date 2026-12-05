module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Measurability
public import TauCeti.Probability.Quantile

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Poisson Regression Model, Subsampling Designs, Information Matrices, and Sensitivity

This module formalizes the Poisson regression model in one covariate, continuous subsampling
designs bounded by the covariate density, Fisher information matrices, standardized determinants,
local $D$-optimality, and the sensitivity and directional-derivative functions.

## Main declarations

* `Papers.«arxiv-2403.18432».regVec`: regression vector $\mathbf{f}(x) = (1, x)^\top$.
* `Papers.«arxiv-2403.18432».poissonMean`, `Papers.«arxiv-2403.18432».poissonRegressionKernel`,
  `Papers.«arxiv-2403.18432».poissonRegressionJointLaw`: conditional Poisson response model and
  joint covariate-response law.
* `Papers.«arxiv-2403.18432».designOfDensity`, `Papers.«arxiv-2403.18432».indicatorDesign`,
  `Papers.«arxiv-2403.18432».pointDesign`, `Papers.«arxiv-2403.18432».IsCovariateDensity`,
  `Papers.«arxiv-2403.18432».HasFiniteTiltMoment`, `Papers.«arxiv-2403.18432».IsSubsamplingDesign`:
  covariate law, exponential-tilt moment condition, and bounded continuous subsampling designs.
* `Papers.«arxiv-2403.18432».elemInfo`, `Papers.«arxiv-2403.18432».designMoment`,
  `Papers.«arxiv-2403.18432».designInfoMatrix`, `Papers.«arxiv-2403.18432».stdDet`: elemental and
  design Fisher information matrices, tilted moments, standardized determinant, positive
  definiteness, and explicit inverse formula.
* `Papers.«arxiv-2403.18432».IsLocallyDOptimalSubsampling`,
  `Papers.«arxiv-2403.18432».IsLocallyDOptimalAtSlope`,
  `Papers.«arxiv-2403.18432».sensitivityQuad`, `Papers.«arxiv-2403.18432».sensitivity`,
  `Papers.«arxiv-2403.18432».directionalDerivD`, `Papers.«arxiv-2403.18432».traceSensitivity`:
  local $D$-optimality, intercept invariance, sensitivity function, and directional derivative.

## Source correspondence

From `ManuskriptPoisson.tex`:

- Section 2 (`\label{sec:model}`, lines 147–175): `regVec`, `poissonMean`,
  `poissonRegressionKernel`, `poissonRegressionJointLaw`, `IsCovariateDensity`,
  `HasFiniteTiltMoment`.
- Section 3 (`\label{sec:design}`, lines 187–262): `designOfDensity`, `indicatorDesign`,
  `covariateCdf`, `covariateQuantile`, `covariateUpperQuantile`, `IsSubsamplingDesign`,
  `elemInfo`, `designMoment`, `designInfoMatrix`, `stdDet`, `IsLocallyDOptimalSubsampling`,
  `IsLocallyDOptimalAtSlope`, `sensitivityQuad`, `sensitivity`.
- Remark 3.1 (`\label{remark:beta0}`, lines 238–242): `isLocallyDOptimalSubsampling_iff_of_eq_snd`,
  `isLocallyDOptimalSubsampling_iff_atSlope`.
- Appendix A (`\section{Proofs}`, lines 830–843): `pointDesign`, `directionalDerivD`,
  `traceSensitivity`, `hasDerivAt_log_det_designInfoMatrix_segment`,
  `traceSensitivity_eq_mul_sensitivity`, `directionalDerivD_designOfDensity`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2403_18432

/-! ### 1. Regression Vector and Poisson Conditional Response Model -/

/-- The univariate linear regression vector $\mathbf{f}(x) = (1, x)^\top$. -/
def regVec (x : ℝ) : Fin 2 → ℝ := ![1, x]

theorem regVec_def (x : ℝ) : regVec x = ![1, x] := by rw [regVec]

@[simp, grind =]
theorem regVec_zero (x : ℝ) : regVec x 0 = 1 := by rw [regVec_def]; rfl

@[simp, grind =]
theorem regVec_one (x : ℝ) : regVec x 1 = x := by rw [regVec_def]; rfl

@[fun_prop]
theorem continuous_regVec : Continuous regVec := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, regVec_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, regVec_one]
    fun_prop

@[fun_prop]
theorem measurable_regVec : Measurable regVec :=
  continuous_regVec.measurable

theorem dotProduct_regVec (x : ℝ) (β : Fin 2 → ℝ) :
    regVec x ⬝ᵥ β = β 0 + β 1 * x := by
  simp [Fin.sum_univ_two, dotProduct, mul_comm]

theorem dotProduct_regVec_right (β : Fin 2 → ℝ) (x : ℝ) :
    β ⬝ᵥ regVec x = β 0 + β 1 * x := by
  rw [dotProduct_comm, dotProduct_regVec]

/-- The conditional Poisson mean $\exp(\mathbf{f}(x)^\top \boldsymbol{\beta}) =
\exp(\beta_0 + \beta_1 x)$ at covariate value $x$. -/
def poissonMean (β : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  Real.exp (regVec x ⬝ᵥ β)

theorem poissonMean_def (β : Fin 2 → ℝ) (x : ℝ) :
    poissonMean β x = Real.exp (regVec x ⬝ᵥ β) := by rw [poissonMean]

@[simp, grind =]
theorem poissonMean_eq (β : Fin 2 → ℝ) (x : ℝ) :
    poissonMean β x = Real.exp (β 0 + β 1 * x) := by
  rw [poissonMean_def, dotProduct_regVec]

theorem poissonMean_pos (β : Fin 2 → ℝ) (x : ℝ) : 0 < poissonMean β x := by
  rw [poissonMean_eq]
  exact Real.exp_pos _

theorem poissonMean_nonneg (β : Fin 2 → ℝ) (x : ℝ) : 0 ≤ poissonMean β x :=
  (poissonMean_pos β x).le

@[fun_prop]
theorem continuous_poissonMean (β : Fin 2 → ℝ) : Continuous (poissonMean β) := by
  have h : poissonMean β = fun x ↦ Real.exp (β 0 + β 1 * x) := funext (poissonMean_eq β)
  rw [h]
  fun_prop

@[fun_prop]
theorem measurable_poissonMean (β : Fin 2 → ℝ) : Measurable (poissonMean β) :=
  (continuous_poissonMean β).measurable

/-- The Markov kernel sending each covariate value $x \in \mathbb{R}$ to the Poisson distribution
with rate $\exp(\beta_0 + \beta_1 x)$ on $\mathbb{N}$. -/
def poissonRegressionKernel (β : Fin 2 → ℝ) : Kernel ℝ ℕ where
  toFun x := poissonMeasure (Real.toNNReal (poissonMean β x))
  measurable' :=
    TauCeti.Probability.measurable_poissonMeasure.comp
      (measurable_real_toNNReal.comp (measurable_poissonMean β))

theorem poissonRegressionKernel_def (β : Fin 2 → ℝ) (x : ℝ) :
    poissonRegressionKernel β x = poissonMeasure (Real.toNNReal (poissonMean β x)) := by
  rw [poissonRegressionKernel]; rfl

@[simp, grind =]
theorem poissonRegressionKernel_apply (β : Fin 2 → ℝ) (x : ℝ) :
    poissonRegressionKernel β x =
      poissonMeasure (Real.toNNReal (Real.exp (β 0 + β 1 * x))) := by
  rw [poissonRegressionKernel_def, poissonMean_eq]

instance isMarkovKernel_poissonRegressionKernel (β : Fin 2 → ℝ) :
    IsMarkovKernel (poissonRegressionKernel β) where
  isProbabilityMeasure x := by
    rw [poissonRegressionKernel_def]
    infer_instance

theorem integral_poissonRegressionKernel (β : Fin 2 → ℝ) (x : ℝ) :
    ∫ y : ℕ, (y : ℝ) ∂(poissonRegressionKernel β x) = Real.exp (β 0 + β 1 * x) := by
  rw [poissonRegressionKernel_apply, TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (Real.exp_nonneg _)]

theorem variance_poissonRegressionKernel (β : Fin 2 → ℝ) (x : ℝ) :
    variance (fun y : ℕ ↦ (y : ℝ)) (poissonRegressionKernel β x) =
      Real.exp (β 0 + β 1 * x) := by
  rw [poissonRegressionKernel_apply, TauCeti.Probability.variance_natCast_poissonMeasure,
    Real.coe_toNNReal _ (Real.exp_nonneg _)]

/-! ### 2. Covariate Density, Law, CDF, Quantiles, and Subsampling Designs -/

/-- The Borel measure on $\mathbb{R}$ with Lebesgue density $f : \mathbb{R} \to \mathbb{R}$
(truncated at zero on negative values via `ENNReal.ofReal`). -/
def designOfDensity (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x)

theorem designOfDensity_def (f : ℝ → ℝ) :
    designOfDensity f = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rw [designOfDensity]

/-- The restriction $f_X \mathbf{1}_S$ of a covariate density $f_X$ to a subset
$S \subseteq \mathbb{R}$. -/
def indicatorDesign (f_X : ℝ → ℝ) (S : Set ℝ) : ℝ → ℝ :=
  fun x ↦ S.indicator f_X x

theorem indicatorDesign_def (f_X : ℝ → ℝ) (S : Set ℝ) :
    indicatorDesign f_X S = fun x ↦ S.indicator f_X x := by
  funext x
  rw [indicatorDesign]

@[simp, grind =]
theorem indicatorDesign_apply (f_X : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    indicatorDesign f_X S x = S.indicator f_X x := by
  rw [indicatorDesign_def]

/-- The single-point design $\xi_x = \alpha \delta_x$ placing mass $\alpha$ at
$x \in \mathbb{R}$. -/
def pointDesign (α x : ℝ) : Measure ℝ :=
  ENNReal.ofReal α • Measure.dirac x

theorem pointDesign_def (α x : ℝ) :
    pointDesign α x = ENNReal.ofReal α • Measure.dirac x := by
  rw [pointDesign]

/-- Predicate asserting that $f_X : \mathbb{R} \to \mathbb{R}$ is a probability density function
on $\mathbb{R}$ with respect to Lebesgue measure. -/
def IsCovariateDensity (f_X : ℝ → ℝ) : Prop :=
  Measurable f_X ∧ (∀ x : ℝ, 0 ≤ f_X x) ∧ ∫ x : ℝ, f_X x = 1

theorem isCovariateDensity_def (f_X : ℝ → ℝ) :
    IsCovariateDensity f_X ↔
      Measurable f_X ∧ (∀ x : ℝ, 0 ≤ f_X x) ∧ ∫ x : ℝ, f_X x = 1 :=
  Iff.rfl

/-- The joint distribution of $(X_i, Y_i)$ under covariate density $f_X$ and Poisson regression
parameter $\boldsymbol{\beta}$. -/
def poissonRegressionJointLaw (f_X : ℝ → ℝ) (β : Fin 2 → ℝ) : Measure (ℝ × ℕ) :=
  designOfDensity f_X ⊗ₘ poissonRegressionKernel β

theorem poissonRegressionJointLaw_def (f_X : ℝ → ℝ) (β : Fin 2 → ℝ) :
    poissonRegressionJointLaw f_X β = designOfDensity f_X ⊗ₘ poissonRegressionKernel β := by
  rw [poissonRegressionJointLaw]

/-- Cumulative distribution function $F_X(x)$ of a covariate with Lebesgue density $f_X$. -/
def covariateCdf (f_X : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (designOfDensity f_X) x

theorem covariateCdf_def (f_X : ℝ → ℝ) (x : ℝ) :
    covariateCdf f_X x = ProbabilityTheory.cdf (designOfDensity f_X) x := by
  rw [covariateCdf]

/-- Lower $\alpha$-quantile $q_\alpha = F_X^{-1}(\alpha)$ of a covariate with density $f_X$. -/
def covariateQuantile (f_X : ℝ → ℝ) (t : ℝ) : ℝ :=
  (designOfDensity f_X).quantile t

theorem covariateQuantile_def (f_X : ℝ → ℝ) (t : ℝ) :
    covariateQuantile f_X t = (designOfDensity f_X).quantile t := by
  rw [covariateQuantile]

/-- Upper $\alpha$-quantile of a covariate with density $f_X$. -/
def covariateUpperQuantile (f_X : ℝ → ℝ) (t : ℝ) : ℝ :=
  (designOfDensity f_X).upperQuantile t

theorem covariateUpperQuantile_def (f_X : ℝ → ℝ) (t : ℝ) :
    covariateUpperQuantile f_X t = (designOfDensity f_X).upperQuantile t := by
  rw [covariateUpperQuantile]

/-- Assumption (A2): exponential-tilt second-moment integrability
$\mathbb{E}(X_i^2 \exp(\beta_1 X_i)) < \infty$. -/
def HasFiniteTiltMoment (f_X : ℝ → ℝ) (β₁ : ℝ) : Prop :=
  Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * f_X x)

theorem hasFiniteTiltMoment_def (f_X : ℝ → ℝ) (β₁ : ℝ) :
    HasFiniteTiltMoment f_X β₁ ↔
      Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * f_X x) :=
  Iff.rfl

/-- A continuous subsampling design of proportion $\alpha$ bounded by the covariate density $f_X$,
represented by its Lebesgue density $f_\xi$ satisfying $0 \le f_\xi(x) \le f_X(x)$ and
$\int f_\xi(x)\,dx = \alpha$. -/
def IsSubsamplingDesign (f_X : ℝ → ℝ) (α : ℝ) (f_ξ : ℝ → ℝ) : Prop :=
  Measurable f_ξ ∧ (∀ x : ℝ, 0 ≤ f_ξ x) ∧ (∀ x : ℝ, f_ξ x ≤ f_X x) ∧ ∫ x : ℝ, f_ξ x = α

theorem isSubsamplingDesign_def (f_X : ℝ → ℝ) (α : ℝ) (f_ξ : ℝ → ℝ) :
    IsSubsamplingDesign f_X α f_ξ ↔
      Measurable f_ξ ∧ (∀ x : ℝ, 0 ≤ f_ξ x) ∧ (∀ x : ℝ, f_ξ x ≤ f_X x) ∧ ∫ x : ℝ, f_ξ x = α :=
  Iff.rfl

namespace IsCovariateDensity

theorem measurable {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) : Measurable f_X := hf.1

theorem nonneg {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) (x : ℝ) : 0 ≤ f_X x := hf.2.1 x

theorem integral_eq_one {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) : ∫ x : ℝ, f_X x = 1 := hf.2.2

theorem integrable {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) : Integrable f_X :=
  integrable_of_integral_eq_one hf.integral_eq_one

theorem isProbabilityMeasure {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) :
    IsProbabilityMeasure (designOfDensity f_X) where
  measure_univ := by
    rw [designOfDensity_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]

theorem nullSingletonClass {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) :
    NullSingletonClass (designOfDensity f_X) where
  measure_singleton x := by
    have _ := hf
    rw [designOfDensity_def, withDensity_apply _ (measurableSet_singleton x),
      setLIntegral_measure_zero _ _ (measure_singleton x)]

theorem continuous_covariateCdf {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) :
    Continuous (covariateCdf f_X) := by
  have := hf.isProbabilityMeasure
  have := hf.nullSingletonClass
  exact Measure.continuous_cdf_of_noAtoms (designOfDensity f_X)

theorem covariateCdf_eq_setIntegral {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) (x : ℝ) :
    covariateCdf f_X x = ∫ t in Iic x, f_X t := by
  have := hf.isProbabilityMeasure
  rw [covariateCdf_def, cdf_eq_real, designOfDensity_def, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hf.nonneg t)]

theorem covariateCdf_covariateQuantile {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    covariateCdf f_X (covariateQuantile f_X t) = t := by
  have := hf.isProbabilityMeasure
  have := hf.nullSingletonClass
  exact Measure.cdf_quantile_of_noAtoms (designOfDensity f_X) ht.1 ht.2

theorem covariateLaw_real_Iic_covariateQuantile {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (designOfDensity f_X).real (Iic (covariateQuantile f_X t)) = t := by
  have := hf.isProbabilityMeasure
  rw [← cdf_eq_real, ← covariateCdf_def]
  exact hf.covariateCdf_covariateQuantile ht

theorem covariateLaw_real_Ioi_covariateQuantile {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (designOfDensity f_X).real (Ioi (covariateQuantile f_X t)) = 1 - t := by
  have := hf.isProbabilityMeasure
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, ← covariateCdf_def,
    hf.covariateCdf_covariateQuantile ht]

end IsCovariateDensity

theorem HasFiniteTiltMoment.integrable_pow_mul {f_X : ℝ → ℝ} {β₁ : ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁) {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_X x) := by
  have hexp_meas : Measurable (fun x : ℝ ↦ Real.exp (β₁ * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (β₁ * x) * f_X x) := by
    have hdom : Integrable
        (fun x : ℝ ↦ Real.exp |β₁| * f_X x + x ^ 2 * Real.exp (β₁ * x) * f_X x) :=
      (hf.integrable.const_mul (Real.exp |β₁|)).add hm
    refine hdom.mono' (hexp_meas.mul hf.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf.nonneg x))]
    by_cases hx : |x| ≤ 1
    · have hbx : β₁ * x ≤ |β₁| := by
        calc β₁ * x ≤ |β₁ * x| := le_abs_self _
          _ = |β₁| * |x| := abs_mul _ _
          _ ≤ |β₁| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
          _ = |β₁| := mul_one _
      have h1 : Real.exp (β₁ * x) * f_X x ≤ Real.exp |β₁| * f_X x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbx) (hf.nonneg x)
      have h2 : 0 ≤ x ^ 2 * Real.exp (β₁ * x) * f_X x :=
        mul_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _)) (hf.nonneg x)
      linarith
    · push Not at hx
      have hx2 : 1 ≤ x ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
      have h1 : Real.exp (β₁ * x) * f_X x ≤ x ^ 2 * Real.exp (β₁ * x) * f_X x := by
        calc Real.exp (β₁ * x) * f_X x = 1 * Real.exp (β₁ * x) * f_X x := by ring
          _ ≤ x ^ 2 * Real.exp (β₁ * x) * f_X x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg _))
              (hf.nonneg x)
      have h2 : 0 ≤ Real.exp |β₁| * f_X x :=
        mul_nonneg (Real.exp_nonneg _) (hf.nonneg x)
      linarith
  have hdom : Integrable
      (fun x : ℝ ↦ Real.exp (β₁ * x) * f_X x + x ^ 2 * Real.exp (β₁ * x) * f_X x) :=
    h0.add hm
  refine hdom.mono' (((measurable_id.pow_const k).mul hexp_meas).mul
    hf.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (hf.nonneg x)]
  have hpow : |x| ^ k ≤ 1 + x ^ 2 := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      linarith [sq_nonneg x]
    · have : |x| ^ k ≤ |x| ^ 2 := pow_le_pow_right₀ hx1.le hk
      rw [sq_abs] at this
      linarith
  calc |x| ^ k * Real.exp (β₁ * x) * f_X x
      ≤ (1 + x ^ 2) * Real.exp (β₁ * x) * f_X x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (hf.nonneg x)
    _ = Real.exp (β₁ * x) * f_X x + x ^ 2 * Real.exp (β₁ * x) * f_X x := by ring

namespace IsSubsamplingDesign

theorem measurable {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (hξ : IsSubsamplingDesign f_X α f_ξ) :
    Measurable f_ξ := hξ.1

theorem nonneg {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (hξ : IsSubsamplingDesign f_X α f_ξ) (x : ℝ) :
    0 ≤ f_ξ x := hξ.2.1 x

theorem le_density {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (hξ : IsSubsamplingDesign f_X α f_ξ) (x : ℝ) :
    f_ξ x ≤ f_X x := hξ.2.2.1 x

theorem integral_eq {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (hξ : IsSubsamplingDesign f_X α f_ξ) :
    ∫ x : ℝ, f_ξ x = α := hξ.2.2.2

theorem integrable {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hξ : IsSubsamplingDesign f_X α f_ξ) :
    Integrable f_ξ :=
  hf.integrable.mono' hξ.measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hξ.nonneg x)]; exact hξ.le_density x)

theorem integrable_pow_mul {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) {k : ℕ} (hk : k ≤ 2) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (β₁ * x) * f_ξ x) := by
  have hexp_meas : Measurable (fun x : ℝ ↦ Real.exp (β₁ * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  refine (hm.integrable_pow_mul hf hk).norm.mono'
    (((measurable_id.pow_const k).mul hexp_meas).mul hξ.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (hξ.nonneg x), norm_mul, norm_mul, norm_pow,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (hf.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hξ.le_density x)
    (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_nonneg _))

theorem convex {f_X : ℝ → ℝ} {α : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X)
    (h₁ : IsSubsamplingDesign f_X α f₁) (h₂ : IsSubsamplingDesign f_X α f₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSubsamplingDesign f_X α (fun x ↦ (1 - t) * f₁ x + t * f₂ x) := by
  have hm₁ : Measurable (fun x ↦ (1 - t) * f₁ x) := measurable_const.mul h₁.measurable
  have hm₂ : Measurable (fun x ↦ t * f₂ x) := measurable_const.mul h₂.measurable
  refine ⟨hm₁.add hm₂, fun x ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h₁.nonneg x))
    (mul_nonneg ht0 (h₂.nonneg x)), fun x ↦ ?_, ?_⟩
  · calc (1 - t) * f₁ x + t * f₂ x
        ≤ (1 - t) * f_X x + t * f_X x := add_le_add
          (mul_le_mul_of_nonneg_left (h₁.le_density x) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (h₂.le_density x) ht0)
      _ = f_X x := by ring
  · rw [integral_add ((h₁.integrable hf).const_mul _) ((h₂.integrable hf).const_mul _),
      integral_const_mul, integral_const_mul, h₁.integral_eq, h₂.integral_eq]
    ring

end IsSubsamplingDesign

/-- An indicator design $f_X \mathbf{1}_S$ on a measurable set $S$ with $\int_S f_X = \alpha$
is a valid subsampling design of proportion $\alpha$. -/
theorem isSubsamplingDesign_indicator {f_X : ℝ → ℝ} {α : ℝ} {S : Set ℝ}
    (hf : IsCovariateDensity f_X) (hS : MeasurableSet S)
    (hα : ∫ x in S, f_X x = α) :
    IsSubsamplingDesign f_X α (indicatorDesign f_X S) := by
  refine ⟨hf.measurable.indicator hS, fun x ↦ Set.indicator_nonneg (fun y _ ↦ hf.nonneg y) x,
    fun x ↦ ?_, ?_⟩
  · rw [indicatorDesign_apply]
    by_cases hx : x ∈ S <;> simp [hx, hf.nonneg x]
  · have heq : indicatorDesign f_X S = S.indicator f_X := funext (indicatorDesign_apply f_X S)
    rw [heq, integral_indicator hS, hα]

/-! ### 3. Information Matrices, Moments, Standardized Determinant, and Inverse -/

/-- Elemental Fisher information matrix $\mathbf{M}(x, \boldsymbol{\beta}) =
\exp(\beta_0 + \beta_1 x) \mathbf{f}(x) \mathbf{f}(x)^\top$ at covariate value $x$. -/
def elemInfo (β : Fin 2 → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  poissonMean β x • ProbabilityTheory.elemInfoMatrix (regVec x)

theorem elemInfo_def (β : Fin 2 → ℝ) (x : ℝ) :
    elemInfo β x = poissonMean β x • ProbabilityTheory.elemInfoMatrix (regVec x) := by
  rw [elemInfo]

@[simp, grind =]
theorem elemInfo_apply (β : Fin 2 → ℝ) (x : ℝ) (i j : Fin 2) :
    elemInfo β x i j = Real.exp (β 0 + β 1 * x) * (regVec x i * regVec x j) := by
  rw [elemInfo_def, Matrix.smul_apply, poissonMean_eq, ProbabilityTheory.elemInfoMatrix_apply,
    smul_eq_mul]

/-- The $k$-th exponential-tilt design moment
$m_k(\xi, \beta_1) = \int x^k \exp(\beta_1 x) f_\xi(x) \, dx$. -/
def designMoment (f_ξ : ℝ → ℝ) (β₁ : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * Real.exp (β₁ * x) * f_ξ x

theorem designMoment_def (f_ξ : ℝ → ℝ) (β₁ : ℝ) (k : ℕ) :
    designMoment f_ξ β₁ k = ∫ x : ℝ, x ^ k * Real.exp (β₁ * x) * f_ξ x := by
  rw [designMoment]

/-- The design Fisher information matrix
$\mathbf{M}(\xi, \boldsymbol{\beta}) = \int \mathbf{M}(x, \boldsymbol{\beta}) \, \xi(dx)$. -/
def designInfoMatrix (f_ξ : ℝ → ℝ) (β : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ x : ℝ, elemInfo β x ∂(designOfDensity f_ξ)

theorem designInfoMatrix_def (f_ξ : ℝ → ℝ) (β : Fin 2 → ℝ) :
    designInfoMatrix f_ξ β = ∫ x : ℝ, elemInfo β x ∂(designOfDensity f_ξ) := by
  rw [designInfoMatrix]

/-- The standardized determinant
$d(\xi, \beta_1) = m_0(\xi, \beta_1) m_2(\xi, \beta_1) - m_1(\xi, \beta_1)^2$. -/
def stdDet (f_ξ : ℝ → ℝ) (β₁ : ℝ) : ℝ :=
  designMoment f_ξ β₁ 0 * designMoment f_ξ β₁ 2 - (designMoment f_ξ β₁ 1) ^ 2

theorem stdDet_def (f_ξ : ℝ → ℝ) (β₁ : ℝ) :
    stdDet f_ξ β₁ =
      designMoment f_ξ β₁ 0 * designMoment f_ξ β₁ 2 - (designMoment f_ξ β₁ 1) ^ 2 := by
  rw [stdDet]

/-- Local $D$-optimality of a subsampling design $f_{\xi^*}$ at parameter $\boldsymbol{\beta}$. -/
def IsLocallyDOptimalSubsampling (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ)
    (f_ξ_star : ℝ → ℝ) : Prop :=
  IsSubsamplingDesign f_X α f_ξ_star ∧
    ∀ f_ξ : ℝ → ℝ, IsSubsamplingDesign f_X α f_ξ →
      Real.log (designInfoMatrix f_ξ β).det ≤ Real.log (designInfoMatrix f_ξ_star β).det

theorem isLocallyDOptimalSubsampling_def (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ)
    (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      IsSubsamplingDesign f_X α f_ξ_star ∧
        ∀ f_ξ : ℝ → ℝ, IsSubsamplingDesign f_X α f_ξ →
          Real.log (designInfoMatrix f_ξ β).det ≤ Real.log (designInfoMatrix f_ξ_star β).det :=
  Iff.rfl

/-- Local $D$-optimality of a subsampling design $f_{\xi^*}$ parameterized solely by the slope
$\beta_1$ via the standardized determinant $d(\xi, \beta_1)$. -/
def IsLocallyDOptimalAtSlope (f_X : ℝ → ℝ) (α β₁ : ℝ) (f_ξ_star : ℝ → ℝ) : Prop :=
  IsSubsamplingDesign f_X α f_ξ_star ∧
    ∀ f_ξ : ℝ → ℝ, IsSubsamplingDesign f_X α f_ξ →
      stdDet f_ξ β₁ ≤ stdDet f_ξ_star β₁

theorem isLocallyDOptimalAtSlope_def (f_X : ℝ → ℝ) (α β₁ : ℝ) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalAtSlope f_X α β₁ f_ξ_star ↔
      IsSubsamplingDesign f_X α f_ξ_star ∧
        ∀ f_ξ : ℝ → ℝ, IsSubsamplingDesign f_X α f_ξ →
          stdDet f_ξ β₁ ≤ stdDet f_ξ_star β₁ :=
  Iff.rfl

/-- Quadratic polynomial factor $m_0(\xi, \beta_1) x^2 - 2 m_1(\xi, \beta_1) x + m_2(\xi, \beta_1)$
appearing in the Poisson regression sensitivity function. -/
def sensitivityQuad (f_ξ : ℝ → ℝ) (β₁ x : ℝ) : ℝ :=
  designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x + designMoment f_ξ β₁ 2

theorem sensitivityQuad_def (f_ξ : ℝ → ℝ) (β₁ x : ℝ) :
    sensitivityQuad f_ξ β₁ x =
      designMoment f_ξ β₁ 0 * x ^ 2 - 2 * designMoment f_ξ β₁ 1 * x + designMoment f_ξ β₁ 2 := by
  rw [sensitivityQuad]

/-- Section 3 sensitivity function
$\psi(x, \xi, \beta_1) = \frac{1}{d(\xi, \beta_1)} \exp(\beta_1 x)
(m_0(\xi, \beta_1) x^2 - 2 m_1(\xi, \beta_1) x + m_2(\xi, \beta_1))$. -/
def sensitivity (f_ξ : ℝ → ℝ) (β₁ x : ℝ) : ℝ :=
  (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) * sensitivityQuad f_ξ β₁ x

theorem sensitivity_def (f_ξ : ℝ → ℝ) (β₁ x : ℝ) :
    sensitivity f_ξ β₁ x =
      (stdDet f_ξ β₁)⁻¹ * Real.exp (β₁ * x) * sensitivityQuad f_ξ β₁ x := by
  rw [sensitivity]

/-- Directional derivative $\Psi(\xi, \eta, \boldsymbol{\beta}) =
\mathrm{trace}(\mathbf{M}(\xi, \boldsymbol{\beta})^{-1} \mathbf{M}(\eta, \boldsymbol{\beta})) - 2$
of the $D$-criterion at $\xi$ in the direction of $\eta$. -/
def directionalDerivD (f_ξ f_η : ℝ → ℝ) (β : Fin 2 → ℝ) : ℝ :=
  ((designInfoMatrix f_ξ β)⁻¹ * designInfoMatrix f_η β).trace - 2

theorem directionalDerivD_def (f_ξ f_η : ℝ → ℝ) (β : Fin 2 → ℝ) :
    directionalDerivD f_ξ f_η β =
      ((designInfoMatrix f_ξ β)⁻¹ * designInfoMatrix f_η β).trace - 2 := by
  rw [directionalDerivD]

/-- Appendix A trace sensitivity expression
$\mathrm{trace}(\mathbf{M}(\xi, \boldsymbol{\beta})^{-1} \mathbf{M}(\xi_x, \boldsymbol{\beta}))$
for a single-point design $\xi_x = \alpha \delta_x$. -/
def traceSensitivity (α : ℝ) (f_ξ : ℝ → ℝ) (β : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ((designInfoMatrix f_ξ β)⁻¹ * (∫ z : ℝ, elemInfo β z ∂(pointDesign α x))).trace

theorem traceSensitivity_def (α : ℝ) (f_ξ : ℝ → ℝ) (β : Fin 2 → ℝ) (x : ℝ) :
    traceSensitivity α f_ξ β x =
      ((designInfoMatrix f_ξ β)⁻¹ * (∫ z : ℝ, elemInfo β z ∂(pointDesign α x))).trace := by
  rw [traceSensitivity]

/-! ### 4. Entrywise Formulas, Positive Definiteness, Inverse, and Directional Derivatives -/

/-- Local `ESeminormedAddMonoid` instance on `2 × 2` real matrices for Bochner integration. -/
local instance instESeminormedAddMonoidMatrixFin2 :
    ESeminormedAddMonoid (Matrix (Fin 2) (Fin 2) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid

/-- Local `ContinuousENorm` instance on `2 × 2` real matrices for Bochner integration. -/
local instance instContinuousENormMatrixFin2 : ContinuousENorm (Matrix (Fin 2) (Fin 2) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

private def entryLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem integrable_matrix_of_entries {μ : Measure ℝ}
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : ∀ i j : Fin 2, Integrable (fun x : ℝ ↦ g x i j) μ) :
    Integrable g μ := by
  let E (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = p.1 ∧ j = p.2 then 1 else 0
  have heq : g = fun x : ℝ ↦ ∑ p : Fin 2 × Fin 2, g x p.1 p.2 • E p := by
    ext x i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [E]
    · intro p _ hp
      have hne : ¬ (i = p.1 ∧ j = p.2) := by
        rintro ⟨rfl, rfl⟩
        exact hp rfl
      simp [E, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [heq]
  have hterm (p : Fin 2 × Fin 2) : Integrable (fun x : ℝ ↦ g x p.1 p.2 • E p) μ :=
    (hg p.1 p.2).smul_const (E p)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))

private theorem integral_matrix_apply {μ : Measure ℝ}
    {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hg : Integrable g μ) (i j : Fin 2) :
    (∫ x : ℝ, g x ∂μ) i j = ∫ x : ℝ, g x i j ∂μ :=
  ((entryLM i j).toContinuousLinearMap.integral_comp_comm hg).symm

private theorem integrable_smul_elemInfo {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    Integrable (fun x : ℝ ↦ f_ξ x • elemInfo β x) := by
  refine integrable_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 0 0) =
        fun x ↦ Real.exp (β 0) * (x ^ 0 * Real.exp (β 1 * x) * f_ξ x) := by
      ext x; simp [Real.exp_add]; ring
    rw [h]
    exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
  · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 0 1) =
        fun x ↦ Real.exp (β 0) * (x ^ 1 * Real.exp (β 1 * x) * f_ξ x) := by
      ext x; simp [Real.exp_add]; ring
    rw [h]
    exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
  · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 1 0) =
        fun x ↦ Real.exp (β 0) * (x ^ 1 * Real.exp (β 1 * x) * f_ξ x) := by
      ext x; simp [Real.exp_add]; ring
    rw [h]
    exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
  · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 1 1) =
        fun x ↦ Real.exp (β 0) * (x ^ 2 * Real.exp (β 1 * x) * f_ξ x) := by
      ext x; simp [Real.exp_add]; ring
    rw [h]
    exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _

theorem designInfoMatrix_eq_integral {f_ξ : ℝ → ℝ} (hξ_meas : Measurable f_ξ)
    (hξ_nn : ∀ x : ℝ, 0 ≤ f_ξ x) (β : Fin 2 → ℝ) :
    designInfoMatrix f_ξ β = ∫ x : ℝ, f_ξ x • elemInfo β x := by
  rw [designInfoMatrix_def, designOfDensity_def]
  exact TauCeti.Probability.integral_withDensity_ofReal hξ_meas.aemeasurable
    (ae_of_all _ hξ_nn) (elemInfo β)

theorem designInfoMatrix_apply_00 {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    designInfoMatrix f_ξ β 0 0 = Real.exp (β 0) * designMoment f_ξ (β 1) 0 := by
  rw [designInfoMatrix_eq_integral hξ.measurable hξ.nonneg,
    integral_matrix_apply (integrable_smul_elemInfo β hf hm hξ) 0 0, designMoment_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Real.exp_add]
  ring

theorem designInfoMatrix_apply_01 {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    designInfoMatrix f_ξ β 0 1 = Real.exp (β 0) * designMoment f_ξ (β 1) 1 := by
  rw [designInfoMatrix_eq_integral hξ.measurable hξ.nonneg,
    integral_matrix_apply (integrable_smul_elemInfo β hf hm hξ) 0 1, designMoment_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Real.exp_add]
  ring

theorem designInfoMatrix_apply_10 {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    designInfoMatrix f_ξ β 1 0 = Real.exp (β 0) * designMoment f_ξ (β 1) 1 := by
  rw [designInfoMatrix_eq_integral hξ.measurable hξ.nonneg,
    integral_matrix_apply (integrable_smul_elemInfo β hf hm hξ) 1 0, designMoment_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Real.exp_add]
  ring

theorem designInfoMatrix_apply_11 {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    designInfoMatrix f_ξ β 1 1 = Real.exp (β 0) * designMoment f_ξ (β 1) 2 := by
  rw [designInfoMatrix_eq_integral hξ.measurable hξ.nonneg,
    integral_matrix_apply (integrable_smul_elemInfo β hf hm hξ) 1 1, designMoment_def,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Real.exp_add]
  ring

theorem designInfoMatrix_isSymm {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    (designInfoMatrix f_ξ β).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [designInfoMatrix_apply_01 β hf hm hξ, designInfoMatrix_apply_10 β hf hm hξ]

theorem det_designInfoMatrix {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    (designInfoMatrix f_ξ β).det = Real.exp (2 * β 0) * stdDet f_ξ (β 1) := by
  rw [Matrix.det_fin_two, designInfoMatrix_apply_00 β hf hm hξ,
    designInfoMatrix_apply_01 β hf hm hξ, designInfoMatrix_apply_10 β hf hm hξ,
    designInfoMatrix_apply_11 β hf hm hξ, stdDet_def, two_mul, Real.exp_add]
  ring

theorem designMoment_zero_pos {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    0 < designMoment f_ξ β₁ 0 := by
  rw [designMoment_def]
  have hint : Integrable (fun x : ℝ ↦ x ^ 0 * Real.exp (β₁ * x) * f_ξ x) :=
    hξ.integrable_pow_mul hf hm (by decide)
  have hnn : 0 ≤ fun x : ℝ ↦ x ^ 0 * Real.exp (β₁ * x) * f_ξ x := fun x ↦ by
    simp only [pow_zero, one_mul]
    exact mul_nonneg (Real.exp_nonneg _) (hξ.nonneg x)
  by_contra! hle
  have hzero : ∫ x : ℝ, x ^ 0 * Real.exp (β₁ * x) * f_ξ x = 0 :=
    le_antisymm hle (integral_nonneg hnn)
  rw [integral_eq_zero_iff_of_nonneg hnn hint] at hzero
  have hf_ae : f_ξ =ᵐ[volume] 0 := by
    refine hzero.mono fun x hx ↦ ?_
    simp only [pow_zero, one_mul, Pi.zero_apply, mul_eq_zero] at hx ⊢
    exact hx.resolve_left (Real.exp_ne_zero _)
  have hint_α : ∫ x : ℝ, f_ξ x = 0 := by
    rw [integral_congr_ae hf_ae]
    exact integral_zero ℝ ℝ
  linarith [hξ.integral_eq]

theorem stdDet_pos {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    0 < stdDet f_ξ β₁ := by
  set m₀ := designMoment f_ξ β₁ 0
  set m₁ := designMoment f_ξ β₁ 1
  set m₂ := designMoment f_ξ β₁ 2
  have hm₀ : 0 < m₀ := designMoment_zero_pos hf hm hξ hα
  set c := m₁ / m₀
  have hi₀ : Integrable (fun x : ℝ ↦ x ^ 0 * Real.exp (β₁ * x) * f_ξ x) :=
    hξ.integrable_pow_mul hf hm (by decide)
  have hi₁ : Integrable (fun x : ℝ ↦ x ^ 1 * Real.exp (β₁ * x) * f_ξ x) :=
    hξ.integrable_pow_mul hf hm (by decide)
  have hi₂ : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * f_ξ x) :=
    hξ.integrable_pow_mul hf hm (by decide)
  let g : ℝ → ℝ := fun x ↦ (x - c) ^ 2 * (Real.exp (β₁ * x) * f_ξ x)
  have hg_eq : g = fun x : ℝ ↦
      (x ^ 2 * Real.exp (β₁ * x) * f_ξ x -
        (2 * c) * (x ^ 1 * Real.exp (β₁ * x) * f_ξ x)) +
        c ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f_ξ x) := by
    ext x; dsimp [g]; ring
  have hg_int1 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * f_ξ x -
      (2 * c) * (x ^ 1 * Real.exp (β₁ * x) * f_ξ x)) :=
    hi₂.sub (hi₁.const_mul (2 * c))
  have hg_int2 : Integrable (fun x : ℝ ↦ c ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f_ξ x)) :=
    hi₀.const_mul (c ^ 2)
  have hg_int : Integrable g := by
    rw [hg_eq]
    exact hg_int1.add hg_int2
  have hg_nn : 0 ≤ g := fun x ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hξ.nonneg x))
  have hg_val : ∫ x : ℝ, g x = stdDet f_ξ β₁ / m₀ := by
    rw [hg_eq, integral_add hg_int1 hg_int2,
      integral_sub hi₂ (hi₁.const_mul (2 * c)), integral_const_mul, integral_const_mul,
      ← designMoment_def, ← designMoment_def, ← designMoment_def, stdDet_def]
    dsimp [c, m₀, m₁, m₂]
    have hm₀' : designMoment f_ξ β₁ 0 ≠ 0 := hm₀.ne'
    field_simp [hm₀']
    ring
  by_contra! hle
  have hzero : ∫ x : ℝ, g x = 0 :=
    le_antisymm (hg_val ▸ div_nonpos_of_nonpos_of_nonneg hle hm₀.le) (integral_nonneg hg_nn)
  rw [integral_eq_zero_iff_of_nonneg hg_nn hg_int] at hzero
  have hne : ∀ᵐ x : ℝ, x ≠ c := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact measure_singleton c
  have hf_ae : f_ξ =ᵐ[volume] 0 := by
    refine (hzero.and hne).mono fun x ⟨hx, hxc⟩ ↦ ?_
    dsimp [g] at hx
    rcases mul_eq_zero.mp hx with hsq | hexp
    · exact False.elim (hxc (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    · exact (mul_eq_zero.mp hexp).resolve_left (Real.exp_ne_zero _)
  have hint_α : ∫ x : ℝ, f_ξ x = 0 := by
    rw [integral_congr_ae hf_ae]
    exact integral_zero ℝ ℝ
  linarith [hξ.integral_eq]

theorem designInfoMatrix_posDef {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    (designInfoMatrix f_ξ β).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨designInfoMatrix_isSymm β hf hm hξ, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  set m₀ := designMoment f_ξ (β 1) 0
  set m₁ := designMoment f_ξ (β 1) 1
  set m₂ := designMoment f_ξ (β 1) 2
  have hm₀ : 0 < m₀ := designMoment_zero_pos hf hm hξ hα
  have hm₀' : designMoment f_ξ (β 1) 0 ≠ 0 := hm₀.ne'
  have hd : 0 < stdDet f_ξ (β 1) := stdDet_pos hf hm hξ hα
  have hquad : v ⬝ᵥ (designInfoMatrix f_ξ β *ᵥ v) =
      Real.exp (β 0) * m₀⁻¹ *
        ((m₀ * v 0 + m₁ * v 1) ^ 2 + stdDet f_ξ (β 1) * v 1 ^ 2) := by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec,
      designInfoMatrix_apply_00 β hf hm hξ, designInfoMatrix_apply_01 β hf hm hξ,
      designInfoMatrix_apply_10 β hf hm hξ, designInfoMatrix_apply_11 β hf hm hξ, stdDet_def]
    dsimp [m₀, m₁, m₂]
    field_simp [hm₀']
    ring
  rw [hquad]
  refine mul_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr hm₀)) ?_
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i; fin_cases i <;> simp [h0, hv1]
    rw [hv1]
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_ne_zero (mul_ne_zero hm₀.ne' hv0)
  · have hpos1 : 0 < stdDet f_ξ (β 1) * v 1 ^ 2 := mul_pos hd (sq_pos_of_ne_zero hv1)
    linarith [sq_nonneg (m₀ * v 0 + m₁ * v 1)]

/-- Explicit inverse formula for $\mathbf{M}(\xi, \boldsymbol{\beta})^{-1}$ (Section 3,
eq. `\label{eq:info-inverse-linear}`). -/
theorem designInfoMatrix_inv {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    (designInfoMatrix f_ξ β)⁻¹ =
      (Real.exp (β 0) * stdDet f_ξ (β 1))⁻¹ •
        Matrix.of ![![designMoment f_ξ (β 1) 2, -designMoment f_ξ (β 1) 1],
          ![-designMoment f_ξ (β 1) 1, designMoment f_ξ (β 1) 0]] := by
  have hd : stdDet f_ξ (β 1) ≠ 0 := (stdDet_pos hf hm hξ hα).ne'
  have hexp : Real.exp (β 0) ≠ 0 := Real.exp_ne_zero _
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply, designInfoMatrix_apply_00 β hf hm hξ, designInfoMatrix_apply_01 β hf hm hξ,
      designInfoMatrix_apply_10 β hf hm hξ, designInfoMatrix_apply_11 β hf hm hξ] <;>
    norm_num <;>
    field_simp [hd, hexp] <;>
    rw [stdDet_def] <;>
    ring

/-! ### 5. Intercept Invariance (Remark 3.1) and Sensitivity Function Properties -/

/-- Remark 3.1 (`\label{remark:beta0}`): local $D$-optimality depends only on the slope $\beta_1$
and is invariant under changes of the intercept $\beta_0$. -/
theorem isLocallyDOptimalSubsampling_iff_atSlope {f_X : ℝ → ℝ} {α : ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      IsLocallyDOptimalAtSlope f_X α (β 1) f_ξ_star := by
  rw [isLocallyDOptimalSubsampling_def, isLocallyDOptimalAtSlope_def]
  refine and_congr_right fun hstar ↦ ?_
  have hd_star : 0 < stdDet f_ξ_star (β 1) := stdDet_pos hf hm hstar hα
  refine forall₂_congr fun f_ξ hξ ↦ ?_
  have hd_ξ : 0 < stdDet f_ξ (β 1) := stdDet_pos hf hm hξ hα
  rw [det_designInfoMatrix β hf hm hξ, det_designInfoMatrix β hf hm hstar,
    Real.log_mul (Real.exp_ne_zero _) hd_ξ.ne',
    Real.log_mul (Real.exp_ne_zero _) hd_star.ne',
    add_le_add_iff_left, Real.log_le_log_iff hd_ξ hd_star]

theorem isLocallyDOptimalSubsampling_iff_of_eq_snd {f_X : ℝ → ℝ} {α : ℝ}
    {β β' : Fin 2 → ℝ} (hβ : β 1 = β' 1)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      IsLocallyDOptimalSubsampling f_X α β' f_ξ_star := by
  rw [isLocallyDOptimalSubsampling_iff_atSlope β hf hm hα, hβ,
    isLocallyDOptimalSubsampling_iff_atSlope β' hf (hβ ▸ hm) hα]

theorem sensitivityQuad_pos {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (x : ℝ) :
    0 < sensitivityQuad f_ξ β₁ x := by
  have hm₀ : 0 < designMoment f_ξ β₁ 0 := designMoment_zero_pos hf hm hξ hα
  have hd : 0 < stdDet f_ξ β₁ := stdDet_pos hf hm hξ hα
  have hid : sensitivityQuad f_ξ β₁ x =
      (designMoment f_ξ β₁ 0)⁻¹ *
        ((designMoment f_ξ β₁ 0 * x - designMoment f_ξ β₁ 1) ^ 2 + stdDet f_ξ β₁) := by
    rw [sensitivityQuad_def, stdDet_def]
    field_simp [hm₀.ne']
    ring
  rw [hid]
  refine mul_pos (inv_pos.mpr hm₀) ?_
  linarith [sq_nonneg (designMoment f_ξ β₁ 0 * x - designMoment f_ξ β₁ 1)]

theorem sensitivity_pos {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (x : ℝ) :
    0 < sensitivity f_ξ β₁ x := by
  rw [sensitivity_def]
  exact mul_pos (mul_pos (inv_pos.mpr (stdDet_pos hf hm hξ hα)) (Real.exp_pos _))
    (sensitivityQuad_pos hf hm hξ hα x)

theorem sensitivity_eq_quadForm {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (x : ℝ) :
    sensitivity f_ξ (β 1) x =
      Real.exp (β 0 + β 1 * x) * (regVec x ⬝ᵥ ((designInfoMatrix f_ξ β)⁻¹ *ᵥ regVec x)) := by
  rw [sensitivity_def, sensitivityQuad_def, designInfoMatrix_inv β hf hm hξ hα, Real.exp_add]
  have hd : stdDet f_ξ (β 1) ≠ 0 := (stdDet_pos hf hm hξ hα).ne'
  have hexp : Real.exp (β 0) ≠ 0 := Real.exp_ne_zero _
  simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, regVec_zero, regVec_one, smul_eq_mul]
  field_simp [hd, hexp]
  ring

/-- Relationship between the Appendix A trace expression `traceSensitivity` (which carries a
factor of $\alpha$) and the Section 3 sensitivity function `sensitivity` (which omits $\alpha$). -/
theorem traceSensitivity_eq_mul_sensitivity {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) (x : ℝ) :
    traceSensitivity α f_ξ β x = α * sensitivity f_ξ (β 1) x := by
  rw [traceSensitivity_def, pointDesign_def,
    integral_smul_measure _ (ENNReal.ofReal α), integral_dirac,
    ENNReal.toReal_ofReal hα.le, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    sensitivity_eq_quadForm β hf hm hξ hα x, elemInfo_def, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, poissonMean_eq, ProbabilityTheory.trace_mul_elemInfoMatrix, dotProduct_comm]

/-- Counterexample witness for Erratum 1: for any $\alpha \in (0, 1)$, the Appendix A formula
`traceSensitivity` differs from the Section 3 formula `sensitivity` at every $x \in \mathbb{R}$. -/
theorem traceSensitivity_ne_sensitivity_of_lt_one {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    traceSensitivity α f_ξ β x ≠ sensitivity f_ξ (β 1) x := by
  rw [traceSensitivity_eq_mul_sensitivity β hf hm hξ hα0 x]
  have hψ : 0 < sensitivity f_ξ (β 1) x := sensitivity_pos hf hm hξ hα0 x
  nlinarith

/-! ### 6. Directional Derivative of the $D$-Criterion -/

theorem designInfoMatrix_convex_comb {f_X : ℝ → ℝ} {α : ℝ} {f_ξ f_η : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hη : IsSubsamplingDesign f_X α f_η)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    designInfoMatrix (fun x : ℝ ↦ (1 - t) * f_ξ x + t * f_η x) β =
      (1 - t) • designInfoMatrix f_ξ β + t • designInfoMatrix f_η β := by
  have hcomb : IsSubsamplingDesign f_X α (fun x : ℝ ↦ (1 - t) * f_ξ x + t * f_η x) :=
    hξ.convex hf hη ht0 ht1
  have hmom (k : ℕ) (hk : k ≤ 2) :
      designMoment (fun x : ℝ ↦ (1 - t) * f_ξ x + t * f_η x) (β 1) k =
        (1 - t) * designMoment f_ξ (β 1) k + t * designMoment f_η (β 1) k := by
    rw [designMoment_def, designMoment_def, designMoment_def]
    have h1 := (hξ.integrable_pow_mul hf hm hk).const_mul (1 - t)
    have h2 := (hη.integrable_pow_mul hf hm hk).const_mul t
    have heq : (fun x : ℝ ↦ x ^ k * Real.exp (β 1 * x) * ((1 - t) * f_ξ x + t * f_η x)) =
        fun x : ℝ ↦ (1 - t) * (x ^ k * Real.exp (β 1 * x) * f_ξ x) +
          t * (x ^ k * Real.exp (β 1 * x) * f_η x) := by
      ext x; ring
    rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul]
  ext i j
  fin_cases i <;> fin_cases j
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      designInfoMatrix_apply_00 β hf hm hcomb, designInfoMatrix_apply_00 β hf hm hξ,
      designInfoMatrix_apply_00 β hf hm hη, hmom 0 (by decide)]
    ring
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      designInfoMatrix_apply_01 β hf hm hcomb, designInfoMatrix_apply_01 β hf hm hξ,
      designInfoMatrix_apply_01 β hf hm hη, hmom 1 (by decide)]
    ring
  · dsimp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      designInfoMatrix_apply_10 β hf hm hcomb, designInfoMatrix_apply_10 β hf hm hξ,
      designInfoMatrix_apply_10 β hf hm hη, hmom 1 (by decide)]
    ring
  · dsimp only [Fin.mk_one, Fin.isValue]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      designInfoMatrix_apply_11 β hf hm hcomb, designInfoMatrix_apply_11 β hf hm hξ,
      designInfoMatrix_apply_11 β hf hm hη, hmom 2 (by decide)]
    ring

theorem hasDerivAt_log_det_designInfoMatrix_segment {f_X : ℝ → ℝ} {α : ℝ} {f_ξ f_η : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log ((1 - t) • designInfoMatrix f_ξ β + t • designInfoMatrix f_η β).det)
      (directionalDerivD f_ξ f_η β) 0 := by
  have hpd := designInfoMatrix_posDef β hf hm hξ hα
  have hderiv := Matrix.hasDerivAt_log_det_segment hpd (designInfoMatrix f_η β)
  have htr :
      ((designInfoMatrix f_ξ β)⁻¹ * (designInfoMatrix f_η β - designInfoMatrix f_ξ β)).trace =
        directionalDerivD f_ξ f_η β := by
    rw [Matrix.mul_sub, Matrix.trace_sub,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'),
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, directionalDerivD_def]
  rwa [htr] at hderiv

/-- Integral representation of the directional derivative
$\Psi(\xi, \eta, \boldsymbol{\beta}) = \int \psi(x, \xi, \beta_1) f_\eta(x) \, dx - 2$. -/
theorem directionalDerivD_eq_integral {f_X : ℝ → ℝ} {α : ℝ} {f_ξ f_η : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hη : IsSubsamplingDesign f_X α f_η)
    (hα : 0 < α) :
    directionalDerivD f_ξ f_η β = (∫ x : ℝ, sensitivity f_ξ (β 1) x * f_η x) - 2 := by
  have hi₀ := hη.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁ := hη.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂ := hη.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  let c := (stdDet f_ξ (β 1))⁻¹
  let m₀ := designMoment f_ξ (β 1) 0
  let m₁ := designMoment f_ξ (β 1) 1
  let m₂ := designMoment f_ξ (β 1) 2
  have hint1 : Integrable (fun x : ℝ ↦
      (c * m₀) * (x ^ 2 * Real.exp (β 1 * x) * f_η x) -
        (2 * c * m₁) * (x ^ 1 * Real.exp (β 1 * x) * f_η x)) :=
    (hi₂.const_mul (c * m₀)).sub (hi₁.const_mul (2 * c * m₁))
  have hint2 : Integrable (fun x : ℝ ↦
      (c * m₂) * (x ^ 0 * Real.exp (β 1 * x) * f_η x)) :=
    hi₀.const_mul (c * m₂)
  have heq : (fun x : ℝ ↦ sensitivity f_ξ (β 1) x * f_η x) = fun x : ℝ ↦
      ((c * m₀) * (x ^ 2 * Real.exp (β 1 * x) * f_η x) -
        (2 * c * m₁) * (x ^ 1 * Real.exp (β 1 * x) * f_η x)) +
        (c * m₂) * (x ^ 0 * Real.exp (β 1 * x) * f_η x) := by
    ext x
    rw [sensitivity_def, sensitivityQuad_def]
    dsimp [c, m₀, m₁, m₂]
    ring
  have hlhs : directionalDerivD f_ξ f_η β =
      (stdDet f_ξ (β 1))⁻¹ *
        (designMoment f_ξ (β 1) 2 * designMoment f_η (β 1) 0 -
          2 * designMoment f_ξ (β 1) 1 * designMoment f_η (β 1) 1 +
          designMoment f_ξ (β 1) 0 * designMoment f_η (β 1) 2) - 2 := by
    rw [directionalDerivD_def, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, designInfoMatrix_inv β hf hm hξ hα,
      designInfoMatrix_apply_00 β hf hm hη, designInfoMatrix_apply_01 β hf hm hη,
      designInfoMatrix_apply_10 β hf hm hη, designInfoMatrix_apply_11 β hf hm hη]
    have hexp : Real.exp (β 0) ≠ 0 := Real.exp_ne_zero _
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    field_simp [hexp]
    ring
  have hrhs : ∫ x : ℝ, sensitivity f_ξ (β 1) x * f_η x =
      (stdDet f_ξ (β 1))⁻¹ *
        (designMoment f_ξ (β 1) 2 * designMoment f_η (β 1) 0 -
          2 * designMoment f_ξ (β 1) 1 * designMoment f_η (β 1) 1 +
          designMoment f_ξ (β 1) 0 * designMoment f_η (β 1) 2) := by
    rw [heq, integral_add hint1 hint2,
      integral_sub (hi₂.const_mul (c * m₀)) (hi₁.const_mul (2 * c * m₁)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← designMoment_def, ← designMoment_def, ← designMoment_def]
    dsimp [c, m₀, m₁, m₂]
    ring
  rw [hlhs, hrhs]

end Papers.arxiv_2403_18432
