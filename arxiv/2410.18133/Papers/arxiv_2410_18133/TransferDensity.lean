module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Lanoiselée, Gianni Pagnini, Agnieszka
   Wyłomańska, "Super-resolved anomalous diffusion: deciphering the joint distribution of
   anomalous exponent and diffusion coefficient", arXiv:2410.18133 (v1),
   https://arxiv.org/abs/2410.18133, DOI: https://doi.org/10.1103/y5pn-5ynd. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18133.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Transfer Function, Gaussian Copula Reduction, Conditional Law & Superstatistical Mixtures

Formalizes the copula-based transfer density `p(α̂, D̂ | α, D)`, its exact reduction to the
bivariate Gaussian / log-normal transfer density when the marginal estimators are Gaussian, the
conditional expectation relation `⟨D̂ | α̂⟩`, the `3σ` Gaussianity criterion, and superstatistical
continuous and discrete mixture representations.

## Main declarations

- `gaussianCopulaDensity`: bivariate Gaussian copula density `c(u, v, ρ)`.
- `copulaTransferAlphaY` and `copulaTransferAlphaD`: Sklar-copula joint densities in `(α̂, Ŷ)`
  and `(α̂, D̂)` coordinates.
- `bivariateGaussianTransferAlphaY` and `bivariateGaussianTransferAlphaD`: bivariate Gaussian
  and log-normal transfer densities.
- `copulaTransferAlphaY_eq_bivariateGaussian` and `copulaTransferAlphaD_eq_bivariateGaussian`:
  exact equality between the Gaussian copula transfer function with Gaussian marginals and the
  closed-form bivariate Gaussian / log-normal transfer density.
- `bivariateGaussianTransferAlphaY_eq_marginal_mul_cond` and
  `integral_bivariateGaussianTransferAlphaD_eq_logNormal`: marginal-conditional Gaussian
  factorization and log-normal marginalization of `D̂`.
- `condExpYHatGivenAlphaHat`, `condExpDHatGivenAlphaHatExact`, and
  `condExpDHatGivenAlphaHatPlugIn`: conditional expectation of `Ŷ` and `D̂` given `α̂`.
- `gaussianCriterion` and `gaussian_three_sigma_bound`: the `3σ` criterion `⟨α̂⟩ + 3 std(α̂) < 2`.
- `superstatisticalJointPDF` and `discreteMixtureJointPDF`: superstatistical continuous integral
  and discrete `m`-component mixture laws for `p(α̂, D̂)`.

## Source correspondence

- `superstatisticalJointPDF`, `discreteMixtureJointPDF`: `eq:joint_pdf_general_case`, `constant`,
  and `discrete` (`main_arXiv_Final_2col.tex`).
- `gaussianCopulaDensity`, `copulaTransferAlphaD`: `eq:joint_pdf_alpha_D_copula`, `copula11`, and
  `eq:joint_PDF_true_alpha_D`.
- `condExpYHatGivenAlphaHat`, `condExpDHatGivenAlphaHatExact`, `condExpDHatGivenAlphaHatPlugIn`:
  lines 285–295 and `eq:relation_D_alpha_exp`.
- `gaussianCriterion`, `bivariateGaussianTransferAlphaY`, `bivariateGaussianTransferAlphaD`:
  `eq:condition_gaussianity`, `eq:cond_joint_PDF_alpha_Y`, `eq:gaussian_joint_PDF_covariance_param`,
  `eq15`, and log-normal marginalization at line 370.

## Formalization Notes

- In `eq:relation_D_alpha_exp` (line 293), substituting `⟨Ŷ | α̂⟩` directly into `(1/2) exp(·)`
  yields `condExpDHatGivenAlphaHatPlugIn`, which omits the conditional log-normal variance factor
  `exp((1/2) σ_Y² (1 - ρ²))` present in the exact conditional expectation
  `condExpDHatGivenAlphaHatExact`. Both expressions and their exact ratio are formalized here;
  see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2410_18133

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

public section

/-- Standard normal quantile function `Φ⁻¹(u)` defined via `(gaussianReal 0 1).quantile u`. -/
noncomputable def stdNormalQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Unfolding lemma for `stdNormalQuantile`. -/
theorem stdNormalQuantile_def (u : ℝ) :
    stdNormalQuantile u = (gaussianReal 0 1).quantile u := by
  unfold stdNormalQuantile; rfl

/-- Standard normal quantile composed with the CDF of `𝒩(μ, v)` (`v ≠ 0`) standardizes `x` to
`(x - μ) / √v`. -/
theorem stdNormalQuantile_cdf_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    stdNormalQuantile (cdf (gaussianReal μ v) x) = (x - μ) / Real.sqrt (v : ℝ) := by
  rw [stdNormalQuantile_def, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x]
  refine Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) ?_ rfl ?_
  · intro a _ b _ hab
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab
  · exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Bivariate Gaussian copula density `c(u, v, ρ)` with correlation `ρ` and standard normal
quantiles `x = Φ⁻¹(u)`, `y = Φ⁻¹(v)`. -/
noncomputable def gaussianCopulaDensity (ρ u v : ℝ) : ℝ :=
  let x := stdNormalQuantile u
  let y := stdNormalQuantile v
  (Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))

/-- Unfolding lemma for `gaussianCopulaDensity`. -/
theorem gaussianCopulaDensity_def (ρ u v : ℝ) :
    gaussianCopulaDensity ρ u v =
      (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((ρ ^ 2 * (stdNormalQuantile u ^ 2 + stdNormalQuantile v ^ 2) -
          2 * ρ * stdNormalQuantile u * stdNormalQuantile v) / (2 * (1 - ρ ^ 2)))) := by
  unfold gaussianCopulaDensity; rfl

/-- Symmetry of the Gaussian copula density `c(u, v, ρ) = c(v, u, ρ)`. -/
theorem gaussianCopulaDensity_symm (ρ u v : ℝ) :
    gaussianCopulaDensity ρ u v = gaussianCopulaDensity ρ v u := by
  rw [gaussianCopulaDensity_def, gaussianCopulaDensity_def]
  congr 2
  ring

/-- Positivity of `gaussianCopulaDensity ρ u v` whenever `|ρ| < 1`. -/
theorem gaussianCopulaDensity_pos {ρ : ℝ} (hρ : |ρ| < 1) (u v : ℝ) :
    0 < gaussianCopulaDensity ρ u v := by
  rw [gaussianCopulaDensity_def]
  have h1 : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by
      have : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
      simpa [sq_abs] using this
    linarith
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr h1)) (Real.exp_pos _)

/-- At `ρ = 0` (independent copula), `gaussianCopulaDensity 0 u v = 1`. -/
@[simp]
theorem gaussianCopulaDensity_zero (u v : ℝ) :
    gaussianCopulaDensity 0 u v = 1 := by
  rw [gaussianCopulaDensity_def]
  simp

/-- Sklar-copula joint density in `(α̂, Ŷ)` coordinates:
`c(Q_α̂(a), Q_Ŷ(y), ρ) * q_α̂(a) * q_Ŷ(y)`. -/
noncomputable def copulaTransferAlphaY (qAlpha qY QAlpha QY : ℝ → ℝ) (ρ a y : ℝ) : ℝ :=
  gaussianCopulaDensity ρ (QAlpha a) (QY y) * qAlpha a * qY y

/-- Unfolding lemma for `copulaTransferAlphaY`. -/
theorem copulaTransferAlphaY_def (qAlpha qY QAlpha QY : ℝ → ℝ) (ρ a y : ℝ) :
    copulaTransferAlphaY qAlpha qY QAlpha QY ρ a y =
      gaussianCopulaDensity ρ (QAlpha a) (QY y) * qAlpha a * qY y := by
  unfold copulaTransferAlphaY; rfl

/-- Sklar-copula joint density in `(α̂, D̂)` coordinates via the Jacobian change of variables
`ŷ = ln(2 d)`: `c(Q_α̂(a), Q_Ŷ(ln(2 d)), ρ) * q_α̂(a) * (1 / d) * q_Ŷ(ln(2 d))`. -/
noncomputable def copulaTransferAlphaD (qAlpha qY QAlpha QY : ℝ → ℝ) (ρ a d : ℝ) : ℝ :=
  copulaTransferAlphaY qAlpha qY QAlpha QY ρ a (Real.log (2 * d)) * d⁻¹

/-- Unfolding lemma for `copulaTransferAlphaD`. -/
theorem copulaTransferAlphaD_def (qAlpha qY QAlpha QY : ℝ → ℝ) (ρ a d : ℝ) :
    copulaTransferAlphaD qAlpha qY QAlpha QY ρ a d =
      gaussianCopulaDensity ρ (QAlpha a) (QY (Real.log (2 * d))) *
        qAlpha a * qY (Real.log (2 * d)) * d⁻¹ := by
  unfold copulaTransferAlphaD copulaTransferAlphaY; rfl

/-- Bivariate Gaussian transfer density `p(α̂, Ŷ | α, D)` with means `(μ_α, μ_Y)`, standard
deviations `(σ_α, σ_Y)`, and correlation `ρ`:
`(2 π σ_α σ_Y √(1 - ρ²))⁻¹ * exp(-Q / (2 (1 - ρ²)))`. -/
noncomputable def bivariateGaussianTransferAlphaY
    (μAlpha μY σAlpha σY ρ a y : ℝ) : ℝ :=
  let za := (a - μAlpha) / σAlpha
  let zy := (y - μY) / σY
  (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-((za ^ 2 - 2 * ρ * za * zy + zy ^ 2) / (2 * (1 - ρ ^ 2))))

/-- Unfolding lemma for `bivariateGaussianTransferAlphaY`. -/
theorem bivariateGaussianTransferAlphaY_def (μAlpha μY σAlpha σY ρ a y : ℝ) :
    bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a y =
      (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((((a - μAlpha) / σAlpha) ^ 2 -
          2 * ρ * ((a - μAlpha) / σAlpha) * ((y - μY) / σY) +
          ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  unfold bivariateGaussianTransferAlphaY; rfl

/-- Bivariate Gaussian-log-normal transfer density `p(α̂, D̂ | α, D)` obtained from
`bivariateGaussianTransferAlphaY` under `ŷ = ln(2 d)`. -/
noncomputable def bivariateGaussianTransferAlphaD
    (μAlpha μY σAlpha σY ρ a d : ℝ) : ℝ :=
  bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a (Real.log (2 * d)) * d⁻¹

/-- Unfolding lemma for `bivariateGaussianTransferAlphaD`. -/
theorem bivariateGaussianTransferAlphaD_def (μAlpha μY σAlpha σY ρ a d : ℝ) :
    bivariateGaussianTransferAlphaD μAlpha μY σAlpha σY ρ a d =
      bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a (Real.log (2 * d)) * d⁻¹ := by
  unfold bivariateGaussianTransferAlphaD; rfl

/-- Exact reduction of the Gaussian-copula transfer density `p(α̂, Ŷ | α, D)` with Gaussian
marginals `𝒩(μ_α, σ_α²)` and `𝒩(μ_Y, σ_Y²)` (`0 < σ_α`, `0 < σ_Y`, `|ρ| < 1`) to the closed-form
bivariate Gaussian PDF. -/
theorem copulaTransferAlphaY_eq_bivariateGaussian
    {μAlpha μY σAlpha σY ρ : ℝ} (hσA : 0 < σAlpha) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (a y : ℝ) :
    let vA : ℝ≥0 := ⟨σAlpha ^ 2, sq_nonneg σAlpha⟩
    let vY : ℝ≥0 := ⟨σY ^ 2, sq_nonneg σY⟩
    copulaTransferAlphaY
      (gaussianPDFReal μAlpha vA) (gaussianPDFReal μY vY)
      (cdf (gaussianReal μAlpha vA)) (cdf (gaussianReal μY vY)) ρ a y =
    bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a y := by
  intro vA vY
  have hvA : vA ≠ 0 := by
    intro h
    have : σAlpha ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hvY : vY ≠ 0 := by
    intro h
    have : σY ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hsqrtA : Real.sqrt (vA : ℝ) = σAlpha := Real.sqrt_sq hσA.le
  have hsqrtY : Real.sqrt (vY : ℝ) = σY := Real.sqrt_sq hσY.le
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
    rw [sq_abs] at this
    linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [copulaTransferAlphaY_def, gaussianCopulaDensity_def,
    stdNormalQuantile_cdf_gaussianReal μAlpha hvA a,
    stdNormalQuantile_cdf_gaussianReal μY hvY y,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μAlpha vA a,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μY vY y,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    bivariateGaussianTransferAlphaY_def, hsqrtA, hsqrtY]
  set za := (a - μAlpha) / σAlpha
  set zy := (y - μY) / σY
  have hexp :
      Real.exp (-((ρ ^ 2 * (za ^ 2 + zy ^ 2) - 2 * ρ * za * zy) / (2 * (1 - ρ ^ 2)))) *
        Real.exp (-(za ^ 2 / 2)) * Real.exp (-(zy ^ 2 / 2)) =
      Real.exp (-((za ^ 2 - 2 * ρ * za * zy + zy ^ 2) / (2 * (1 - ρ ^ 2)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [h1ρ.ne']
    ring
  have hpref :
      (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ / σAlpha) *
        ((Real.sqrt (2 * Real.pi))⁻¹ / σY) =
      (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt h2pi.le
    calc (Real.sqrt (1 - ρ ^ 2))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ / σAlpha) *
          ((Real.sqrt (2 * Real.pi))⁻¹ / σY)
        = ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
          field_simp [hσA.ne', hσY.ne', (Real.sqrt_pos.mpr h1ρ).ne',
            (Real.sqrt_pos.mpr h2pi).ne']
      _ = (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ := by rw [hsq]
  calc (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((ρ ^ 2 * (za ^ 2 + zy ^ 2) - 2 * ρ * za * zy) / (2 * (1 - ρ ^ 2)))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(za ^ 2 / 2)) / σAlpha) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(zy ^ 2 / 2)) / σY)
      = ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          ((Real.sqrt (2 * Real.pi))⁻¹ / σAlpha) *
          ((Real.sqrt (2 * Real.pi))⁻¹ / σY)) *
        (Real.exp (-((ρ ^ 2 * (za ^ 2 + zy ^ 2) - 2 * ρ * za * zy) / (2 * (1 - ρ ^ 2)))) *
          Real.exp (-(za ^ 2 / 2)) * Real.exp (-(zy ^ 2 / 2))) := by ring
    _ = (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((za ^ 2 - 2 * ρ * za * zy + zy ^ 2) / (2 * (1 - ρ ^ 2)))) := by
        rw [hpref, hexp]

/-- Exact reduction of the Gaussian-copula transfer density `p(α̂, D̂ | α, D)` with Gaussian
marginals to the bivariate Gaussian-log-normal transfer density. -/
theorem copulaTransferAlphaD_eq_bivariateGaussian
    {μAlpha μY σAlpha σY ρ : ℝ} (hσA : 0 < σAlpha) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (a d : ℝ) :
    let vA : ℝ≥0 := ⟨σAlpha ^ 2, sq_nonneg σAlpha⟩
    let vY : ℝ≥0 := ⟨σY ^ 2, sq_nonneg σY⟩
    copulaTransferAlphaD
      (gaussianPDFReal μAlpha vA) (gaussianPDFReal μY vY)
      (cdf (gaussianReal μAlpha vA)) (cdf (gaussianReal μY vY)) ρ a d =
    bivariateGaussianTransferAlphaD μAlpha μY σAlpha σY ρ a d := by
  intro vA vY
  unfold copulaTransferAlphaD bivariateGaussianTransferAlphaD
  rw [copulaTransferAlphaY_eq_bivariateGaussian hσA hσY hρ a (Real.log (2 * d))]

/-- Exact factorization of `bivariateGaussianTransferAlphaY` into the marginal Gaussian PDF of
`α̂` and the conditional Gaussian PDF of `Ŷ | α̂`. -/
theorem bivariateGaussianTransferAlphaY_eq_marginal_mul_cond
    {μAlpha μY σAlpha σY ρ : ℝ} (hσA : 0 < σAlpha) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (a y : ℝ) :
    let vA : ℝ≥0 := ⟨σAlpha ^ 2, sq_nonneg σAlpha⟩
    let vCond : ℝ≥0 := ⟨(σY * Real.sqrt (1 - ρ ^ 2)) ^ 2, sq_nonneg _⟩
    let condMean := μY + (ρ * σY / σAlpha) * (a - μAlpha)
    bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a y =
      gaussianPDFReal μAlpha vA a * gaussianPDFReal condMean vCond y := by
  intro vA vCond condMean
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
    rw [sq_abs] at this
    linarith
  have hσCond : 0 < σY * Real.sqrt (1 - ρ ^ 2) := mul_pos hσY (Real.sqrt_pos.mpr h1ρ)
  have hsqrtA : Real.sqrt (vA : ℝ) = σAlpha := Real.sqrt_sq hσA.le
  have hsqrtC : Real.sqrt (vCond : ℝ) = σY * Real.sqrt (1 - ρ ^ 2) := Real.sqrt_sq hσCond.le
  rw [bivariateGaussianTransferAlphaY_def,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μAlpha vA a,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one condMean vCond y,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, hsqrtA, hsqrtC]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt h2pi.le
  have hsq1ρ : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hquad :
      -((((a - μAlpha) / σAlpha) ^ 2 -
        2 * ρ * ((a - μAlpha) / σAlpha) * ((y - μY) / σY) +
        ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2))) =
      -(((a - μAlpha) / σAlpha) ^ 2 / 2) +
        -(((y - condMean) / (σY * Real.sqrt (1 - ρ ^ 2))) ^ 2 / 2) := by
    dsimp only [condMean]
    calc -((((a - μAlpha) / σAlpha) ^ 2 -
          2 * ρ * ((a - μAlpha) / σAlpha) * ((y - μY) / σY) +
          ((y - μY) / σY) ^ 2) / (2 * (1 - ρ ^ 2)))
        = -(((a - μAlpha) / σAlpha) ^ 2 / 2) +
          -(((y - (μY + ρ * σY / σAlpha * (a - μAlpha))) ^ 2) /
            (2 * σY ^ 2 * (Real.sqrt (1 - ρ ^ 2) ^ 2))) := by
          rw [hsq1ρ]
          field_simp [hσA.ne', hσY.ne', h1ρ.ne']
          ring
      _ = -(((a - μAlpha) / σAlpha) ^ 2 / 2) +
          -(((y - (μY + ρ * σY / σAlpha * (a - μAlpha))) /
            (σY * Real.sqrt (1 - ρ ^ 2))) ^ 2 / 2) := by
          congr 2
          ring
  rw [hquad, Real.exp_add]
  have hpref :
      (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹ =
        ((Real.sqrt (2 * Real.pi))⁻¹ / σAlpha) *
          ((Real.sqrt (2 * Real.pi))⁻¹ / (σY * Real.sqrt (1 - ρ ^ 2))) := by
    calc (2 * Real.pi * σAlpha * σY * Real.sqrt (1 - ρ ^ 2))⁻¹
        = ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            σAlpha * (σY * Real.sqrt (1 - ρ ^ 2)))⁻¹ := by rw [hsq2pi]; ring
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ / σAlpha) *
            ((Real.sqrt (2 * Real.pi))⁻¹ / (σY * Real.sqrt (1 - ρ ^ 2))) := by
          field_simp [hσA.ne', hσY.ne', (Real.sqrt_pos.mpr h1ρ).ne',
            (Real.sqrt_pos.mpr h2pi).ne']
  rw [hpref]
  ring

/-- Marginalization over `α̂ ∈ ℝ` of the bivariate Gaussian-log-normal transfer density
`p(α̂, D̂ | α, D)` yields the log-normal density of `D̂` for `0 < d`. -/
theorem integral_bivariateGaussianTransferAlphaD_eq_logNormal
    {μAlpha μY σAlpha σY ρ : ℝ} (hσA : 0 < σAlpha) (hσY : 0 < σY) (hρ : |ρ| < 1)
    {d : ℝ} (hd : 0 < d) :
    let vY : ℝ≥0 := ⟨σY ^ 2, sq_nonneg σY⟩
    (∫ a : ℝ, bivariateGaussianTransferAlphaD μAlpha μY σAlpha σY ρ a d) =
      TauCeti.Probability.logNormalPDFReal (μY - Real.log 2) vY d := by
  intro vY
  have hvY : vY ≠ 0 := by
    intro h
    have : σY ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have : |ρ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hρ)
    rw [sq_abs] at this
    linarith
  have hsymm : ∀ a : ℝ,
      bivariateGaussianTransferAlphaY μAlpha μY σAlpha σY ρ a (Real.log (2 * d)) =
        bivariateGaussianTransferAlphaY μY μAlpha σY σAlpha ρ (Real.log (2 * d)) a := by
    intro a
    rw [bivariateGaussianTransferAlphaY_def, bivariateGaussianTransferAlphaY_def]
    congr 1
    · ring
    · congr 2
      ring
  have hfact : ∀ a : ℝ,
      bivariateGaussianTransferAlphaD μAlpha μY σAlpha σY ρ a d =
        (gaussianPDFReal μY vY (Real.log (2 * d)) * d⁻¹) *
          gaussianPDFReal (μAlpha + (ρ * σAlpha / σY) * (Real.log (2 * d) - μY))
            ⟨(σAlpha * Real.sqrt (1 - ρ ^ 2)) ^ 2, sq_nonneg _⟩ a := by
    intro a
    rw [bivariateGaussianTransferAlphaD_def, hsymm a,
      bivariateGaussianTransferAlphaY_eq_marginal_mul_cond hσY hσA hρ]
    dsimp only [vY]
    ring
  simp_rw [hfact, integral_const_mul]
  have hσCond : 0 < σAlpha * Real.sqrt (1 - ρ ^ 2) := mul_pos hσA (Real.sqrt_pos.mpr h1ρ)
  have hvCond : (⟨(σAlpha * Real.sqrt (1 - ρ ^ 2)) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : (σAlpha * Real.sqrt (1 - ρ ^ 2)) ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hint1 :
      (∫ a : ℝ, gaussianPDFReal (μAlpha + (ρ * σAlpha / σY) * (Real.log (2 * d) - μY))
        ⟨(σAlpha * Real.sqrt (1 - ρ ^ 2)) ^ 2, sq_nonneg _⟩ a) = 1 :=
    integral_gaussianPDFReal_eq_one _ hvCond
  rw [hint1, mul_one, TauCeti.Probability.logNormalPDFReal_of_pos hd,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μY vY (Real.log (2 * d)),
    TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsqrtY : Real.sqrt (vY : ℝ) = σY := Real.sqrt_sq hσY.le
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrtProd : Real.sqrt (2 * Real.pi * (vY : ℝ)) = Real.sqrt (2 * Real.pi) * σY := by
    rw [Real.sqrt_mul h2pi.le, hsqrtY]
  have hlog : Real.log d - (μY - Real.log 2) = Real.log (2 * d) - μY := by
    rw [Real.log_mul two_ne_zero hd.ne']
    ring
  have hvY_coe : (vY : ℝ) = σY ^ 2 := rfl
  rw [hsqrtY, hsqrtProd, hlog, hvY_coe]
  field_simp [hd.ne', hσY.ne', (Real.sqrt_pos.mpr h2pi).ne']

/-- Conditional expectation of `Ŷ` given `α̂ = a` under a jointly Gaussian distribution:
`⟨Ŷ | α̂⟩ = ⟨Ŷ⟩ + κ (α̂ - ⟨α̂⟩)` where `κ = cov(α̂, Ŷ) / var(α̂)`. -/
noncomputable def condExpYHatGivenAlphaHat (μAlpha μY covAlphaY varAlpha a : ℝ) : ℝ :=
  μY + (covAlphaY / varAlpha) * (a - μAlpha)

/-- Unfolding lemma for `condExpYHatGivenAlphaHat`. -/
theorem condExpYHatGivenAlphaHat_def (μAlpha μY covAlphaY varAlpha a : ℝ) :
    condExpYHatGivenAlphaHat μAlpha μY covAlphaY varAlpha a =
      μY + (covAlphaY / varAlpha) * (a - μAlpha) := by
  unfold condExpYHatGivenAlphaHat; rfl

/-- Exact conditional expectation `⟨D̂ | α̂ = a⟩ = E[(1/2) exp(Ŷ) | α̂ = a]` for jointly Gaussian
`(α̂, Ŷ)` with conditional variance `σ_Y² (1 - ρ²)`:
`(1 / 2) exp(κ (α̂ - ⟨α̂⟩) + ⟨Ŷ⟩ + (1 / 2) σ_Y² (1 - ρ²))`. -/
noncomputable def condExpDHatGivenAlphaHatExact
    (μAlpha μY covAlphaY varAlpha varY ρ a : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.exp ((covAlphaY / varAlpha) * (a - μAlpha) + μY + (1 / 2 : ℝ) * varY * (1 - ρ ^ 2))

/-- Unfolding lemma for `condExpDHatGivenAlphaHatExact`. -/
theorem condExpDHatGivenAlphaHatExact_def
    (μAlpha μY covAlphaY varAlpha varY ρ a : ℝ) :
    condExpDHatGivenAlphaHatExact μAlpha μY covAlphaY varAlpha varY ρ a =
      (1 / 2 : ℝ) *
        Real.exp ((covAlphaY / varAlpha) * (a - μAlpha) + μY +
          (1 / 2 : ℝ) * varY * (1 - ρ ^ 2)) := by
  unfold condExpDHatGivenAlphaHatExact; rfl

/-- Plug-in exponential approximation `(1 / 2) exp(κ (α̂ - ⟨α̂⟩) + ⟨Ŷ⟩)` from
`eq:relation_D_alpha_exp` obtained by evaluating `(1 / 2) exp(·)` at `⟨Ŷ | α̂⟩`. -/
noncomputable def condExpDHatGivenAlphaHatPlugIn
    (μAlpha μY covAlphaY varAlpha a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp ((covAlphaY / varAlpha) * (a - μAlpha) + μY)

/-- Unfolding lemma for `condExpDHatGivenAlphaHatPlugIn`. -/
theorem condExpDHatGivenAlphaHatPlugIn_def
    (μAlpha μY covAlphaY varAlpha a : ℝ) :
    condExpDHatGivenAlphaHatPlugIn μAlpha μY covAlphaY varAlpha a =
      (1 / 2 : ℝ) * Real.exp ((covAlphaY / varAlpha) * (a - μAlpha) + μY) := by
  unfold condExpDHatGivenAlphaHatPlugIn; rfl

/-- Exact relation between `condExpDHatGivenAlphaHatExact` and `condExpDHatGivenAlphaHatPlugIn`:
they differ by the conditional log-normal factor `exp((1 / 2) var(Ŷ) (1 - ρ²))`. -/
theorem condExpDHatGivenAlphaHatExact_eq_plugIn_mul
    (μAlpha μY covAlphaY varAlpha varY ρ a : ℝ) :
    condExpDHatGivenAlphaHatExact μAlpha μY covAlphaY varAlpha varY ρ a =
      condExpDHatGivenAlphaHatPlugIn μAlpha μY covAlphaY varAlpha a *
        Real.exp ((1 / 2 : ℝ) * varY * (1 - ρ ^ 2)) := by
  rw [condExpDHatGivenAlphaHatExact_def, condExpDHatGivenAlphaHatPlugIn_def]
  have h : (covAlphaY / varAlpha) * (a - μAlpha) + μY + (1 / 2 : ℝ) * varY * (1 - ρ ^ 2) =
      ((covAlphaY / varAlpha) * (a - μAlpha) + μY) + (1 / 2 : ℝ) * varY * (1 - ρ ^ 2) := by ring
  rw [h, Real.exp_add]
  ring

/-- Counterexample showing that for non-degenerate conditional variance (`var(Ŷ) = 1`, `ρ = 0`,
`μ_α = μ_Y = 0`, `α̂ = 0`), the plug-in formula `(1 / 2) exp(⟨Ŷ | α̂⟩) = 1 / 2` differs from the
exact conditional Gaussian expectation `(1 / 2) exp(1 / 2)`. -/
theorem condExpDHatGivenAlphaHat_plugIn_ne_exact_example :
    condExpDHatGivenAlphaHatPlugIn 0 0 0 1 0 ≠
      condExpDHatGivenAlphaHatExact 0 0 0 1 1 0 0 := by
  rw [condExpDHatGivenAlphaHatPlugIn_def, condExpDHatGivenAlphaHatExact_def]
  simp only [zero_div, mul_zero, zero_add, sq, sub_zero, Real.exp_zero]
  intro h
  have hexp : Real.exp (1 / 2 : ℝ) = 1 := by linarith
  have hgt : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- The `3σ` Gaussianity criterion `⟨α̂⟩ + 3 std(α̂) < 2` ensuring that the upper ballistic
boundary `α̂ ≤ 2` is at least three standard deviations above the mean. -/
def gaussianCriterion (μAlpha stdAlpha : ℝ) : Prop :=
  μAlpha + 3 * stdAlpha < 2

/-- Unfolding lemma for `gaussianCriterion`. -/
theorem gaussianCriterion_iff (μAlpha stdAlpha : ℝ) :
    gaussianCriterion μAlpha stdAlpha ↔ μAlpha + 3 * stdAlpha < 2 := by
  unfold gaussianCriterion; rfl

/-- Under `gaussianCriterion μAlpha stdAlpha` (`0 < stdAlpha`), any Gaussian random variable `X`
with law `𝒩(μAlpha, stdAlpha²)` exceeds the physical bound `2` with probability at most
`Φ(-3) = cdf (gaussianReal 0 1) (-3)`. -/
theorem gaussian_three_sigma_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μAlpha stdAlpha : ℝ} (hσ : 0 < stdAlpha)
    (hcrit : gaussianCriterion μAlpha stdAlpha)
    (hX : HasLaw X (gaussianReal μAlpha ⟨stdAlpha ^ 2, sq_nonneg stdAlpha⟩) P) :
    P.real {ω | 2 < X ω} ≤ cdf (gaussianReal 0 1) (-3) := by
  have hv : (⟨stdAlpha ^ 2, sq_nonneg stdAlpha⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : stdAlpha ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hpre : P.real {ω | 2 < X ω} =
      (gaussianReal μAlpha ⟨stdAlpha ^ 2, sq_nonneg stdAlpha⟩).real (Ioi 2) := by
    rw [← hX.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
    rfl
  rw [hpre, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μAlpha hv 2]
  change (cdf (gaussianReal 0 1) ((μAlpha - 2) / Real.sqrt (stdAlpha ^ 2)) : ℝ) ≤
    (cdf (gaussianReal 0 1) (-3) : ℝ)
  rw [Real.sqrt_sq hσ.le]
  refine monotone_cdf (gaussianReal 0 1) ?_
  rw [gaussianCriterion_iff] at hcrit
  rw [div_le_iff₀ hσ]
  linarith

/-- Superstatistical continuous integral representation of the unconditional joint PDF
`p(α̂, D̂) = ∫_0^2 dα ∫_0^∞ dD p(α̂, D̂ | α, D) p(α, D)`. -/
noncomputable def superstatisticalJointPDF
    (transfer : ℝ → ℝ → ℝ → ℝ → ℝ) (prior : ℝ → ℝ → ℝ) (aHat dHatVal : ℝ) : ℝ :=
  ∫ a in Ioo (0 : ℝ) 2, ∫ d in Ioi (0 : ℝ), transfer aHat dHatVal a d * prior a d

/-- Unfolding lemma for `superstatisticalJointPDF`. -/
theorem superstatisticalJointPDF_def
    (transfer : ℝ → ℝ → ℝ → ℝ → ℝ) (prior : ℝ → ℝ → ℝ) (aHat dHatVal : ℝ) :
    superstatisticalJointPDF transfer prior aHat dHatVal =
      ∫ a in Ioo (0 : ℝ) 2, ∫ d in Ioi (0 : ℝ), transfer aHat dHatVal a d * prior a d := by
  unfold superstatisticalJointPDF; rfl

/-- Discrete `m`-component superstatistical mixture `p(α̂, D̂) = ∑_{k=1}^m c_k p(α̂, D̂ | α_k, D_k)`
corresponding to `p(α, D) = ∑_{k=1}^m c_k δ(α - α_k) δ(D - D_k)`. -/
noncomputable def discreteMixtureJointPDF {m : ℕ}
    (transfer : ℝ → ℝ → ℝ → ℝ → ℝ) (c α d : Fin m → ℝ) (aHat dHatVal : ℝ) : ℝ :=
  ∑ k : Fin m, c k * transfer aHat dHatVal (α k) (d k)

/-- Unfolding lemma for `discreteMixtureJointPDF`. -/
theorem discreteMixtureJointPDF_def {m : ℕ}
    (transfer : ℝ → ℝ → ℝ → ℝ → ℝ) (c α d : Fin m → ℝ) (aHat dHatVal : ℝ) :
    discreteMixtureJointPDF transfer c α d aHat dHatVal =
      ∑ k : Fin m, c k * transfer aHat dHatVal (α k) (d k) := by
  unfold discreteMixtureJointPDF; rfl

/-- Single-component Dirac specialization (`m = 1`, `c_0 = 1`):
`p(α̂, D̂) = p(α̂, D̂ | α_0, D_0)`. -/
@[simp]
theorem discreteMixtureJointPDF_one
    (transfer : ℝ → ℝ → ℝ → ℝ → ℝ) (α₀ d₀ aHat dHatVal : ℝ) :
    discreteMixtureJointPDF (m := 1) transfer (fun _ ↦ 1) (fun _ ↦ α₀) (fun _ ↦ d₀)
      aHat dHatVal =
    transfer aHat dHatVal α₀ d₀ := by
  rw [discreteMixtureJointPDF_def]
  simp

/-- Nonnegativity of `discreteMixtureJointPDF` when weights and transfer densities are
nonnegative. -/
theorem discreteMixtureJointPDF_nonneg {m : ℕ}
    {transfer : ℝ → ℝ → ℝ → ℝ → ℝ} {c α d : Fin m → ℝ} {aHat dHatVal : ℝ}
    (hc : ∀ k, 0 ≤ c k) (ht : ∀ k, 0 ≤ transfer aHat dHatVal (α k) (d k)) :
    0 ≤ discreteMixtureJointPDF transfer c α d aHat dHatVal := by
  rw [discreteMixtureJointPDF_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (ht k)

end

end Papers.arxiv_2410_18133
