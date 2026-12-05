module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli,
   Christopher S. A. Lauria, "A Novel Theoretical Framework for Exponential Smoothing",
   arXiv:2403.04345 (v1), https://arxiv.org/abs/2403.04345. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.ExponentialSmoothing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Smoothing as Stochastic Gradient Ascent

This module formalizes Sections 1 and 2 of Enrico Bernardi, Alberto Lanconelli, and
Christopher S. A. Lauria, *"A Novel Theoretical Framework for Exponential Smoothing"*
(`arXiv:2403.04345v1`), casting Simple Exponential Smoothing (SES) as a time-varying stochastic
gradient ascent algorithm for Gaussian and log-concave maximum likelihood objectives, as well as a
time-varying stochastic gradient descent scheme for quadratic M-estimation costs.

## Main declarations

- `Papers.arxiv_2403_04345.sesRecursion`, `Papers.arxiv_2403_04345.sesDelayed`: standard and
  $1$-indexed delayed Simple Exponential Smoothing recursions, bridged to
  `ProbabilityTheory.sesFilter` and `ProbabilityTheory.sesSeqFromOne` via
  `sesRecursion_eq_sesFilter`, `sesRecursion_eq_sum`, and `sesDelayed_eq_sesRecursion`.
- `Papers.arxiv_2403_04345.gaussianLogLik`, `Papers.arxiv_2403_04345.hasDerivAt_gaussianLogLik`,
  `Papers.arxiv_2403_04345.sesDelayed_eq_stochasticGradientAscent`: pointwise Gaussian
  log-likelihood, its derivative $(x - m) / \sigma^2$, and equivalence of the SES update with a
  stochastic gradient ascent step of learning rate $\tilde{\alpha} = \alpha \gamma(0)$.
- `Papers.arxiv_2403_04345.timeVaryingGaussianObj`,
  `Papers.arxiv_2403_04345.timeVaryingGaussianObj_eq`,
  `Papers.arxiv_2403_04345.timeVaryingGaussianObj_le`,
  `Papers.arxiv_2403_04345.timeVaryingGaussianObj_eq_iff`,
  `Papers.arxiv_2403_04345.hasDerivAt_timeVaryingGaussianObj`,
  `Papers.arxiv_2403_04345.timeVaryingGaussian_gradientAscent_step`: expected Gaussian
  log-likelihood objective $f(t, m) = \mathbb{E}[\ell(X_t; m, \gamma(0))]$, its unique global
  maximum at $m = m_t^* = \mathbb{E}[X_t]$, and its deterministic gradient ascent step.
- `Papers.arxiv_2403_04345.timeVaryingGaussianObj_const_trend`,
  `Papers.arxiv_2403_04345.sum_gaussianLogLik_le_sampleMean`,
  `Papers.arxiv_2403_04345.sum_gaussianLogLik_eq_iff_sampleMean`: time-invariance under a
  constant trend $m_t^* \equiv m^*$ and unique maximization of the finite-sample Gaussian
  log-likelihood by the arithmetic mean $\frac{1}{N} \sum_{j = 1}^N X_j$.
- `Papers.arxiv_2403_04345.nonGaussian_logLik_grad_mvt`: Mean Value Theorem representation of the
  non-Gaussian log-likelihood gradient $\frac{d}{dm} \ln p(x - m)$ for strongly log-concave
  $C^2$ densities with $L$-Lipschitz score.
- `Papers.arxiv_2403_04345.quadraticCostObj`, `Papers.arxiv_2403_04345.quadraticCostObj_eq`,
  `Papers.arxiv_2403_04345.quadraticCostObj_ge`,
  `Papers.arxiv_2403_04345.quadraticCostObj_eq_iff`,
  `Papers.arxiv_2403_04345.hasDerivAt_quadraticCostObj`,
  `Papers.arxiv_2403_04345.ses_eq_quadraticCost_sgd`: time-varying quadratic cost objective
  $\frac{1}{2} \mathbb{E}[(m - X_t)^2]$, its unique minimum at $m_t^* = \mathbb{E}[X_t]$, and
  equivalence of SES with stochastic gradient descent.

## Source correspondence

Corresponds to Sections 1–2 of `arXiv:2403.04345v1` (`Smoothing_arxiv.tex`):

- Section 1, Equation `\label{ses}`: `sesRecursion`, `sesRecursion_eq_sesFilter`,
  `sesRecursion_eq_sum`.
- Section 2, Equation `\label{SES intro*}`: `sesDelayed`, `sesDelayed_one`,
  `sesDelayed_succ_of_pos`, `sesDelayed_eq_sesRecursion`.
- Equation `\label{SES intro***}`: `gaussianLogLik`, `gaussianLogLik_eq`,
  `hasDerivAt_gaussianLogLik`, `sesDelayed_eq_stochasticGradientAscent`.
- Equations `\label{gdf}` and `\label{tvop}`: `timeVaryingGaussianObj`,
  `timeVaryingGaussianObj_eq`, `timeVaryingGaussianObj_le`, `timeVaryingGaussianObj_eq_iff`,
  `hasDerivAt_timeVaryingGaussianObj`, `timeVaryingGaussian_gradientAscent_step`.
- Remark 2.1: `timeVaryingGaussianObj_const_trend`, `sum_gaussianLogLik_le_sampleMean`,
  `sum_gaussianLogLik_eq_iff_sampleMean`.
- Remark 2.2: `nonGaussian_logLik_grad_mvt`.
- Remark 2.3: `quadraticCostObj`, `quadraticCostObj_eq`, `quadraticCostObj_ge`,
  `quadraticCostObj_eq_iff`, `hasDerivAt_quadraticCostObj`, `ses_eq_quadraticCost_sgd`.

## Formalization Notes

None. Routine standing hypotheses from the exposition—strict positivity of the noise variance
$\gamma(0) > 0$ in the Gaussian log-likelihood and nonemptiness $N \ge 1$ of the observation window
for the sample mean—are stated explicitly.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2403_04345

/-! ### Standard and delayed Simple Exponential Smoothing recursions -/

section Recursions

/-- Standard Simple Exponential Smoothing recursion $S_0 = s_0$ and
$S_{t + 1} = S_t + \alpha (X_{t + 1} - S_t)$ for $t \in \mathbb{N}$. -/
def sesRecursion (α s₀ : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => s₀
  | t + 1 => sesRecursion α s₀ X t + α * (X (t + 1) - sesRecursion α s₀ X t)

/-- Definitional characterization of `sesRecursion`. -/
lemma sesRecursion_def (α s₀ : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    sesRecursion α s₀ X t = match t with
      | 0 => s₀
      | k + 1 => sesRecursion α s₀ X k + α * (X (k + 1) - sesRecursion α s₀ X k) := by
  cases t <;> rfl

/-- Initial condition `sesRecursion α s₀ X 0 = s₀`. -/
@[simp, grind =]
lemma sesRecursion_zero (α s₀ : ℝ) (X : ℕ → ℝ) :
    sesRecursion α s₀ X 0 = s₀ := rfl

/-- One-step error-correction recursion for `sesRecursion`. -/
@[simp, grind =]
lemma sesRecursion_succ (α s₀ : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    sesRecursion α s₀ X (t + 1) =
      sesRecursion α s₀ X t + α * (X (t + 1) - sesRecursion α s₀ X t) := rfl

/-- Identification of `sesRecursion α s₀ X` with `ProbabilityTheory.sesFilter` driven by the
shifted observation sequence $k \mapsto X_{k + 1}$. -/
theorem sesRecursion_eq_sesFilter (α s₀ : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    sesRecursion α s₀ X t = ProbabilityTheory.sesFilter α s₀ (fun k ↦ X (k + 1)) t := by
  induction t with
  | zero => rw [sesRecursion_zero, ProbabilityTheory.sesFilter_zero]
  | succ t ih =>
    rw [sesRecursion_succ, ProbabilityTheory.sesFilter_succ, ih]
    ring

/-- Closed-form geometric convolution representation of `sesRecursion`:
$S_t = (1 - \alpha)^t s_0 + \alpha \sum_{j = 0}^{t - 1} (1 - \alpha)^{t - 1 - j} X_{j + 1}$. -/
theorem sesRecursion_eq_sum (α s₀ : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    sesRecursion α s₀ X t =
      (1 - α) ^ t * s₀ + α * ∑ j ∈ Finset.range t, (1 - α) ^ (t - 1 - j) * X (j + 1) := by
  rw [sesRecursion_eq_sesFilter, ProbabilityTheory.sesFilter_eq_sum]

/-- Delayed $1$-indexed Simple Exponential Smoothing sequence $\hat{m}_{t + 1} = S_t$ initialized
at $\hat{m}_1 = X_1$, defined via `ProbabilityTheory.sesSeqFromOne`. -/
def sesDelayed (α : ℝ) (X : ℕ → ℝ) : ℕ → ℝ :=
  ProbabilityTheory.sesSeqFromOne α X

/-- Definitional characterization of `sesDelayed`. -/
lemma sesDelayed_def (α : ℝ) (X : ℕ → ℝ) (t : ℕ) :
    sesDelayed α X t = ProbabilityTheory.sesSeqFromOne α X t := rfl

/-- Initial condition $\hat{m}_1 = X_1$ for `sesDelayed`. -/
@[simp, grind =]
lemma sesDelayed_one (α : ℝ) (X : ℕ → ℝ) :
    sesDelayed α X 1 = X 1 := by
  rw [sesDelayed_def, ProbabilityTheory.sesSeqFromOne_one]

/-- One-step recursion $\hat{m}_{t + 1} = (1 - \alpha) \hat{m}_t + \alpha X_t$ for `sesDelayed`
at all positive times $t \ge 1$. -/
lemma sesDelayed_succ_of_pos (α : ℝ) (X : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesDelayed α X (t + 1) = (1 - α) * sesDelayed α X t + α * X t := by
  rw [sesDelayed_def, sesDelayed_def, ProbabilityTheory.sesSeqFromOne_succ_of_pos α X ht]

/-- Relabeling identity $\hat{m}_{t + 1} = S_t$ connecting `sesDelayed` and `sesRecursion`
initialized at $s_0 = X_1$ for all $t \ge 1$. -/
theorem sesDelayed_eq_sesRecursion (α : ℝ) (X : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesDelayed α X (t + 1) = sesRecursion α (X 1) X t := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [sesDelayed_succ_of_pos α X le_rfl, sesDelayed_one, sesRecursion_succ, sesRecursion_zero]
    ring
  | succ k hk ih =>
    rw [sesDelayed_succ_of_pos α X (by omega), ih, sesRecursion_succ]
    ring

end Recursions

/-! ### Gaussian log-likelihood and stochastic gradient ascent -/

section GaussianLogLikelihood

/-- Univariate Gaussian log-likelihood of an observation $x \in \mathbb{R}$ under mean $m \in
\mathbb{R}$ and variance $\sigma^2 > 0$:
$$\ell(x; m, \sigma^2) = \ln\!\left(\frac{1}{\sqrt{2 \pi \sigma^2}}
\exp\!\left(-\frac{(x - m)^2}{2 \sigma^2}\right)\right).$$ -/
noncomputable def gaussianLogLik (x m σSq : ℝ) : ℝ :=
  Real.log (1 / Real.sqrt (2 * Real.pi * σSq) * Real.exp (-(x - m) ^ 2 / (2 * σSq)))

/-- Definitional equality for `gaussianLogLik`. -/
lemma gaussianLogLik_def (x m σSq : ℝ) :
    gaussianLogLik x m σSq =
      Real.log (1 / Real.sqrt (2 * Real.pi * σSq) * Real.exp (-(x - m) ^ 2 / (2 * σSq))) :=
  rfl

/-- Simplified algebraic form of `gaussianLogLik` for strictly positive variance $\sigma^2 > 0$:
$$\ell(x; m, \sigma^2) = -\frac{1}{2} \ln(2 \pi \sigma^2) - \frac{(x - m)^2}{2 \sigma^2}.$$ -/
theorem gaussianLogLik_eq (x m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    gaussianLogLik x m σSq =
      -1 / 2 * Real.log (2 * Real.pi * σSq) - (x - m) ^ 2 / (2 * σSq) := by
  have hpi : 0 < 2 * Real.pi * σSq := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σSq) := Real.sqrt_pos.mpr hpi
  have h1 : 1 / Real.sqrt (2 * Real.pi * σSq) ≠ 0 := one_div_ne_zero hsqrt_pos.ne'
  have h2 : Real.exp (-(x - m) ^ 2 / (2 * σSq)) ≠ 0 := Real.exp_ne_zero _
  rw [gaussianLogLik_def, Real.log_mul h1 h2, one_div, Real.log_inv, Real.log_sqrt hpi.le,
    Real.log_exp]
  ring

/-- Derivative of $m \mapsto \ell(x; m, \sigma^2)$ for $\sigma^2 > 0$:
$$\frac{d}{dm} \ell(x; m, \sigma^2) = \frac{x - m}{\sigma^2}.$$ -/
theorem hasDerivAt_gaussianLogLik (x m : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    HasDerivAt (fun u ↦ gaussianLogLik x u σSq) ((x - m) / σSq) m := by
  have hlin : HasDerivAt (fun u ↦ x - u) (-1) m := (hasDerivAt_id m).const_sub x
  have hsq : HasDerivAt (fun u ↦ (x - u) ^ 2) ((2 : ℕ) * (x - m) ^ (2 - 1) * (-1)) m :=
    hlin.pow 2
  have hdiv : HasDerivAt (fun u ↦ (x - u) ^ 2 / (2 * σSq))
      (((2 : ℕ) * (x - m) ^ (2 - 1) * (-1)) / (2 * σSq)) m :=
    hsq.div_const (2 * σSq)
  have hsub : HasDerivAt
      (fun u ↦ -1 / 2 * Real.log (2 * Real.pi * σSq) - (x - u) ^ 2 / (2 * σSq))
      (-(((2 : ℕ) * (x - m) ^ (2 - 1) * (-1)) / (2 * σSq))) m :=
    hdiv.const_sub (-1 / 2 * Real.log (2 * Real.pi * σSq))
  have hderiv : -(((2 : ℕ) * (x - m) ^ (2 - 1) * (-1)) / (2 * σSq)) = (x - m) / σSq := by
    have hne : σSq ≠ 0 := hσ.ne'
    norm_num
    field_simp
  rw [hderiv] at hsub
  exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ gaussianLogLik_eq x u hσ)

/-- Pointwise equivalence between one step of Simple Exponential Smoothing and stochastic gradient
ascent on the Gaussian log-likelihood with rescaled learning rate $\tilde{\alpha} = \alpha
\gamma(0)$ for $\gamma(0) > 0$:
$$\hat{m} + (\alpha \gamma(0)) \frac{d}{dm}\ell(x; m, \gamma(0))\Big|_{m = \hat{m}} =
(1 - \alpha)\hat{m} + \alpha x.$$ -/
theorem sesDelayed_eq_stochasticGradientAscent (α x mhat : ℝ) {γ0 : ℝ} (hγ : 0 < γ0) :
    mhat + (α * γ0) * deriv (fun m ↦ gaussianLogLik x m γ0) mhat =
      (1 - α) * mhat + α * x := by
  rw [(hasDerivAt_gaussianLogLik x mhat hγ).deriv]
  have hne : γ0 ≠ 0 := hγ.ne'
  field_simp
  ring

/-- Sample-path identification of the delayed SES update $\hat{m}_{t + 1}$ with stochastic gradient
ascent on the time-$t$ Gaussian log-likelihood for all $t \ge 1$. -/
theorem sesDelayed_succ_eq_stochasticGradientAscent (α : ℝ) (X : ℕ → ℝ) {γ0 : ℝ} (hγ : 0 < γ0)
    {t : ℕ} (ht : 1 ≤ t) :
    sesDelayed α X (t + 1) =
      sesDelayed α X t +
        (α * γ0) * deriv (fun m ↦ gaussianLogLik (X t) m γ0) (sesDelayed α X t) := by
  rw [sesDelayed_succ_of_pos α X ht, (sesDelayed_eq_stochasticGradientAscent α (X t)
    (sesDelayed α X t) hγ).symm]

end GaussianLogLikelihood

/-! ### Time-varying expected Gaussian log-likelihood objective -/

section TimeVaryingObjective

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Time-varying expected Gaussian log-likelihood objective function:
$$f(t, m) = \mathbb{E}\!\left[\ln\!\left(\frac{1}{\sqrt{2 \pi \gamma(0)}}
\exp\!\left(-\frac{(X_t - m)^2}{2 \gamma(0)}\right)\right)\right].$$ -/
noncomputable def timeVaryingGaussianObj (X : ℕ → Ω → ℝ) (γ0 : ℝ) (μ : Measure Ω) (t : ℕ)
    (m : ℝ) : ℝ :=
  ∫ ω, gaussianLogLik (X t ω) m γ0 ∂μ

/-- Definitional equality for `timeVaryingGaussianObj`. -/
lemma timeVaryingGaussianObj_def (X : ℕ → Ω → ℝ) (γ0 : ℝ) (μ : Measure Ω) (t : ℕ) (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m = ∫ ω, gaussianLogLik (X t ω) m γ0 ∂μ :=
  rfl

private lemma integrable_sub_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hMem : MemLp Y 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ (Y ω - c) ^ 2) μ := by
  have hsub : MemLp (fun ω ↦ Y ω - c) 2 μ := hMem.sub (memLp_const c)
  exact hsub.integrable_sq

private lemma integral_sub_sq_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hMem : MemLp Y 2 μ) (hMean : ∫ ω, Y ω ∂μ = 0) (c : ℝ) :
    ∫ ω, (Y ω - c) ^ 2 ∂μ = (∫ ω, (Y ω) ^ 2 ∂μ) + c ^ 2 := by
  have h1 : Integrable (fun ω ↦ (Y ω) ^ 2) μ := hMem.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * c * Y ω) μ := (hMem.integrable one_le_two).const_mul (2 * c)
  have h3 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const (c ^ 2)
  calc ∫ ω, (Y ω - c) ^ 2 ∂μ
      = ∫ ω, ((Y ω) ^ 2 - 2 * c * Y ω + c ^ 2) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    _ = (∫ ω, ((Y ω) ^ 2 - 2 * c * Y ω) ∂μ) + ∫ _ : Ω, c ^ 2 ∂μ :=
        integral_add (h1.sub h2) h3
    _ = (∫ ω, (Y ω) ^ 2 ∂μ) - (∫ ω, 2 * c * Y ω ∂μ) + c ^ 2 := by
        rw [integral_sub h1 h2, integral_const, probReal_univ, one_smul]
    _ = (∫ ω, (Y ω) ^ 2 ∂μ) + c ^ 2 := by
        rw [integral_const_mul, hMean, mul_zero, sub_zero]

private lemma timeVaryingGaussianObj_eq_integral_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m =
      -1 / 2 * Real.log (2 * Real.pi * γ0) -
        ((∫ ω, (X t ω - mStar) ^ 2 ∂μ) + (m - mStar) ^ 2) / (2 * γ0) := by
  have hint_sq : Integrable (fun ω ↦ (X t ω - m) ^ 2) μ := by
    have heq : (fun ω ↦ (X t ω - m) ^ 2) = fun ω ↦ ((X t ω - mStar) - (m - mStar)) ^ 2 := by
      ext ω
      ring
    rw [heq]
    exact integrable_sub_sq hMem (m - mStar)
  have hint_div : Integrable (fun ω ↦ (X t ω - m) ^ 2 / (2 * γ0)) μ :=
    hint_sq.div_const (2 * γ0)
  have hint_const : Integrable (fun _ : Ω ↦ -1 / 2 * Real.log (2 * Real.pi * γ0)) μ :=
    integrable_const _
  have hexp : ∫ ω, (X t ω - m) ^ 2 ∂μ =
      (∫ ω, (X t ω - mStar) ^ 2 ∂μ) + (m - mStar) ^ 2 := by
    have heq : (fun ω ↦ (X t ω - m) ^ 2) = fun ω ↦ ((X t ω - mStar) - (m - mStar)) ^ 2 := by
      ext ω
      ring
    rw [heq]
    exact integral_sub_sq_eq hMem hMean (m - mStar)
  calc timeVaryingGaussianObj X γ0 μ t m
      = ∫ ω, (-1 / 2 * Real.log (2 * Real.pi * γ0) - (X t ω - m) ^ 2 / (2 * γ0)) ∂μ := by
        rw [timeVaryingGaussianObj_def]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ gaussianLogLik_eq (X t ω) m hγ)
    _ = (∫ _ : Ω, -1 / 2 * Real.log (2 * Real.pi * γ0) ∂μ) -
          ∫ ω, (X t ω - m) ^ 2 / (2 * γ0) ∂μ :=
        integral_sub hint_const hint_div
    _ = -1 / 2 * Real.log (2 * Real.pi * γ0) -
          ((∫ ω, (X t ω - mStar) ^ 2 ∂μ) + (m - mStar) ^ 2) / (2 * γ0) := by
        rw [integral_const, probReal_univ, one_smul, integral_div, hexp]

/-- Closed-form evaluation of `timeVaryingGaussianObj` when $X_t - m_t^*$ is centered,
square-integrable, and has variance $\gamma(0) > 0$:
$$f(t, m) = -\frac{1}{2} \ln(2 \pi \gamma(0)) - \frac{\gamma(0) + (m - m_t^*)^2}{2 \gamma(0)}.$$
-/
theorem timeVaryingGaussianObj_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (hVar : Var[fun ω ↦ X t ω - mStar; μ] = γ0) (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m =
      -1 / 2 * Real.log (2 * Real.pi * γ0) - (γ0 + (m - mStar) ^ 2) / (2 * γ0) := by
  have hv : ∫ ω, (X t ω - mStar) ^ 2 ∂μ = γ0 := by
    have hvar_eq := ProbabilityTheory.variance_eq_sub hMem
    rw [hMean] at hvar_eq
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hvar_eq
    exact hvar_eq.symm.trans hVar
  rw [timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean m, hv]

/-- Global optimality of the trend value $m_t^* = \mathbb{E}[X_t]$ for `timeVaryingGaussianObj`:
$f(t, m) \le f(t, m_t^*)$ for all $m \in \mathbb{R}$. -/
theorem timeVaryingGaussianObj_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m ≤ timeVaryingGaussianObj X γ0 μ t mStar := by
  rw [timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean m,
    timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean mStar, sub_self, zero_pow two_ne_zero,
    add_zero, add_div]
  have hnonneg : 0 ≤ (m - mStar) ^ 2 / (2 * γ0) :=
    div_nonneg (sq_nonneg (m - mStar)) (by linarith)
  linarith

/-- Uniqueness of the global maximizer $m_t^* = \mathbb{E}[X_t]$ of `timeVaryingGaussianObj`:
$f(t, m) = f(t, m_t^*) \iff m = m_t^*$. -/
theorem timeVaryingGaussianObj_eq_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m = timeVaryingGaussianObj X γ0 μ t mStar ↔ m = mStar := by
  rw [timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean m,
    timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean mStar]
  have h2γ : 2 * γ0 ≠ 0 := by linarith
  simp [h2γ, sub_eq_zero]

/-- Derivative of the time-varying expected Gaussian log-likelihood objective $m \mapsto f(t, m)$:
$$\frac{d}{dm} f(t, m) = \frac{m_t^* - m}{\gamma(0)}.$$ -/
theorem hasDerivAt_timeVaryingGaussianObj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    HasDerivAt (fun u ↦ timeVaryingGaussianObj X γ0 μ t u) ((mStar - m) / γ0) m := by
  let v : ℝ := ∫ ω, (X t ω - mStar) ^ 2 ∂μ
  have hlin : HasDerivAt (fun u ↦ u - mStar) 1 m := (hasDerivAt_id m).sub_const mStar
  have hsq : HasDerivAt (fun u ↦ (u - mStar) ^ 2) ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) m :=
    hlin.pow 2
  have hadd : HasDerivAt (fun u ↦ v + (u - mStar) ^ 2)
      ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) m :=
    hsq.const_add v
  have hdiv : HasDerivAt (fun u ↦ (v + (u - mStar) ^ 2) / (2 * γ0))
      (((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) / (2 * γ0)) m :=
    hadd.div_const (2 * γ0)
  have hsub : HasDerivAt
      (fun u ↦ -1 / 2 * Real.log (2 * Real.pi * γ0) - (v + (u - mStar) ^ 2) / (2 * γ0))
      (-(((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) / (2 * γ0))) m :=
    hdiv.const_sub (-1 / 2 * Real.log (2 * Real.pi * γ0))
  have hderiv : -(((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) / (2 * γ0)) = (mStar - m) / γ0 := by
    have hne : γ0 ≠ 0 := hγ.ne'
    norm_num
    field_simp
    ring
  rw [hderiv] at hsub
  exact hsub.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ timeVaryingGaussianObj_eq_integral_sq hγ hMem hMean u)

/-- Expected gradient ascent step on `timeVaryingGaussianObj` with rescaled learning rate
$\tilde{\alpha} = \alpha \gamma(0)$:
$$\hat{m} + (\alpha \gamma(0)) \frac{d}{dm} f(t, m)\Big|_{m = \hat{m}} =
(1 - \alpha) \hat{m} + \alpha m_t^*.$$ -/
theorem timeVaryingGaussian_gradientAscent_step {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (α mhat : ℝ) :
    mhat + (α * γ0) * deriv (fun m ↦ timeVaryingGaussianObj X γ0 μ t m) mhat =
      (1 - α) * mhat + α * mStar := by
  rw [(hasDerivAt_timeVaryingGaussianObj hγ hMem hMean mhat).deriv]
  have hne : γ0 ≠ 0 := hγ.ne'
  field_simp
  ring

end TimeVaryingObjective

/-! ### Constant-trend maximum likelihood and sample mean -/

section ConstantTrend

/-- When the trend $m_t^* \equiv m^*$ and innovation variance $\gamma(0) > 0$ are constant across
times $t, s \in \mathbb{N}$, the expected Gaussian log-likelihood objective $m \mapsto f(t, m)$
is independent of time: $f(t, m) = f(s, m)$. -/
theorem timeVaryingGaussianObj_const_trend {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {γ0 : ℝ} (hγ : 0 < γ0) (mStar : ℝ) (t s : ℕ)
    (hMem_t : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean_t : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (hVar_t : Var[fun ω ↦ X t ω - mStar; μ] = γ0)
    (hMem_s : MemLp (fun ω ↦ X s ω - mStar) 2 μ) (hMean_s : ∫ ω, (X s ω - mStar) ∂μ = 0)
    (hVar_s : Var[fun ω ↦ X s ω - mStar; μ] = γ0) (m : ℝ) :
    timeVaryingGaussianObj X γ0 μ t m = timeVaryingGaussianObj X γ0 μ s m := by
  rw [timeVaryingGaussianObj_eq hγ hMem_t hMean_t hVar_t m,
    timeVaryingGaussianObj_eq hγ hMem_s hMean_s hVar_s m]

private lemma sum_gaussianLogLik_sub_sampleMean (X : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {γ0 : ℝ}
    (hγ : 0 < γ0) (m : ℝ) :
    (∑ j ∈ Finset.Icc 1 N,
        gaussianLogLik (X j) ((∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ)) γ0) -
      (∑ j ∈ Finset.Icc 1 N, gaussianLogLik (X j) m γ0) =
      (N : ℝ) * ((∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ) - m) ^ 2 / (2 * γ0) := by
  set xBar : ℝ := (∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hcent : ∑ j ∈ Finset.Icc 1 N, (X j - xBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [xBar]
    field_simp
    ring
  have hsq : ∑ j ∈ Finset.Icc 1 N, (X j - m) ^ 2 =
      (∑ j ∈ Finset.Icc 1 N, (X j - xBar) ^ 2) + (N : ℝ) * (xBar - m) ^ 2 := by
    have hterm : ∀ j : ℕ, (X j - m) ^ 2 =
        (X j - xBar) ^ 2 + 2 * (xBar - m) * (X j - xBar) + (xBar - m) ^ 2 := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcent, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hcard]
  have hlog : ∀ u : ℝ, ∑ j ∈ Finset.Icc 1 N, gaussianLogLik (X j) u γ0 =
      (N : ℝ) * (-1 / 2 * Real.log (2 * Real.pi * γ0)) -
        (∑ j ∈ Finset.Icc 1 N, (X j - u) ^ 2) / (2 * γ0) := fun u ↦ by
    simp_rw [gaussianLogLik_eq _ u hγ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, ← Finset.sum_div]
  rw [hlog xBar, hlog m, hsq]
  ring

/-- Global optimality of the sample mean $\bar{X}_N = \frac{1}{N} \sum_{j = 1}^N X_j$ for the
joint Gaussian log-likelihood over $j \in \{1, \dots, N\}$ ($N \ge 1$, $\gamma(0) > 0$). -/
theorem sum_gaussianLogLik_le_sampleMean (X : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {γ0 : ℝ}
    (hγ : 0 < γ0) (m : ℝ) :
    ∑ j ∈ Finset.Icc 1 N, gaussianLogLik (X j) m γ0 ≤
      ∑ j ∈ Finset.Icc 1 N,
        gaussianLogLik (X j) ((∑ j ∈ Finset.Icc 1 N, X j) / (N : ℝ)) γ0 := by
  have hdiff := sum_gaussianLogLik_sub_sampleMean X hN hγ m
  have hnonneg :
      0 ≤ (N : ℝ) * ((∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ) - m) ^ 2 / (2 * γ0) := by
    positivity
  linarith

/-- Uniqueness of the sample mean $\bar{X}_N = \frac{1}{N} \sum_{j = 1}^N X_j$ as the global
maximizer of the joint Gaussian log-likelihood over $j \in \{1, \dots, N\}$ ($N \ge 1$,
$\gamma(0) > 0$). -/
theorem sum_gaussianLogLik_eq_iff_sampleMean (X : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {γ0 : ℝ}
    (hγ : 0 < γ0) (m : ℝ) :
    ∑ j ∈ Finset.Icc 1 N, gaussianLogLik (X j) m γ0 =
      ∑ j ∈ Finset.Icc 1 N,
        gaussianLogLik (X j) ((∑ j ∈ Finset.Icc 1 N, X j) / (N : ℝ)) γ0 ↔
      m = (∑ j ∈ Finset.Icc 1 N, X j) / (N : ℝ) := by
  have hdiff := sum_gaussianLogLik_sub_sampleMean X hN hγ m
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2γ_ne : 2 * γ0 ≠ 0 := by linarith
  constructor
  · intro heq
    have hzero :
        (N : ℝ) * ((∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ) - m) ^ 2 / (2 * γ0) = 0 := by
      linarith
    have hsq : ((∑ k ∈ Finset.Icc 1 N, X k) / (N : ℝ) - m) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp hzero with hnum | hden
      · exact (mul_eq_zero.mp hnum).resolve_left hN_ne
      · exact absurd hden h2γ_ne
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · intro hm
    subst hm
    rfl

end ConstantTrend

/-! ### Non-Gaussian log-concave density stochastic gradient ascent -/

section NonGaussian

/-- Mean Value Theorem reduction for non-Gaussian log-concave densities: if $p : \mathbb{R} \to
\mathbb{R}$ is strictly positive, $C^2$, attains its global maximum at $0$, and satisfies
$\ell \le (-\ln p)''(z) \le L$ everywhere, then at any observation $x$ and iterate $\hat{m}$,
there exists $\rho \in [\ell, L]$ such that $\frac{d}{dm} \ln p(x - m)\big|_{m = \hat{m}} =
\rho (x - \hat{m})$, reducing the non-Gaussian stochastic gradient ascent step to
$\hat{m} + \alpha \rho (x - \hat{m})$. -/
theorem nonGaussian_logLik_grad_mvt {p : ℝ → ℝ} (hp_pos : ∀ y, 0 < p y)
    (hp_smooth : ContDiff ℝ 2 p) (hp_max : ∀ y, p y ≤ p 0) {ℓ L : ℝ}
    (h_bounds : ∀ z, ℓ ≤ deriv (deriv (fun u ↦ -Real.log (p u))) z ∧
      deriv (deriv (fun u ↦ -Real.log (p u))) z ≤ L)
    (x mhat α : ℝ) :
    ∃ ρ : ℝ, (ℓ ≤ ρ ∧ ρ ≤ L) ∧
      deriv (fun m ↦ Real.log (p (x - m))) mhat = ρ * (x - mhat) ∧
      mhat + α * deriv (fun m ↦ Real.log (p (x - m))) mhat = mhat + α * ρ * (x - mhat) := by
  let h : ℝ → ℝ := fun u ↦ -Real.log (p u)
  have hh_smooth : ContDiff ℝ 2 h := (hp_smooth.log fun y ↦ (hp_pos y).ne').neg
  obtain ⟨hh_diff, _, hh'_cont⟩ := contDiff_succ_iff_deriv (n := (1 : ℕ∞)).mp hh_smooth
  have hh'_diff : Differentiable ℝ (deriv h) := hh'_cont.differentiable one_ne_zero
  have hmin : IsLocalMin h 0 :=
    Eventually.of_forall fun y ↦ neg_le_neg (Real.log_le_log (hp_pos y) (hp_max y))
  have hderiv0 : deriv h 0 = 0 := hmin.deriv_eq_zero
  have hgrad : deriv (fun m ↦ Real.log (p (x - m))) mhat = deriv h (x - mhat) := by
    have h1 : HasDerivAt (fun m ↦ x - m) (-1) mhat := (hasDerivAt_id mhat).const_sub x
    have h2 : HasDerivAt h (deriv h (x - mhat)) (x - mhat) := (hh_diff (x - mhat)).hasDerivAt
    have h3 : HasDerivAt (fun m ↦ -h (x - m)) (-(deriv h (x - mhat) * (-1))) mhat :=
      (h2.comp mhat h1).neg
    have h4 : -(deriv h (x - mhat) * (-1)) = deriv h (x - mhat) := by ring
    have heq : (fun m ↦ Real.log (p (x - m))) = fun m ↦ -h (x - m) := by
      ext m
      simp [h]
    rw [h4] at h3
    rw [heq]
    exact h3.deriv
  have hex : ∃ ρ : ℝ, (ℓ ≤ ρ ∧ ρ ≤ L) ∧ deriv h (x - mhat) = ρ * (x - mhat) := by
    rcases lt_trichotomy (x - mhat) 0 with hlt | heq | hgt
    · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (deriv h) hlt
        hh'_diff.continuous.continuousOn hh'_diff.differentiableOn
      refine ⟨deriv (deriv h) ξ, h_bounds ξ, ?_⟩
      have hne : 0 - (x - mhat) ≠ 0 := by linarith
      rw [hderiv0] at hξ
      rw [hξ]
      field_simp
      ring
    · refine ⟨deriv (deriv h) 0, h_bounds 0, ?_⟩
      rw [heq, hderiv0, mul_zero]
    · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (deriv h) hgt
        hh'_diff.continuous.continuousOn hh'_diff.differentiableOn
      refine ⟨deriv (deriv h) ξ, h_bounds ξ, ?_⟩
      have hne : (x - mhat) - 0 ≠ 0 := by linarith
      rw [hderiv0] at hξ
      rw [hξ]
      field_simp
      ring
  obtain ⟨ρ, hρ_bounds, hρ_eq⟩ := hex
  refine ⟨ρ, hρ_bounds, hgrad.trans hρ_eq, ?_⟩
  rw [hgrad, hρ_eq]
  ring

end NonGaussian

/-! ### Time-varying quadratic cost function and M-estimator equivalence -/

section QuadraticCost

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Time-varying expected quadratic cost objective function:
$$g(t, m) = \frac{1}{2} \mathbb{E}\bigl[(m - X_t)^2\bigr].$$ -/
noncomputable def quadraticCostObj (X : ℕ → Ω → ℝ) (μ : Measure Ω) (t : ℕ) (m : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, (m - X t ω) ^ 2 ∂μ

/-- Definitional equality for `quadraticCostObj`. -/
lemma quadraticCostObj_def (X : ℕ → Ω → ℝ) (μ : Measure Ω) (t : ℕ) (m : ℝ) :
    quadraticCostObj X μ t m = (1 / 2 : ℝ) * ∫ ω, (m - X t ω) ^ 2 ∂μ :=
  rfl

/-- Orthogonal bias-variance decomposition of `quadraticCostObj` around $m_t^* = \mathbb{E}[X_t]$:
$$g(t, m) = g(t, m_t^*) + \frac{1}{2} (m - m_t^*)^2.$$ -/
theorem quadraticCostObj_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    quadraticCostObj X μ t m = quadraticCostObj X μ t mStar + (1 / 2 : ℝ) * (m - mStar) ^ 2 := by
  have h1 : ∫ ω, (m - X t ω) ^ 2 ∂μ = (∫ ω, (X t ω - mStar) ^ 2 ∂μ) + (m - mStar) ^ 2 := by
    have heq : (fun ω ↦ (m - X t ω) ^ 2) = fun ω ↦ ((X t ω - mStar) - (m - mStar)) ^ 2 := by
      ext ω
      ring
    rw [heq]
    exact integral_sub_sq_eq hMem hMean (m - mStar)
  have h2 : ∫ ω, (mStar - X t ω) ^ 2 ∂μ = ∫ ω, (X t ω - mStar) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  rw [quadraticCostObj_def, quadraticCostObj_def, h1, h2]
  ring

/-- Global optimality of $m_t^* = \mathbb{E}[X_t]$ as a minimizer of `quadraticCostObj`:
$g(t, m_t^*) \le g(t, m)$ for all $m \in \mathbb{R}$. -/
theorem quadraticCostObj_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    quadraticCostObj X μ t mStar ≤ quadraticCostObj X μ t m := by
  rw [quadraticCostObj_eq hMem hMean m]
  linarith [sq_nonneg (m - mStar)]

/-- Uniqueness of the global minimizer $m_t^* = \mathbb{E}[X_t]$ of `quadraticCostObj`:
$g(t, m) = g(t, m_t^*) \iff m = m_t^*$. -/
theorem quadraticCostObj_eq_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    quadraticCostObj X μ t m = quadraticCostObj X μ t mStar ↔ m = mStar := by
  rw [quadraticCostObj_eq hMem hMean m]
  simp [sub_eq_zero]

/-- Derivative of the time-varying quadratic cost objective $m \mapsto g(t, m)$:
$$\frac{d}{dm} g(t, m) = m - m_t^*.$$ -/
theorem hasDerivAt_quadraticCostObj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (m : ℝ) :
    HasDerivAt (fun u ↦ quadraticCostObj X μ t u) (m - mStar) m := by
  have hlin : HasDerivAt (fun u ↦ u - mStar) 1 m := (hasDerivAt_id m).sub_const mStar
  have hsq : HasDerivAt (fun u ↦ (u - mStar) ^ 2) ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) m :=
    hlin.pow 2
  have hmul : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u - mStar) ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1)) m :=
    hsq.const_mul (1 / 2 : ℝ)
  have hadd : HasDerivAt (fun u ↦ quadraticCostObj X μ t mStar + (1 / 2 : ℝ) * (u - mStar) ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1)) m :=
    hmul.const_add (quadraticCostObj X μ t mStar)
  have hderiv : (1 / 2 : ℝ) * ((2 : ℕ) * (m - mStar) ^ (2 - 1) * 1) = m - mStar := by
    norm_num
    ring
  rw [hderiv] at hadd
  exact hadd.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ quadraticCostObj_eq hMem hMean u)

/-- Unbiasedness of the random gradient selection $\hat{m} - X_t$:
$$\mathbb{E}[\hat{m} - X_t] = \hat{m} - m_t^* = \frac{d}{dm} g(t, m)\Big|_{m = \hat{m}}.$$ -/
theorem integral_sub_eq_deriv_quadraticCostObj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (mhat : ℝ) :
    ∫ ω, (mhat - X t ω) ∂μ = deriv (fun m ↦ quadraticCostObj X μ t m) mhat := by
  rw [(hasDerivAt_quadraticCostObj hMem hMean mhat).deriv]
  have heq : (fun ω ↦ mhat - X t ω) = fun ω ↦ (mhat - mStar) - (X t ω - mStar) := by
    ext ω
    ring
  rw [heq, integral_sub (integrable_const _) (hMem.integrable one_le_two), integral_const,
    probReal_univ, one_smul, hMean, sub_zero]

/-- Expected gradient descent step on `quadraticCostObj` with learning rate $\alpha$:
$$\hat{m} - \alpha \frac{d}{dm} g(t, m)\Big|_{m = \hat{m}} = (1 - \alpha) \hat{m} + \alpha m_t^*.$$
-/
theorem ses_eq_quadraticCost_sgd {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {t : ℕ} {mStar : ℝ}
    (hMem : MemLp (fun ω ↦ X t ω - mStar) 2 μ) (hMean : ∫ ω, (X t ω - mStar) ∂μ = 0)
    (α mhat : ℝ) :
    mhat - α * deriv (fun m ↦ quadraticCostObj X μ t m) mhat = (1 - α) * mhat + α * mStar := by
  rw [(hasDerivAt_quadraticCostObj hMem hMean mhat).deriv]
  ring

/-- Sample-path equivalence of `sesDelayed` with stochastic gradient descent on `quadraticCostObj`
using the unbiased random gradient selection $\hat{m}_t - X_t$ for $t \ge 1$:
$$\hat{m}_{t + 1} = \hat{m}_t - \alpha (\hat{m}_t - X_t).$$ -/
theorem sesDelayed_succ_eq_sgd (α : ℝ) (X : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesDelayed α X (t + 1) = sesDelayed α X t - α * (sesDelayed α X t - X t) := by
  rw [sesDelayed_succ_of_pos α X ht]
  ring

end QuadraticCost

/-! ### Concrete non-vacuity witness on a Gaussian linear-trend process -/

section NonVacuityWitness

/-- Concrete non-vacuity witness instantiating the time-varying Gaussian log-likelihood,
quadratic cost, and log-concave score gradient bounds on the canonical Gaussian $\mathrm{AR}(1)$
linear-trend process on `(ℤ → ℝ, ProbabilityTheory.stdGaussianSeqMeasure)` and the standard
Gaussian density. -/
theorem stochasticGradient_nonvacuity_witness (t : ℕ) (m α mhat x : ℝ) :
    let X : ℕ → (ℤ → ℝ) → ℝ := fun k ω ↦
      (k : ℝ) + ProbabilityTheory.gaussianLinearProcess
        (ProbabilityTheory.arOneFilter 1 (1 / 2)) (k : ℤ) ω
    let μ := ProbabilityTheory.stdGaussianSeqMeasure
    timeVaryingGaussianObj X (4 / 3) μ t m =
      -1 / 2 * Real.log (2 * Real.pi * (4 / 3)) -
        ((4 / 3) + (m - (t : ℝ)) ^ 2) / (2 * (4 / 3)) ∧
    timeVaryingGaussianObj X (4 / 3) μ t m ≤ timeVaryingGaussianObj X (4 / 3) μ t (t : ℝ) ∧
    mhat + (α * (4 / 3)) * deriv (fun u ↦ timeVaryingGaussianObj X (4 / 3) μ t u) mhat =
      (1 - α) * mhat + α * (t : ℝ) ∧
    quadraticCostObj X μ t (t : ℝ) ≤ quadraticCostObj X μ t m ∧
    mhat - α * deriv (fun u ↦ quadraticCostObj X μ t u) mhat = (1 - α) * mhat + α * (t : ℝ) ∧
    ∃ ρ : ℝ, (1 ≤ ρ ∧ ρ ≤ 1) ∧
      deriv (fun u ↦ Real.log (1 / Real.sqrt (2 * Real.pi) *
        Real.exp (-(x - u) ^ 2 / 2))) mhat = ρ * (x - mhat) := by
  intro X μ
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hγ : (0 : ℝ) < 4 / 3 := by norm_num
  have hTS := ProbabilityTheory.isTrendStationary_gaussianLinearTrend 1 hρ 0 1
  have hMem : MemLp (fun ω ↦ X t ω - (t : ℝ)) 2 μ := by
    simpa [X] using hTS.noise_memLp (t : ℤ)
  have hMean : ∫ ω, (X t ω - (t : ℝ)) ∂μ = 0 := by
    simpa [X] using hTS.integral_noise_eq_zero (t : ℤ)
  have hVar : Var[fun ω ↦ X t ω - (t : ℝ); μ] = 4 / 3 := by
    have hv := (hTS.isWeaklyStationary.autocovariance_zero_eq_variance (t : ℤ)).symm
    have hcov :
        ProbabilityTheory.autocovariance
          (fun u ω ↦ (0 + 1 * (u : ℝ) + ProbabilityTheory.gaussianLinearProcess
            (ProbabilityTheory.arOneFilter 1 (1 / 2)) u ω) - (0 + 1 * (u : ℝ))) μ 0 =
        ProbabilityTheory.autocovariance
          (ProbabilityTheory.gaussianLinearProcess
            (ProbabilityTheory.arOneFilter 1 (1 / 2))) μ 0 := by
      congr 1
      ext u ω
      ring
    have har := ProbabilityTheory.autocovariance_arOneGaussian 1 hρ 0
    have heq : (fun ω ↦ X t ω - (t : ℝ)) =
        fun ω ↦ (0 + 1 * ((t : ℤ) : ℝ) + ProbabilityTheory.gaussianLinearProcess
          (ProbabilityTheory.arOneFilter 1 (1 / 2)) (t : ℤ) ω) -
            (0 + 1 * ((t : ℤ) : ℝ)) := by
      ext ω
      simp [X]
    dsimp only [μ]
    rw [heq, hv, hcov, har]
    norm_num
  let p : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2)
  have hp_pos : ∀ y, 0 < p y := fun y ↦ by positivity
  have hp_smooth : ContDiff ℝ 2 p := by fun_prop
  have hp_max : ∀ y, p y ≤ p 0 := fun y ↦ by
    dsimp only [p]
    norm_num
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
  have h_bounds : ∀ z, (1 : ℝ) ≤ deriv (deriv (fun u ↦ -Real.log (p u))) z ∧
      deriv (deriv (fun u ↦ -Real.log (p u))) z ≤ 1 := fun z ↦ by
    have hlog_eq : (fun u ↦ -Real.log (p u)) =
        fun u ↦ 1 / 2 * Real.log (2 * Real.pi) + u ^ 2 / 2 := by
      ext u
      dsimp only [p]
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr hpi).ne'
      rw [Real.log_mul h1 (Real.exp_ne_zero _), one_div, Real.log_inv, Real.log_sqrt hpi.le,
        Real.log_exp]
      ring
    have hderiv1 : deriv (fun u ↦ -Real.log (p u)) = fun u : ℝ ↦ u := by
      ext u
      rw [hlog_eq]
      have hd : HasDerivAt (fun v ↦ 1 / 2 * Real.log (2 * Real.pi) + v ^ 2 / 2)
          (((2 : ℕ) * u ^ (2 - 1) * 1) / 2) u :=
        (((hasDerivAt_id u).pow 2).div_const 2).const_add (1 / 2 * Real.log (2 * Real.pi))
      have hval : (((2 : ℕ) * u ^ (2 - 1) * 1) / 2 : ℝ) = u := by
        norm_num
      rw [hval] at hd
      exact hd.deriv
    rw [hderiv1]
    simp
  obtain ⟨ρ, hρ_b, hρ_d, _⟩ :=
    nonGaussian_logLik_grad_mvt hp_pos hp_smooth hp_max h_bounds x mhat α
  exact ⟨timeVaryingGaussianObj_eq hγ hMem hMean hVar m,
    timeVaryingGaussianObj_le hγ hMem hMean m,
    timeVaryingGaussian_gradientAscent_step hγ hMem hMean α mhat,
    quadraticCostObj_ge hMem hMean m,
    ses_eq_quadraticCost_sgd hMem hMean α mhat,
    ρ, hρ_b, hρ_d⟩

end NonVacuityWitness

end Papers.arxiv_2403_04345
