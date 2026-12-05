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

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2408_08806.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normal Location Example, Analytical Risk, Pre-Asymptotic Tempering, and Coarsened Posteriors

Analytical derivations and exact measure-theoretic identities under standard Lean axioms for
Section 2.2 and Appendices B.1–B.3 of McLatchie, Fong, Frazier, and Knoblauch
(`arXiv:2408.08806`), covering:

1. **Conjugate tempered normal location posterior and predictive (`normalLocationLikelihood`,
   `normalLocationPosteriorVar`, `normalLocationPosteriorMean`,
   `powerPosterior_normalLocation_eq_gaussianReal`,
   `predictiveMeasure_powerPosterior_normalLocation`)**: exact closed forms for the tempered
   Gaussian posterior $\mathcal{N}(\mu_n, \sigma_n^2)$ and posterior predictive
   $\mathcal{N}(\mu_n, \sigma^2 + \sigma_n^2)$ under prior $\mathcal{N}(\mu_0, \sigma_0^2)$ and
   i.i.d. normal likelihood $\mathcal{N}(\theta, \sigma^2)$, plus the flat-prior limit
   $\sigma_0 \to \infty$ (`tendsto_normalLocationPosteriorVar_flatPrior`,
   `tendsto_normalLocationPosteriorMean_flatPrior`) and the leave-one-out cross-validation score
   `normalLocationLooElpd`.
2. **Exact sample-wise predictive KL divergence and integrated risk (`normalLocationSampleKL`,
   `normalLocationRisk`, `normalLocationFlatRisk`)**: closed-form sample KL divergence and exact
   expectation under $y_{1:n} \sim \mathcal{N}(\theta^\star, \sigma^2)^{\otimes n}$ for
   $\theta^\star = 0, \sigma = 1$, together with the flat-prior limit `normalLocationFlatRisk τ n
   = (1 / 2) * log (1 + (n * τ)⁻¹) + (1 + n⁻¹) / (2 * (1 + (n * τ)⁻¹)) - 1 / 2`.
3. **Derivative and unique optimum at $\tau = 1$ (`hasDerivAt_normalLocationFlatRisk`,
   `normalLocationFlatRisk_strictAntiOn`, `normalLocationFlatRisk_strictMonoOn`,
   `normalLocationFlatRisk_one_le`)**: strict monotonicity on $(0, 1]$ and $[1, \infty)$ proving
   that $\tau = 1$ (the untempered Bayes posterior) uniquely minimizes `normalLocationFlatRisk`,
   while `normalLocationFlatRisk` vanishes uniformly over compact positive temperature intervals
   $[\underline{\tau}, \overline{\tau}]$ (`tendsto_normalLocationFlatRisk_uniform`).
4. **Pre-asymptotic small-sample tempering benefit and coarsened posteriors
   (`hasDerivAt_normalLocationRisk_zero`, `normalLocationRisk_strictly_improves_zero_temp`,
   `normalLocationRisk_tempered_lt_one_benchmark`, `tendsto_normalLocationCoarsenedRisk`,
   `strictAnti_normalLocationCoarsenedLimitRisk`)**: when the prior is well-centered at
   $\theta^\star = 0$ with tight variance $\sigma_0^2 = 0.25^2$, small temperatures strictly
   outperform Bayes ($\tau = 1$) in small samples before converging to $0$ as $n \to \infty$;
   conversely, under the coarsened-posterior schedule $\tau_n(\alpha) = \alpha / (\alpha + n)$,
   the asymptotic risk limit depends strictly monotonically on $\alpha > 0$.
5. **Well-specified $\sqrt{n}$ total-variation convergence and misspecified asymptotic floor
   (`normalLocation_sqrt_n_tvDist_chebyshev`, `normalLocation_misspecified_tvDist_floor`)**:
   explicit $\mathcal{O}(n^{-1/2})$ high-probability rate for the flat-prior plug-in predictive
   under well-specified $\mathcal{N}(0, 1)$ data and strict positive total-variation floor between
   a misspecified normal oracle model and any non-Gaussian true data-generating distribution.

## Source correspondence

* `tex/body.tex` (arXiv:2408.08806):
  Section 2.2 (`sec:normal-location-example`, lines 47–57).
* `tex/supp.tex` (arXiv:2408.08806):
  Appendix B.1 (`sec:normal-location-supp`, lines 353–428, `eq:normal-location-risk`,
  `eq:normal-elpd`), Appendix B.2 (`sec:misspecified-normal-location-supp`, lines 429–443), and
  Appendix B.3 (`sec:coarsened-posteriors`, lines 444–455).

## Formalization Notes

* In `supp.tex` lines 375–376, the finite-$\sigma_0$ expected KL identity writes
  $1 + n\tau\sigma_n^2 \mathbb{E}[(\bar{y}_{1:n})^2]$ and simplifies it to $1 + \tau\sigma_n^2$;
  since $\mu_n = \sigma_n^2 n \tau \bar{y}_{1:n}$ when $\mu_0 = 0, \sigma = 1$ and
  $\mathbb{E}[\bar{y}_{1:n}^2] = 1 / n$, the exact numerator is
  $1 + n \tau^2 \sigma_n^4 = 1 + \tau \sigma_n^2 \cdot (n \tau \sigma_n^2)$ (which strictly
  differs from $1 + \tau\sigma_n^2$ whenever $\sigma_0 > 0, \tau > 0$ is finite, while converging
  to the same flat-prior limit $1 + n^{-1}$ in `eq:normal-location-risk` as
  $\sigma_0 \to \infty$).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_08806

/-! ### 1. Conjugate Tempered Normal Location Posterior and Predictive -/

section NormalLocationConjugate

/-- Single-sample product likelihood $\prod_{i=1}^n \mathcal{N}(y_i;\, \theta, \sigma^2)$ for the
normal location model with known noise scale $\sigma$. -/
noncomputable def normalLocationLikelihood {n : ℕ} (y : Fin n → ℝ) (σ θ : ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)

/-- Definitional unfolding of `normalLocationLikelihood`. -/
theorem normalLocationLikelihood_def {n : ℕ} (y : Fin n → ℝ) (σ : ℝ) :
    normalLocationLikelihood y σ = fun θ ↦
      ∏ i : Fin n, gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i) := by rfl

/-- Pointwise evaluation of `normalLocationLikelihood`. -/
@[simp, grind =] theorem normalLocationLikelihood_apply {n : ℕ} (y : Fin n → ℝ) (σ θ : ℝ) :
    normalLocationLikelihood y σ θ =
      ∏ i : Fin n, gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i) := by rfl

/-- Tempered normal location posterior variance
$\sigma_n^2 = (n\tau / \sigma^2 + 1 / \sigma_0^2)^{-1}$. -/
noncomputable def normalLocationPosteriorVar (n : ℕ) (τ σ σ₀ : ℝ) : ℝ :=
  ((n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2)⁻¹

/-- Definitional unfolding of `normalLocationPosteriorVar`. -/
theorem normalLocationPosteriorVar_def (n : ℕ) (τ σ σ₀ : ℝ) :
    normalLocationPosteriorVar n τ σ σ₀ = ((n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2)⁻¹ := by rfl

/-- Positivity of `normalLocationPosteriorVar` for `0 ≤ τ`, `σ₀ ≠ 0`. -/
theorem normalLocationPosteriorVar_pos (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ≠ 0) : 0 < normalLocationPosteriorVar n τ σ σ₀ := by
  rw [normalLocationPosteriorVar_def]
  have h1 : 0 ≤ (n : ℝ) * τ / σ ^ 2 := div_nonneg (mul_nonneg (Nat.cast_nonneg n) hτ) (sq_nonneg σ)
  have h2 : 0 < 1 / σ₀ ^ 2 := div_pos zero_lt_one (sq_pos_of_ne_zero hσ₀)
  exact inv_pos.mpr (by linarith)

/-- At $\tau = 0$, `normalLocationPosteriorVar` recovers the prior variance $\sigma_0^2$. -/
@[simp, grind =] theorem normalLocationPosteriorVar_zero_temp (n : ℕ) (σ σ₀ : ℝ) :
    normalLocationPosteriorVar n 0 σ σ₀ = σ₀ ^ 2 := by
  simp [normalLocationPosteriorVar_def]

/-- Sample mean $\bar{y}_{1:n} = n^{-1} \sum_{i=1}^n y_i$ of a finite sample `y : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (y : Fin n → ℝ) :
    sampleMean y = (n : ℝ)⁻¹ * ∑ i : Fin n, y i := by rfl

/-- Tempered normal location posterior mean
$\mu_n = \sigma_n^2 (\mu_0 / \sigma_0^2 + n\tau \bar{y}_{1:n} / \sigma^2)$. -/
noncomputable def normalLocationPosteriorMean {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) : ℝ :=
  normalLocationPosteriorVar n τ σ σ₀ * (μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2)

/-- Definitional unfolding of `normalLocationPosteriorMean`. -/
theorem normalLocationPosteriorMean_def {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) :
    normalLocationPosteriorMean y μ₀ σ₀ σ τ =
      normalLocationPosteriorVar n τ σ σ₀ * (μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2) :=
  by rfl

/-- At $\tau = 0$ (with $\sigma_0 \ne 0$), `normalLocationPosteriorMean` reduces to $\mu_0$. -/
theorem normalLocationPosteriorMean_zero_temp {n : ℕ} (y : Fin n → ℝ) (μ₀ : ℝ) {σ₀ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (σ : ℝ) : normalLocationPosteriorMean y μ₀ σ₀ σ 0 = μ₀ := by
  rw [normalLocationPosteriorMean_def, normalLocationPosteriorVar_zero_temp]
  have h2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
  field_simp [h2]; simp

/-- Squared-sum identity
$\sum_i (y_i - \theta)^2 = n(\theta - \bar{y})^2 + \sum_i (y_i - \bar{y})^2$ for `1 ≤ n`. -/
private lemma sum_sq_sub_eq {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (θ : ℝ) :
    ∑ i : Fin n, (y i - θ) ^ 2 =
      (n : ℝ) * (θ - sampleMean y) ^ 2 + ∑ i : Fin n, (y i - sampleMean y) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) * sampleMean y := by
    rw [sampleMean_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hdev : ∑ i : Fin n, (y i - sampleMean y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_y, sub_self]
  have hexp : ∑ i : Fin n, (y i - θ) ^ 2 =
      ∑ i : Fin n, ((y i - sampleMean y) ^ 2 + 2 * (y i - sampleMean y) * (sampleMean y - θ) +
        (sampleMean y - θ) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcross : ∑ i : Fin n, 2 * (y i - sampleMean y) * (sampleMean y - θ) = 0 := by
    rw [show (fun i : Fin n ↦ 2 * (y i - sampleMean y) * (sampleMean y - θ)) =
      fun i ↦ (2 * (sampleMean y - θ)) * (y i - sampleMean y) from funext fun _ ↦ by ring,
      ← Finset.mul_sum, hdev, mul_zero]
  rw [hcross, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Constant term in the normal-location completion of the square. -/
private noncomputable def normalLocationCompletionConst {n : ℕ} (y : Fin n → ℝ)
    (μ₀ σ₀ σ τ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (μ₀ ^ 2 / σ₀ ^ 2) -
    (τ / (2 * σ ^ 2)) * ((n : ℝ) * sampleMean y ^ 2 + ∑ i : Fin n, (y i - sampleMean y) ^ 2) +
    (1 / 2 : ℝ) * (normalLocationPosteriorMean y μ₀ σ₀ σ τ ^ 2 /
      normalLocationPosteriorVar n τ σ σ₀)

private lemma normalLocation_completion_of_square {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ σ : ℝ} (hσ₀ : σ₀ ≠ 0) (hσ : σ ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) (θ : ℝ) :
    -(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (τ / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2 =
      -(θ - normalLocationPosteriorMean y μ₀ σ₀ σ τ) ^ 2 /
        (2 * normalLocationPosteriorVar n τ σ σ₀) +
        normalLocationCompletionConst y μ₀ σ₀ σ τ := by
  have hv_pos : 0 < normalLocationPosteriorVar n τ σ σ₀ :=
    normalLocationPosteriorVar_pos n hτ σ hσ₀
  have hv_ne : normalLocationPosteriorVar n τ σ σ₀ ≠ 0 := hv_pos.ne'
  have hv_inv : (normalLocationPosteriorVar n τ σ σ₀)⁻¹ = (n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2 := by
    rw [normalLocationPosteriorVar_def, inv_inv]
  set σn2 := normalLocationPosteriorVar n τ σ σ₀
  set μn := normalLocationPosteriorMean y μ₀ σ₀ σ τ
  have hμn_eq : μn / σn2 = μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2 := by
    dsimp only [μn, σn2]; rw [normalLocationPosteriorMean_def]
    exact mul_div_cancel_left₀ _ hv_ne
  rw [sum_sq_sub_eq hn y θ, normalLocationCompletionConst]
  change -(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2) -
      (τ / (2 * σ ^ 2)) * ((n : ℝ) * (θ - sampleMean y) ^ 2 +
        ∑ i : Fin n, (y i - sampleMean y) ^ 2) =
    -(θ - μn) ^ 2 / (2 * σn2) +
      (-(1 / 2 : ℝ) * (μ₀ ^ 2 / σ₀ ^ 2) -
        (τ / (2 * σ ^ 2)) * ((n : ℝ) * sampleMean y ^ 2 + ∑ i : Fin n, (y i - sampleMean y) ^ 2) +
        (1 / 2 : ℝ) * (μn ^ 2 / σn2))
  have hinv_expand : θ ^ 2 * (1 / σn2) = θ ^ 2 * ((n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2) := by
    rw [one_div, hv_inv]
  have hcross_expand : θ * (μn / σn2) = θ * (μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2) := by
    rw [hμn_eq]
  have hσ₀2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hlhs : -(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2) -
      (τ / (2 * σ ^ 2)) * ((n : ℝ) * (θ - sampleMean y) ^ 2 +
        ∑ i : Fin n, (y i - sampleMean y) ^ 2) =
      -(1 / 2 : ℝ) * (θ ^ 2 * ((n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2)) +
        θ * (μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2) -
        (1 / 2 : ℝ) * (μ₀ ^ 2 / σ₀ ^ 2) -
        (τ / (2 * σ ^ 2)) * ((n : ℝ) * sampleMean y ^ 2 +
          ∑ i : Fin n, (y i - sampleMean y) ^ 2) := by
    field_simp [hσ₀2, hσ2]; ring
  have hrhs : -(θ - μn) ^ 2 / (2 * σn2) +
      (-(1 / 2 : ℝ) * (μ₀ ^ 2 / σ₀ ^ 2) -
        (τ / (2 * σ ^ 2)) * ((n : ℝ) * sampleMean y ^ 2 + ∑ i : Fin n, (y i - sampleMean y) ^ 2) +
        (1 / 2 : ℝ) * (μn ^ 2 / σn2)) =
      -(1 / 2 : ℝ) * (θ ^ 2 * (1 / σn2)) + θ * (μn / σn2) -
        (1 / 2 : ℝ) * (μ₀ ^ 2 / σ₀ ^ 2) -
        (τ / (2 * σ ^ 2)) * ((n : ℝ) * sampleMean y ^ 2 +
          ∑ i : Fin n, (y i - sampleMean y) ^ 2) := by
    field_simp [hv_ne]; ring
  rw [hlhs, hrhs, hinv_expand, hcross_expand]

private lemma normalLocationLikelihood_rpow_eq {n : ℕ} (y : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (τ θ : ℝ) :
    (normalLocationLikelihood y σ θ) ^ τ =
      (((√(2 * π * σ ^ 2))⁻¹) ^ n) ^ τ *
        Real.exp (-(τ / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2) := by
  have hc_pos : 0 < (√(2 * π * σ ^ 2))⁻¹ := by positivity
  have hprod : normalLocationLikelihood y σ θ =
      ((√(2 * π * σ ^ 2))⁻¹) ^ n *
        Real.exp (-(1 / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2) := by
    rw [normalLocationLikelihood_apply]
    simp only [gaussianPDFReal_def, NNReal.coe_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
      Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hprod, Real.mul_rpow (pow_nonneg hc_pos.le _) (Real.exp_nonneg _),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 2; ring

@[fun_prop] theorem measurable_normalLocationLikelihood {n : ℕ} (y : Fin n → ℝ) (σ : ℝ) :
    Measurable (normalLocationLikelihood y σ) := by
  rw [normalLocationLikelihood_def]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hcur : (fun θ ↦ gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y i)) =
      fun θ ↦ Function.uncurry (fun μ (p : ℝ≥0 × ℝ) ↦ gaussianPDFReal μ p.1 p.2)
        (θ, (NNReal.mk (σ ^ 2) (sq_nonneg σ), y i)) := rfl
  rw [hcur]
  exact measurable_uncurry_gaussianPDFReal.comp
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))

/-- Explicit normalizing constant in the tempered normal-location marginal partition function. -/
noncomputable def normalLocationMarginalConst {n : ℕ} (y : Fin n → ℝ)
    (μ₀ σ₀ σ τ : ℝ) : ℝ :=
  (((√(2 * π * σ ^ 2))⁻¹) ^ n) ^ τ *
    (√(2 * π * normalLocationPosteriorVar n τ σ σ₀) / √(2 * π * σ₀ ^ 2)) *
    Real.exp (normalLocationCompletionConst y μ₀ σ₀ σ τ)

private lemma normalLocationMarginalConst_pos {n : ℕ} (y : Fin n → ℝ) (μ₀ : ℝ) {σ₀ σ τ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    0 < normalLocationMarginalConst y μ₀ σ₀ σ τ := by
  have hv := normalLocationPosteriorVar_pos n hτ σ hσ₀.ne'
  rw [normalLocationMarginalConst]; positivity

private lemma normalLocation_unnormalized_density_eq {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ σ τ : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) (θ : ℝ) :
    gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) θ *
        (normalLocationLikelihood y σ θ) ^ τ =
      normalLocationMarginalConst y μ₀ σ₀ σ τ *
        gaussianPDFReal (normalLocationPosteriorMean y μ₀ σ₀ σ τ)
          (NNReal.mk (normalLocationPosteriorVar n τ σ σ₀)
            (normalLocationPosteriorVar_pos n hτ σ hσ₀.ne').le) θ := by
  have hv_pos := normalLocationPosteriorVar_pos n hτ σ hσ₀.ne'
  have hc₀ : 0 < √(2 * π * σ₀ ^ 2) := by positivity
  have hcn : 0 < √(2 * π * normalLocationPosteriorVar n τ σ σ₀) := by positivity
  have hquad := normalLocation_completion_of_square hn y μ₀ hσ₀.ne' hσ.ne' hτ θ
  rw [normalLocationLikelihood_rpow_eq y hσ τ θ, gaussianPDFReal_def, gaussianPDFReal_def,
    normalLocationMarginalConst]
  dsimp only [NNReal.coe_mk]
  have hexp :
      Real.exp (-(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2)) *
          Real.exp (-(τ / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2) =
        Real.exp (normalLocationCompletionConst y μ₀ σ₀ σ τ) *
          Real.exp (-(θ - normalLocationPosteriorMean y μ₀ σ₀ σ τ) ^ 2 /
            (2 * normalLocationPosteriorVar n τ σ σ₀)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad]
  have hmul :
      (√(2 * π * σ₀ ^ 2))⁻¹ * Real.exp (-(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2)) *
          ((((√(2 * π * σ ^ 2))⁻¹) ^ n) ^ τ *
            Real.exp (-(τ / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2)) =
        ((((√(2 * π * σ ^ 2))⁻¹) ^ n) ^ τ * (√(2 * π * σ₀ ^ 2))⁻¹) *
          (Real.exp (-(θ - μ₀) ^ 2 / (2 * σ₀ ^ 2)) *
            Real.exp (-(τ / (2 * σ ^ 2)) * ∑ i : Fin n, (y i - θ) ^ 2)) := by ring
  rw [hmul, hexp]; field_simp [hc₀.ne', hcn.ne']

/-- Exact closed-form partition function of the tempered normal location model. -/
theorem powerPartition_normalLocation_eq {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) (μ₀ : ℝ)
    {σ₀ σ τ : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    powerPartition (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
        (normalLocationLikelihood y σ) =
      normalLocationMarginalConst y μ₀ σ₀ σ τ := by
  set v₀ : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
  have hv₀ : v₀ ≠ 0 := fun h ↦ hσ₀.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hv_pos := normalLocationPosteriorVar_pos n hτ σ hσ₀.ne'
  set vn : ℝ≥0 := NNReal.mk (normalLocationPosteriorVar n τ σ σ₀) hv_pos.le
  have hvn : vn ≠ 0 := fun h ↦ hv_pos.ne' (congrArg NNReal.toReal h)
  rw [powerPartition_def, integral_gaussianReal_eq_integral_smul hv₀]
  have hf_eq : (fun θ ↦ gaussianPDFReal μ₀ v₀ θ • normalLocationLikelihood y σ θ ^ τ) =
      fun θ ↦ normalLocationMarginalConst y μ₀ σ₀ σ τ *
        gaussianPDFReal (normalLocationPosteriorMean y μ₀ σ₀ σ τ) vn θ := by
    ext θ; rw [smul_eq_mul]
    exact normalLocation_unnormalized_density_eq hn y μ₀ hσ₀ hσ hτ θ
  rw [hf_eq, integral_const_mul, integral_gaussianPDFReal_eq_one _ hvn, mul_one]

/-- **Exact Tempered Normal Location Posterior Identity**: for `1 ≤ n`, prior
`gaussianReal μ₀ (σ₀^2)` with `0 < σ₀`, likelihood scale `0 < σ`, and temperature `0 ≤ τ`,
`powerPosterior` equals `gaussianReal μ_n σ_n^2`. -/
theorem powerPosterior_normalLocation_eq_gaussianReal {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ σ τ : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
        (normalLocationLikelihood y σ) =
      gaussianReal (normalLocationPosteriorMean y μ₀ σ₀ σ τ)
        (NNReal.mk (normalLocationPosteriorVar n τ σ σ₀)
          (normalLocationPosteriorVar_pos n hτ σ hσ₀.ne').le) := by
  set v₀ : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
  have hv₀ : v₀ ≠ 0 := fun h ↦ hσ₀.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hv_pos := normalLocationPosteriorVar_pos n hτ σ hσ₀.ne'
  set vn : ℝ≥0 := NNReal.mk (normalLocationPosteriorVar n τ σ σ₀) hv_pos.le
  have hvn : vn ≠ 0 := fun h ↦ hv_pos.ne' (congrArg NNReal.toReal h)
  have hZ := powerPartition_normalLocation_eq hn y μ₀ hσ₀ hσ hτ
  have hK_pos := normalLocationMarginalConst_pos y μ₀ hσ₀ hσ hτ
  have hd : powerDensity (gaussianReal μ₀ v₀) τ (normalLocationLikelihood y σ) =
      fun θ ↦ (normalLocationMarginalConst y μ₀ σ₀ σ τ)⁻¹ *
        normalLocationLikelihood y σ θ ^ τ := by
    ext θ; rw [powerDensity_apply, hZ]
  ext s hs
  rw [powerPosterior_def, hd, withDensity_apply _ hs, gaussianReal_of_var_ne_zero _ hv₀,
    gaussianReal_of_var_ne_zero _ hvn, withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF μ₀ v₀) (by fun_prop)]
  refine lintegral_congr fun θ ↦ ?_
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ₀ v₀ θ),
    show gaussianPDFReal μ₀ v₀ θ *
        ((normalLocationMarginalConst y μ₀ σ₀ σ τ)⁻¹ * normalLocationLikelihood y σ θ ^ τ) =
      (normalLocationMarginalConst y μ₀ σ₀ σ τ)⁻¹ *
        (gaussianPDFReal μ₀ v₀ θ * normalLocationLikelihood y σ θ ^ τ) by ring,
    normalLocation_unnormalized_density_eq hn y μ₀ hσ₀ hσ hτ θ, inv_mul_cancel_left₀ hK_pos.ne']

/-- **Exact Gaussian-to-Gaussian Predictive Measure Identity**: integrating `θ ↦ gaussianPDFReal θ
(σ ^ 2)` against `gaussianReal μ_n v_n` yields `gaussianReal μ_n (σ ^ 2 + v_n)`. -/
theorem predictiveMeasure_gaussianReal_normalLocation (μ_n : ℝ) (v_n : ℝ≥0) {σ : ℝ} (hσ : 0 < σ) :
    predictiveMeasure (volume : Measure ℝ)
        (fun θ ↦ gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (gaussianReal μ_n v_n) =
      gaussianReal μ_n (NNReal.mk (σ ^ 2) (sq_nonneg σ) + v_n) := by
  set v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hv : v ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  let f : ℝ → ℝ → ℝ := fun θ y ↦ gaussianPDFReal θ v y
  set Q := gaussianReal μ_n v_n
  have hf_meas : Measurable (Function.uncurry f) :=
    measurable_uncurry_gaussianPDFReal.comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1, (v, p.2)))
  have hf_nn : ∀ θ y, 0 ≤ f θ y := fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  have hf_int1 : ∀ θ, ∫ y, f θ y ∂(volume : Measure ℝ) = 1 :=
    fun _ ↦ integral_gaussianPDFReal_eq_one _ hv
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
  have hprod_int : Integrable
      (fun q : ℝ × ℝ ↦ f q.1 q.2 • Complex.exp ((t : ℂ) * (q.2 : ℂ) * Complex.I))
      (Q.prod (volume : Measure ℝ)) := by
    refine (integrable_uncurry_modelDensity Q hf_meas hf_nn hf_int1).mono'
      (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf_nn q.1 q.2)]
    have hmod : ‖Complex.exp ((↑(t * q.2) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I (t * q.2)
    push_cast at hmod; rw [hmod, mul_one]; exact le_rfl
  have hswap_smul :
      ∫ y : ℝ, predictiveDensity f Q y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
        ∫ y : ℝ, (∫ θ, f θ y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂Q) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_modelDensity_param Q hf_meas hf_nn hf_int1] with y _
    rw [predictiveDensity_apply, ← integral_smul_const]
  rw [hswap_smul, ← integral_integral_swap hprod_int]
  have hinner : ∀ θ, (∫ y : ℝ, f θ y • Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
      Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) *
        Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
    have hg := charFun_gaussianReal (μ := θ) (v := v) t
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv] at hg
    dsimp only [f]; rw [hg, ← Complex.exp_add]; congr 1; ring
  simp_rw [hinner]
  have hQ_cf := charFun_gaussianReal (μ := μ_n) (v := v_n) t
  rw [charFun_apply_real] at hQ_cf
  change (∫ θ, Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) *
    Complex.exp (↑t * ↑θ * Complex.I) ∂Q) = _
  rw [integral_const_mul]
  change Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) *
      (∫ θ, Complex.exp (↑t * ↑θ * Complex.I) ∂Q) = _
  have hQ_eq : ∫ θ, Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) ∂Q =
      Complex.exp ((t : ℂ) * (μ_n : ℂ) * Complex.I - (v_n : ℂ) * (t : ℂ) ^ 2 / 2) := by
    simpa [Complex.real_smul, mul_comm] using hQ_cf
  rw [hQ_eq, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Exact Tempered Normal Location Posterior Predictive Identity**: under `1 ≤ n`, `0 < σ₀`,
`0 < σ`, and `0 ≤ τ`, the posterior predictive equals
`gaussianReal μ_n (σ^2 + σ_n^2)`. -/
theorem predictiveMeasure_powerPosterior_normalLocation {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ σ τ : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    predictiveMeasure (volume : Measure ℝ)
        (fun θ ↦ gaussianPDFReal θ (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
          (normalLocationLikelihood y σ)) =
      gaussianReal (normalLocationPosteriorMean y μ₀ σ₀ σ τ)
        (NNReal.mk (σ ^ 2 + normalLocationPosteriorVar n τ σ σ₀)
          (add_nonneg (sq_nonneg σ)
            (normalLocationPosteriorVar_pos n hτ σ hσ₀.ne').le)) := by
  rw [powerPosterior_normalLocation_eq_gaussianReal hn y μ₀ hσ₀ hσ hτ,
    predictiveMeasure_gaussianReal_normalLocation _ _ hσ]
  congr 1

/-- Flat-prior limit of `normalLocationPosteriorVar`: as `σ₀ → ∞`, `σ_n^2 → σ^2 / (n * τ)`. -/
theorem tendsto_normalLocationPosteriorVar_flatPrior {n : ℕ} (hn : 1 ≤ n) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : σ ≠ 0) :
    Tendsto (fun σ₀ : ℝ ↦ normalLocationPosteriorVar n τ σ σ₀) atTop
      (nhds (σ ^ 2 / ((n : ℝ) * τ))) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : Tendsto (fun σ₀ : ℝ ↦ (1 : ℝ) / σ₀ ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hsum : Tendsto (fun σ₀ : ℝ ↦ (n : ℝ) * τ / σ ^ 2 + 1 / σ₀ ^ 2) atTop
      (nhds ((n : ℝ) * τ / σ ^ 2)) := by simpa using tendsto_const_nhds.add h0
  have hlim : ((n : ℝ) * τ / σ ^ 2)⁻¹ = σ ^ 2 / ((n : ℝ) * τ) := by
    field_simp [hn_pos.ne', hτ.ne', hσ]
  rw [← hlim]
  exact hsum.inv₀ (div_ne_zero (mul_ne_zero hn_pos.ne' hτ.ne') (pow_ne_zero 2 hσ))

/-- Flat-prior limit of `normalLocationPosteriorMean`: as `σ₀ → ∞`, `μ_n → sampleMean y`. -/
theorem tendsto_normalLocationPosteriorMean_flatPrior {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : σ ≠ 0) :
    Tendsto (fun σ₀ : ℝ ↦ normalLocationPosteriorMean y μ₀ σ₀ σ τ) atTop (nhds (sampleMean y)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : Tendsto (fun σ₀ : ℝ ↦ μ₀ / σ₀ ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun σ₀ : ℝ ↦ μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / σ ^ 2) atTop
      (nhds ((n : ℝ) * τ * sampleMean y / σ ^ 2)) := by simpa using h0.add tendsto_const_nhds
  have hmul := (tendsto_normalLocationPosteriorVar_flatPrior hn hτ hσ).mul h2
  have hlim : (σ ^ 2 / ((n : ℝ) * τ)) * ((n : ℝ) * τ * sampleMean y / σ ^ 2) = sampleMean y := by
    field_simp [hn_pos.ne', hτ.ne', hσ]
  simpa only [normalLocationPosteriorMean_def, hlim] using hmul

/-- Leave-one-out posterior variance $\sigma_{-i}^2 = ((n - 1)\tau/\sigma^2 + 1/\sigma_0^2)^{-1}$.
-/
noncomputable def normalLocationLooVar (n : ℕ) (τ σ σ₀ : ℝ) : ℝ :=
  normalLocationPosteriorVar (n - 1) τ σ σ₀

/-- Leave-one-out sample mean $\bar{y}_{-i} = (n - 1)^{-1} \sum_{j \ne i} y_j$. -/
noncomputable def normalLocationLooSampleMean {n : ℕ} (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, y j

/-- Leave-one-out posterior mean $\mu_{-i}$ obtained by omitting observation `i`. -/
noncomputable def normalLocationLooMean {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) (i : Fin n) : ℝ :=
  normalLocationLooVar n τ σ σ₀ *
    (μ₀ / σ₀ ^ 2 + ((n - 1 : ℕ) : ℝ) * τ * normalLocationLooSampleMean y i / σ ^ 2)

/-- Definitional unfolding of `normalLocationLooMean`. -/
theorem normalLocationLooMean_def {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) (i : Fin n) :
    normalLocationLooMean y μ₀ σ₀ σ τ i =
      normalLocationLooVar n τ σ σ₀ *
        (μ₀ / σ₀ ^ 2 + ((n - 1 : ℕ) : ℝ) * τ * normalLocationLooSampleMean y i / σ ^ 2) := by rfl

/-- Identification of `normalLocationLooMean` with `normalLocationPosteriorMean` on the `(n - 1)`-
element sample obtained by erasing `i` via `Fin.succAbove i`. -/
theorem normalLocationLooMean_eq_succAbove {n : ℕ} (y : Fin (n + 1) → ℝ) (μ₀ σ₀ σ τ : ℝ)
    (i : Fin (n + 1)) :
    normalLocationLooMean y μ₀ σ₀ σ τ i =
      normalLocationPosteriorMean (fun j : Fin n ↦ y (i.succAbove j)) μ₀ σ₀ σ τ := by
  rw [normalLocationLooMean_def, normalLocationPosteriorMean_def, normalLocationLooVar,
    Nat.add_sub_cancel]
  congr 1; congr 1; congr 1; congr 1
  rw [normalLocationLooSampleMean, sampleMean_def, Nat.add_sub_cancel]
  congr 1
  have h1 := Fin.sum_univ_succAbove (fun j : Fin (n + 1) ↦ y j) i
  have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin (n + 1) ↦ y j) (Finset.mem_univ i)
  linarith

/-- Leave-one-out expected log pointwise predictive density (`ELPD`) for the normal location model:
$\frac{1}{n} \sum_{i=1}^n \log \mathcal{N}(y_i;\, \mu_{-i}, \sigma^2 + \sigma_{-i}^2)$. -/
noncomputable def normalLocationLooElpd {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (gaussianPDFReal (normalLocationLooMean y μ₀ σ₀ σ τ i)
    (Real.toNNReal (σ ^ 2 + normalLocationLooVar n τ σ σ₀)) (y i))

/-- Definitional unfolding of `normalLocationLooElpd`. -/
theorem normalLocationLooElpd_def {n : ℕ} (y : Fin n → ℝ) (μ₀ σ₀ σ τ : ℝ) :
    normalLocationLooElpd y μ₀ σ₀ σ τ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (gaussianPDFReal (normalLocationLooMean y μ₀ σ₀ σ τ i)
        (Real.toNNReal (σ ^ 2 + normalLocationLooVar n τ σ σ₀)) (y i)) := by rfl

end NormalLocationConjugate

/-! ### 2. Exact Sample-Wise KL Divergence, Integrated Risk, and Unique Minimum at τ = 1 -/

section NormalLocationRiskAndOptimum

/-- Closed-form sample-wise predictive KL divergence
$d_{\mathrm{KL}}\{\mathcal{N}(0, 1); \mathcal{N}(\mu_n, 1 + \sigma_n^2)\}$ for the well-specified
normal location model ($\theta^\star = 0$, $\sigma = 1$). -/
noncomputable def normalLocationSampleKL (μn σn2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + σn2) + (1 + μn ^ 2) / (2 * (1 + σn2)) - (1 / 2 : ℝ)

/-- Definitional unfolding of `normalLocationSampleKL`. -/
theorem normalLocationSampleKL_def (μn σn2 : ℝ) :
    normalLocationSampleKL μn σn2 =
      (1 / 2 : ℝ) * Real.log (1 + σn2) + (1 + μn ^ 2) / (2 * (1 + σn2)) - (1 / 2 : ℝ) := by rfl

/-- Measure-theoretic KL equality identifying `klDiv (gaussianReal 0 1) p_n^(τ)` with
`ENNReal.ofReal (normalLocationSampleKL μ_n σ_n^2)` for `1 ≤ n`, `0 < σ₀`, `0 ≤ τ`, and `σ = 1`. -/
theorem klDiv_gaussianReal_zero_one_normalLocation {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ τ : ℝ} (hσ₀ : 0 < σ₀) (hτ : 0 ≤ τ) :
    InformationTheory.klDiv (gaussianReal 0 1)
        (predictiveMeasure (volume : Measure ℝ)
          (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
          (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
            (normalLocationLikelihood y 1))) =
      ENNReal.ofReal (normalLocationSampleKL (normalLocationPosteriorMean y μ₀ σ₀ 1 τ)
        (normalLocationPosteriorVar n τ 1 σ₀)) := by
  have hv_pos := normalLocationPosteriorVar_pos n hτ 1 hσ₀.ne'
  set σn2 := normalLocationPosteriorVar n τ 1 σ₀
  set μn := normalLocationPosteriorMean y μ₀ σ₀ 1 τ
  set vPred : ℝ≥0 := NNReal.mk (1 ^ 2 + σn2) (add_nonneg (sq_nonneg 1) hv_pos.le)
  have hvPred : vPred ≠ 0 := fun h ↦ by
    have h0 : 1 ^ 2 + σn2 = 0 := congrArg NNReal.toReal h
    linarith
  rw [predictiveMeasure_powerPosterior_normalLocation hn y μ₀ hσ₀ zero_lt_one hτ,
    InformationTheory.klDiv_gaussianReal 0 μn one_ne_zero hvPred]
  congr 1
  simp only [vPred, NNReal.coe_mk, NNReal.coe_one, one_pow, div_one, zero_sub, neg_sq]
  rw [normalLocationSampleKL_def]
  have h1 : 0 < 1 + σn2 := by linarith
  field_simp [h1.ne']

/-- Real-valued version of `klDiv_gaussianReal_zero_one_normalLocation`. -/
theorem toReal_klDiv_gaussianReal_zero_one_normalLocation {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ)
    (μ₀ : ℝ) {σ₀ τ : ℝ} (hσ₀ : 0 < σ₀) (hτ : 0 ≤ τ) :
    (InformationTheory.klDiv (gaussianReal 0 1)
        (predictiveMeasure (volume : Measure ℝ)
          (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
          (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
            (normalLocationLikelihood y 1)))).toReal =
      normalLocationSampleKL (normalLocationPosteriorMean y μ₀ σ₀ 1 τ)
        (normalLocationPosteriorVar n τ 1 σ₀) := by
  have hv_pos := normalLocationPosteriorVar_pos n hτ 1 hσ₀.ne'
  set σn2 := normalLocationPosteriorVar n τ 1 σ₀
  set μn := normalLocationPosteriorMean y μ₀ σ₀ 1 τ
  set vPred : ℝ≥0 := NNReal.mk (1 ^ 2 + σn2) (add_nonneg (sq_nonneg 1) hv_pos.le)
  have hvPred : vPred ≠ 0 := fun h ↦ by
    have h0 : 1 ^ 2 + σn2 = 0 := congrArg NNReal.toReal h
    linarith
  rw [predictiveMeasure_powerPosterior_normalLocation hn y μ₀ hσ₀ zero_lt_one hτ,
    InformationTheory.toReal_klDiv_gaussianReal 0 μn one_ne_zero hvPred]
  simp only [vPred, NNReal.coe_mk, NNReal.coe_one, one_pow, div_one, zero_sub, neg_sq]
  rw [normalLocationSampleKL_def]
  have h1 : 0 < 1 + σn2 := by linarith
  field_simp [h1.ne']

/-- Exact second moment of the sample mean $\mathbb{E}_{y_{1:n} \sim \mathcal{N}(0, 1)^{\otimes n}}
[\bar{y}_{1:n}^2] = n^{-1}$ for `1 ≤ n`. -/
theorem integral_sampleMean_sq_pi_gaussianReal {n : ℕ} (hn : 1 ≤ n) :
    ∫ y : Fin n → ℝ, sampleMean y ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      (n : ℝ)⁻¹ := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmem : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ y i) 2 P := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
  have hint_sq : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ y i ^ 2) P :=
    fun i ↦ (hmem i).integrable_sq
  have hmean0 : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    have hcomp : ∫ y : Fin n → ℝ, y i ∂P =
        ∫ x : ℝ, x ∂(Measure.map (Function.eval i) P) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        measurable_id.aestronglyMeasurable (μ := P)).symm
    rw [hcomp, hmp.map_eq]
    simpa only [id_eq] using integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hdiag : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ^ 2 ∂P = 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at hv
    have hcomp : ∫ y : Fin n → ℝ, y i ^ 2 ∂P =
        ∫ x : ℝ, x ^ 2 ∂(Measure.map (Function.eval i) P) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        ((continuous_pow 2).measurable.aestronglyMeasurable) (μ := P)).symm
    rw [hcomp, hmp.map_eq, hv]
  have hcross : ∀ i j : Fin n, i ≠ j → Integrable (fun y : Fin n → ℝ ↦ y i * y j) P ∧
      ∫ y : Fin n → ℝ, y i * y j ∂P = 0 := fun i j hij ↦ by
    have hij_indep : (fun y : Fin n → ℝ ↦ y i) ⟂ᵢ[P] (fun y : Fin n → ℝ ↦ y j) :=
      hind.indepFun hij
    have hint_i := (hmem i).integrable one_le_two
    have hint_j := (hmem j).integrable one_le_two
    have hprod := (hmem i).integrable_mul (hmem j)
    have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral
      (μ := P) (X := fun y : Fin n → ℝ ↦ y i) (Y := fun y : Fin n → ℝ ↦ y j)
      hij_indep hint_i.aestronglyMeasurable hint_j.aestronglyMeasurable
    rw [hmean0 i, hmean0 j, mul_zero] at hmul
    exact ⟨hprod, hmul⟩
  have hsum_sq : ∀ y : Fin n → ℝ, (∑ i : Fin n, y i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, y i * y j :=
    fun y ↦ by rw [sq, Finset.sum_mul_sum]
  have hint_double : ∫ y : Fin n → ℝ, (∑ i : Fin n, ∑ j : Fin n, y i * y j) ∂P = (n : ℝ) := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [sq] using hint_sq i
      · exact (hcross i j hij).1]
    have hinner : ∀ i : Fin n, (∫ y : Fin n → ℝ, ∑ j : Fin n, y i * y j ∂P) = 1 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simpa only [sq] using hint_sq i
        · exact (hcross i j hij).1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hother : ∑ j ∈ Finset.univ.erase i, ∫ y : Fin n → ℝ, y i * y j ∂P = 0 :=
        Finset.sum_eq_zero fun j hj ↦ (hcross i j (Finset.ne_of_mem_erase hj).symm).2
      rw [hother, add_zero]; simpa only [sq] using hdiag i
    simp [hinner]
  have hsm_sq : (fun y : Fin n → ℝ ↦ sampleMean y ^ 2) =
      fun y ↦ ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, y i * y j := by
    ext y; rw [sampleMean_def, mul_pow, hsum_sq y]
  rw [hsm_sq, integral_const_mul, hint_double]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  field_simp [hn_ne]

/-- Exact mean of `sampleMean` under $\mathcal{N}(0, 1)^{\otimes n}$ is zero. -/
theorem integral_sampleMean_pi_gaussianReal (n : ℕ) :
    ∫ y : Fin n → ℝ, sampleMean y ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0 := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hint_i : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ y i) P := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    exact ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).integrable one_le_two
  have hmean0 : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    have hcomp : ∫ y : Fin n → ℝ, y i ∂P =
        ∫ x : ℝ, x ∂(Measure.map (Function.eval i) P) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        measurable_id.aestronglyMeasurable (μ := P)).symm
    rw [hcomp, hmp.map_eq]
    simpa only [id_eq] using integral_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  simp_rw [sampleMean_def, integral_const_mul]
  rw [integral_finsetSum _ fun i _ ↦ hint_i i]
  simp [hmean0]

/-- Analytical integrated KL risk
$\mathrm{risk}(\tau) = \mathbb{E}_{y_{1:n} \sim \mathcal{N}(0, 1)^{\otimes n}}[
d_{\mathrm{KL}}\{\mathcal{N}(0, 1); p_n^{(\tau)}(\cdot \mid y_{1:n})\}]$
for prior $\mathcal{N}(0, \sigma_0^2)$, likelihood scale $\sigma = 1$, and $1 \le n$. -/
noncomputable def normalLocationRisk (n : ℕ) (τ σ₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar n τ 1 σ₀) +
    (1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) /
      (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)) - (1 / 2 : ℝ)

/-- Definitional unfolding of `normalLocationRisk`. -/
theorem normalLocationRisk_def (n : ℕ) (τ σ₀ : ℝ) :
    normalLocationRisk n τ σ₀ =
      (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar n τ 1 σ₀) +
        (1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) /
          (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)) - (1 / 2 : ℝ) := by rfl

/-- When `μ₀ = 0`, the integrated risk under $y_{1:n} \sim \mathcal{N}(0, 1)^{\otimes n}$ equals
`normalLocationRisk n τ σ₀`, and when `μ₀` is arbitrary it carries the bias term
`μ₀^2 * σ_n^4 / (2 * σ₀^4 * (1 + σ_n^2))`. -/
theorem integral_normalLocationSampleKL_eq_risk {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {σ₀ τ : ℝ}
    (hσ₀ : 0 < σ₀) (hτ : 0 ≤ τ) :
    (∫ y : Fin n → ℝ,
        (InformationTheory.klDiv (gaussianReal 0 1)
          (predictiveMeasure (volume : Measure ℝ)
            (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
            (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
              (normalLocationLikelihood y 1)))).toReal
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      normalLocationRisk n τ σ₀ +
        (normalLocationPosteriorVar n τ 1 σ₀ * (μ₀ / σ₀ ^ 2)) ^ 2 /
          (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  set σn2 := normalLocationPosteriorVar n τ 1 σ₀
  set a := σn2 * (μ₀ / σ₀ ^ 2)
  set b := σn2 * ((n : ℝ) * τ)
  have hint1 : Integrable (fun y : Fin n → ℝ ↦ sampleMean y) P := by
    rw [show (fun y : Fin n → ℝ ↦ sampleMean y) =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i from funext sampleMean_def]
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
    exact ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).integrable one_le_two
  have hint2 : Integrable (fun y : Fin n → ℝ ↦ sampleMean y ^ 2) P := by
    have hsm : MemLp (fun y : Fin n → ℝ ↦ sampleMean y) 2 P := by
      have hsum_mem : MemLp (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) 2 P :=
        memLp_finsetSum Finset.univ (p := (2 : ℝ≥0∞)) fun i _ ↦ by
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
          exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
      have hsm_eq : (fun y : Fin n → ℝ ↦ sampleMean y) =
          fun y ↦ (n : ℝ)⁻¹ • (∑ i : Fin n, y i) := by
        ext y; rw [sampleMean_def, smul_eq_mul]
      rw [hsm_eq]
      exact hsum_mem.const_smul ((n : ℝ)⁻¹)
    exact hsm.integrable_sq
  have hμn_eq : ∀ y : Fin n → ℝ, normalLocationPosteriorMean y μ₀ σ₀ 1 τ = a + b * sampleMean y :=
    fun y ↦ by
      rw [normalLocationPosteriorMean_def]
      change σn2 * (μ₀ / σ₀ ^ 2 + (n : ℝ) * τ * sampleMean y / 1 ^ 2) = a + b * sampleMean y
      rw [one_pow, div_one]; dsimp only [a, b]; ring
  have hkl_eq : ∀ y : Fin n → ℝ,
      (InformationTheory.klDiv (gaussianReal 0 1)
        (predictiveMeasure (volume : Measure ℝ)
          (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
          (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
            (normalLocationLikelihood y 1)))).toReal =
      ((1 / 2 : ℝ) * Real.log (1 + σn2) + 1 / (2 * (1 + σn2)) - (1 / 2 : ℝ) +
        a ^ 2 / (2 * (1 + σn2))) +
        ((2 * a * b) / (2 * (1 + σn2))) * sampleMean y +
        (b ^ 2 / (2 * (1 + σn2))) * sampleMean y ^ 2 := fun y ↦ by
    rw [toReal_klDiv_gaussianReal_zero_one_normalLocation hn y μ₀ hσ₀ hτ,
      normalLocationSampleKL_def, hμn_eq y]
    change (1 / 2 : ℝ) * Real.log (1 + σn2) + (1 + (a + b * sampleMean y) ^ 2) / (2 * (1 + σn2)) -
      1 / 2 = _
    have hden : 2 * (1 + σn2) ≠ 0 :=
      (by linarith [normalLocationPosteriorVar_pos n hτ 1 hσ₀.ne'] : 0 < 2 * (1 + σn2)).ne'
    field_simp [hden]; ring
  let c0 : ℝ := (1 / 2 : ℝ) * Real.log (1 + σn2) + 1 / (2 * (1 + σn2)) - (1 / 2 : ℝ) +
    a ^ 2 / (2 * (1 + σn2))
  have hint_c : Integrable (fun _ : Fin n → ℝ ↦ c0) P := integrable_const _
  have hrewrite :
      (fun y : Fin n → ℝ ↦
        (InformationTheory.klDiv (gaussianReal 0 1)
          (predictiveMeasure (volume : Measure ℝ)
            (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
            (powerPosterior (gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
              (normalLocationLikelihood y 1)))).toReal) =
      (fun y ↦ (c0 + (2 * a * b / (2 * (1 + σn2))) * sampleMean y) +
        (b ^ 2 / (2 * (1 + σn2))) * sampleMean y ^ 2) := funext hkl_eq
  rw [hrewrite]
  have hint_l : Integrable
      (fun y : Fin n → ℝ ↦ c0 + (2 * a * b / (2 * (1 + σn2))) * sampleMean y) P :=
    hint_c.add (hint1.const_mul _)
  rw [integral_add hint_l (hint2.const_mul _), integral_add hint_c (hint1.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_sampleMean_pi_gaussianReal, mul_zero, add_zero,
    integral_const_mul, integral_sampleMean_sq_pi_gaussianReal hn]
  have hden : 2 * (1 + σn2) ≠ 0 :=
    (by linarith [normalLocationPosteriorVar_pos n hτ 1 hσ₀.ne'] : 0 < 2 * (1 + σn2)).ne'
  rw [normalLocationRisk_def]
  change c0 + b ^ 2 / (2 * (1 + σn2)) * (n : ℝ)⁻¹ =
    ((1 / 2 : ℝ) * Real.log (1 + σn2) +
      (1 + (n : ℝ) * τ ^ 2 * σn2 ^ 2) / (2 * (1 + σn2)) - 1 / 2) +
      a ^ 2 / (2 * (1 + σn2))
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  dsimp only [c0, b]; field_simp [hden, hn_ne]; ring

/-- At `μ₀ = 0`, the expected predictive KL divergence under $\mathcal{N}(0, 1)^{\otimes n}$ equals
`normalLocationRisk n τ σ₀`. -/
theorem integral_normalLocationSampleKL_centered {n : ℕ} (hn : 1 ≤ n) {σ₀ τ : ℝ} (hσ₀ : 0 < σ₀)
    (hτ : 0 ≤ τ) :
    (∫ y : Fin n → ℝ,
        (InformationTheory.klDiv (gaussianReal 0 1)
          (predictiveMeasure (volume : Measure ℝ)
            (fun θ ↦ gaussianPDFReal θ (NNReal.mk (1 ^ 2) (sq_nonneg 1)))
            (powerPosterior (gaussianReal 0 (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))) τ
              (normalLocationLikelihood y 1)))).toReal
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      normalLocationRisk n τ σ₀ := by
  have h := integral_normalLocationSampleKL_eq_risk hn 0 hσ₀ hτ
  simpa using h

/-- Flat-prior normal-location integrated KL risk:
$\mathrm{risk}_{\mathrm{flat}}(\tau, n) = \frac{1}{2}\log(1 + (n\tau)^{-1}) +
\frac{1 + n^{-1}}{2(1 + (n\tau)^{-1})} - \frac{1}{2}$. -/
noncomputable def normalLocationFlatRisk (n : ℕ) (τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * τ)⁻¹) +
    (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹)) - (1 / 2 : ℝ)

/-- Definitional unfolding of `normalLocationFlatRisk`. -/
theorem normalLocationFlatRisk_def (n : ℕ) (τ : ℝ) :
    normalLocationFlatRisk n τ =
      (1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * τ)⁻¹) +
        (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹)) - (1 / 2 : ℝ) := by rfl

/-- Flat-prior limit of `normalLocationRisk`: as $\sigma_0 \to \infty$, `normalLocationRisk n τ σ₀`
converges to `normalLocationFlatRisk n τ`. -/
theorem tendsto_normalLocationRisk_flatPrior {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun σ₀ : ℝ ↦ normalLocationRisk n τ σ₀) atTop
      (nhds (normalLocationFlatRisk n τ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvar : Tendsto (fun σ₀ : ℝ ↦ normalLocationPosteriorVar n τ 1 σ₀) atTop
      (nhds (((n : ℝ) * τ)⁻¹)) := by
    have h := tendsto_normalLocationPosteriorVar_flatPrior hn hτ one_ne_zero
    simpa [one_div] using h
  have h1 : 0 < 1 + ((n : ℝ) * τ)⁻¹ := by positivity
  have hlog :
      Tendsto (fun σ₀ : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar n τ 1 σ₀))
        atTop (nhds ((1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * τ)⁻¹))) :=
    ((Real.continuousAt_log h1.ne').tendsto.comp (tendsto_const_nhds.add hvar)).const_mul _
  have hnum : Tendsto (fun σ₀ : ℝ ↦ 1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2)
      atTop (nhds (1 + (n : ℝ) * τ ^ 2 * (((n : ℝ) * τ)⁻¹) ^ 2)) :=
    tendsto_const_nhds.add ((hvar.pow 2).const_mul _)
  have hden : Tendsto (fun σ₀ : ℝ ↦ 2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)) atTop
      (nhds (2 * (1 + ((n : ℝ) * τ)⁻¹))) :=
    (tendsto_const_nhds.add hvar).const_mul 2
  have hfrac : Tendsto
      (fun σ₀ : ℝ ↦ (1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) /
        (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)))
      atTop (nhds ((1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹)))) := by
    have hq := hnum.div hden (by positivity)
    have hfrac_id : (1 + (n : ℝ) * τ ^ 2 * (((n : ℝ) * τ)⁻¹) ^ 2) / (2 * (1 + ((n : ℝ) * τ)⁻¹)) =
        (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹)) := by
      congr 1; have := hn_pos.ne'; have := hτ.ne'; field_simp
    rw [hfrac_id] at hq
    exact hq
  exact (hlog.add hfrac).sub tendsto_const_nhds

/-- Exact derivative of `normalLocationFlatRisk n` wrt `τ` at any `0 < τ` and `1 ≤ n`:
`((τ - 1) / (2 * n ^ 2)) / (τ * (τ + n⁻¹) ^ 2)`. -/
theorem hasDerivAt_normalLocationFlatRisk {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (normalLocationFlatRisk n)
      (((τ - 1) / (2 * (n : ℝ) ^ 2)) / (τ * (τ + (n : ℝ)⁻¹) ^ 2)) τ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hg_pos : 0 < 1 + ((n : ℝ) * τ)⁻¹ := by positivity
  have hg : HasDerivAt (fun t : ℝ ↦ 1 + ((n : ℝ) * t)⁻¹) (-((n : ℝ) * τ ^ 2)⁻¹) τ := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) ((n : ℝ) * 1) τ :=
      (hasDerivAt_id τ).const_mul (n : ℝ)
    have hinv := hmul.inv (mul_ne_zero hn_ne hτ_ne)
    convert hinv.const_add 1 using 1
    field_simp [hn_ne, hτ_ne]
  have hlog : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * t)⁻¹))
      ((1 / 2 : ℝ) * (-((n : ℝ) * τ ^ 2)⁻¹ / (1 + ((n : ℝ) * τ)⁻¹))) τ :=
    ((hg.log hg_pos.ne').const_mul (1 / 2 : ℝ))
  have hfrac : HasDerivAt (fun t : ℝ ↦ (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * t)⁻¹)))
      ((1 + (n : ℝ)⁻¹) * (-(2 * -((n : ℝ) * τ ^ 2)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹)) ^ 2)) τ := by
    have hden := hg.const_mul (2 : ℝ)
    have hden_ne : 2 * (1 + ((n : ℝ) * τ)⁻¹) ≠ 0 :=
      (by positivity : 0 < 2 * (1 + ((n : ℝ) * τ)⁻¹)).ne'
    simpa [div_eq_mul_inv] using (hden.inv hden_ne).const_mul (1 + (n : ℝ)⁻¹)
  have hsum := (hlog.add hfrac).sub (hasDerivAt_const τ (1 / 2 : ℝ))
  convert hsum using 1
  · ext t; exact normalLocationFlatRisk_def n t
  · have h1 : 1 + ((n : ℝ) * τ)⁻¹ = ((n : ℝ) * τ + 1) / ((n : ℝ) * τ) := by
      field_simp [hn_ne, hτ_ne]
    have h2 : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / (n : ℝ) := by field_simp [hn_ne]
    have h3 : τ + (n : ℝ)⁻¹ = ((n : ℝ) * τ + 1) / (n : ℝ) := by field_simp [hn_ne]
    have hnt_ne : (n : ℝ) * τ + 1 ≠ 0 := by positivity
    rw [h1, h2, h3]
    field_simp [hn_ne, hτ_ne, hnt_ne]
    ring

/-- `normalLocationFlatRisk n` is strictly decreasing on `(0, 1]` for `1 ≤ n`. -/
theorem normalLocationFlatRisk_strictAntiOn {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (normalLocationFlatRisk n) (Ioc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ (fun τ hτ ↦ ?_)
  · intro τ hτ; exact (hasDerivAt_normalLocationFlatRisk hn hτ.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hτ
    have hτ_pos : 0 < τ := hτ.1
    have hτ_lt1 : τ < 1 := hτ.2
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [(hasDerivAt_normalLocationFlatRisk hn hτ_pos).deriv]
    exact div_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by linarith) (by positivity)) (by positivity)

/-- `normalLocationFlatRisk n` is strictly increasing on `[1, ∞)` for `1 ≤ n`. -/
theorem normalLocationFlatRisk_strictMonoOn {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (normalLocationFlatRisk n) (Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ (fun τ hτ ↦ ?_)
  · intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
    exact (hasDerivAt_normalLocationFlatRisk hn hτ_pos).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hτ
    have hτ_gt1 : 1 < τ := hτ
    have hτ_pos : 0 < τ := lt_trans zero_lt_one hτ_gt1
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [(hasDerivAt_normalLocationFlatRisk hn hτ_pos).deriv]
    exact div_pos (div_pos (by linarith) (by positivity)) (by positivity)

/-- **Unique global optimality of $\tau = 1$ (untempered Bayes) for `normalLocationFlatRisk`**:
for every `1 ≤ n` and every `0 < τ`, `normalLocationFlatRisk n 1 ≤ normalLocationFlatRisk n τ`,
with equality if and only if `τ = 1`. -/
theorem normalLocationFlatRisk_one_le {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    normalLocationFlatRisk n 1 ≤ normalLocationFlatRisk n τ ∧
      (normalLocationFlatRisk n 1 = normalLocationFlatRisk n τ ↔ τ = 1) := by
  rcases lt_trichotomy τ 1 with hlt | rfl | hgt
  · have hlt_f := (normalLocationFlatRisk_strictAntiOn hn) ⟨hτ, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
    exact ⟨hlt_f.le, ⟨fun heq ↦ absurd heq.symm hlt_f.ne', fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt_f := (normalLocationFlatRisk_strictMonoOn hn) le_rfl hgt.le hgt
    exact ⟨hlt_f.le, ⟨fun heq ↦ absurd heq hlt_f.ne, fun h ↦ absurd h hgt.ne'⟩⟩

/-- Uniform-over-temperature vanishing of `normalLocationFlatRisk n τ` on any compact positive
interval `Icc τMin τMax` (`0 < τMin ≤ τMax`):
`sup_{τ ∈ [τMin, τMax]} normalLocationFlatRisk n τ → 0` as `n → ∞`. -/
theorem tendsto_normalLocationFlatRisk_uniform {τMin τMax : ℝ} (hτMin : 0 < τMin)
    (hτ_le : τMin ≤ τMax) :
    Tendsto (fun n : ℕ ↦ ⨆ τ ∈ Icc τMin τMax, normalLocationFlatRisk n τ) atTop (nhds 0) ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
        0 ≤ normalLocationFlatRisk n τ ∧
          normalLocationFlatRisk n τ ≤
            max (normalLocationFlatRisk n τMin) (normalLocationFlatRisk n τMax) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpoint : ∀ {τ : ℝ}, 0 < τ →
      Tendsto (fun n : ℕ ↦ normalLocationFlatRisk n τ) atTop (nhds 0) :=
    fun {τ} hτ ↦ by
      have hnt : Tendsto (fun n : ℕ ↦ ((n : ℝ) * τ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (hnat.atTop_mul_const hτ)
      have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have hlog : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * τ)⁻¹)) atTop
          (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) * τ)⁻¹) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add hnt
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1)).const_mul
          (1 / 2 : ℝ)
        simpa using h
      have hfrac : Tendsto
          (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹))) atTop
          (nhds (1 / 2 : ℝ)) := by
        have hnum : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add hn1
        have hden : Tendsto (fun n : ℕ ↦ 2 * (1 + ((n : ℝ) * τ)⁻¹)) atTop
            (nhds (2 * (1 + 0))) := (tendsto_const_nhds.add hnt).const_mul 2
        have h := hnum.div hden (by norm_num)
        change Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * τ)⁻¹))) atTop
          (nhds ((1 + 0) / (2 * (1 + 0)))) at h
        simpa [one_div] using h
      have htot := (hlog.add hfrac).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      simpa only [normalLocationFlatRisk_def, zero_add, sub_self] using htot
  have hmax_lim : Tendsto (fun n : ℕ ↦
      max (normalLocationFlatRisk n τMin) (normalLocationFlatRisk n τMax)) atTop (nhds 0) := by
    simpa using (hpoint hτMin).max (hpoint (lt_of_lt_of_le hτMin hτ_le))
  have hbound : ∀ {n : ℕ}, 1 ≤ n → ∀ {τ : ℝ}, τ ∈ Icc τMin τMax →
      0 ≤ normalLocationFlatRisk n τ ∧
        normalLocationFlatRisk n τ ≤
          max (normalLocationFlatRisk n τMin) (normalLocationFlatRisk n τMax) := by
    intro n hn τ hτ
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hτ_pos : 0 < τ := lt_of_lt_of_le hτMin hτ.1
    have hnn : 0 ≤ normalLocationFlatRisk n τ := by
      have h1 := (normalLocationFlatRisk_one_le hn hτ_pos).1
      rw [normalLocationFlatRisk_def, mul_one] at h1
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (n : ℝ)⁻¹) +
          (1 + (n : ℝ)⁻¹) / (2 * (1 + (n : ℝ)⁻¹)) - 1 / 2 := by
        have hdiv : (1 + (n : ℝ)⁻¹) / (2 * (1 + (n : ℝ)⁻¹)) = 1 / 2 := by
          have : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
          field_simp
        rw [hdiv]
        have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ)⁻¹) :=
          Real.log_nonneg (by linarith [inv_nonneg.mpr hn_pos.le])
        linarith
      exact hnonneg.trans h1
    refine ⟨hnn, ?_⟩
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · have hle : normalLocationFlatRisk n τ ≤ normalLocationFlatRisk n τMin := by
        rcases hτ.1.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact ((normalLocationFlatRisk_strictAntiOn hn) ⟨hτMin, hτ1.trans' hτ.1⟩
            ⟨hτ_pos, hτ1⟩ hlt).le
      exact hle.trans (le_max_left _ _)
    · have hle : normalLocationFlatRisk n τ ≤ normalLocationFlatRisk n τMax := by
        rcases hτ.2.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact ((normalLocationFlatRisk_strictMonoOn hn) hτ1.le
            (hτ1.le.trans hτ.2) hlt).le
      exact hle.trans (le_max_right _ _)
  refine ⟨?_, @hbound⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ⟨hnn, hle⟩ := hbound hn ⟨le_rfl, hτ_le⟩
    have hbdd : BddAbove
        (Set.range fun τ ↦ ⨆ (_ : τ ∈ Icc τMin τMax), normalLocationFlatRisk n τ) :=
      ⟨max (normalLocationFlatRisk n τMin) (normalLocationFlatRisk n τMax), by
        rintro _ ⟨τ, rfl⟩
        by_cases hτ : τ ∈ Icc τMin τMax
        · simpa [hτ] using (hbound hn hτ).2
        · simpa [hτ] using hnn.trans hle⟩
    exact hnn.trans (le_ciSup_of_le hbdd τMin (by simp [hτ_le]))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine ciSup_le fun τ ↦ ?_
    by_cases hτ : τ ∈ Icc τMin τMax
    · simpa [hτ] using (hbound hn hτ).2
    · have ⟨hnn, hle⟩ := hbound hn ⟨le_rfl, hτ_le⟩
      simpa [hτ] using hnn.trans hle

end NormalLocationRiskAndOptimum

/-! ### 3. Pre-Asymptotic Tempering Benefits and Coarsened Posteriors -/

section PreAsymptoticAndCoarsening

/-- **Pre-asymptotic small-sample tempering derivative at $\tau = 0$**: under centered prior
$\mathcal{N}(0, \sigma_0^2)$, differentiating `normalLocationRisk n · σ₀` wrt $\tau$ at $\tau = 0$
yields `-n * σ₀ ^ 6 / (2 * (1 + σ₀ ^ 2) ^ 2) < 0`. -/
theorem hasDerivAt_normalLocationRisk_zero {n : ℕ} (hn : 1 ≤ n) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasDerivAt (fun τ : ℝ ↦ normalLocationRisk n τ σ₀)
      (-(n : ℝ) * σ₀ ^ 6 / (2 * (1 + σ₀ ^ 2) ^ 2)) 0 := by
  have hv₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hd_den : HasDerivAt (fun τ : ℝ ↦ (n : ℝ) * τ / 1 ^ 2 + 1 / σ₀ ^ 2) (n : ℝ) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (n : ℝ) * τ / 1 ^ 2) ((n : ℝ) * 1 / 1 ^ 2) 0 :=
      ((hasDerivAt_id 0).const_mul (n : ℝ)).div_const (1 ^ 2)
    simpa using h1.add_const (1 / σ₀ ^ 2)
  have hd_v : HasDerivAt (fun τ : ℝ ↦ normalLocationPosteriorVar n τ 1 σ₀)
      (-(n : ℝ) * σ₀ ^ 4) 0 := by
    have hden0 : (n : ℝ) * 0 / 1 ^ 2 + 1 / σ₀ ^ 2 ≠ 0 := by positivity
    have hi := hd_den.inv hden0
    convert hi using 1
    · ext τ; exact normalLocationPosteriorVar_def n τ 1 σ₀
    · simp only [mul_zero, zero_div, zero_add, one_div]
      field_simp
  have hv0 : normalLocationPosteriorVar n 0 1 σ₀ = σ₀ ^ 2 :=
    normalLocationPosteriorVar_zero_temp n 1 σ₀
  have h1v0_ne : 1 + normalLocationPosteriorVar n 0 1 σ₀ ≠ 0 := by rw [hv0]; positivity
  have hlog : HasDerivAt
      (fun τ : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar n τ 1 σ₀))
      ((1 / 2 : ℝ) * ((-(n : ℝ) * σ₀ ^ 4) / (1 + σ₀ ^ 2))) 0 := by
    have h := ((hd_v.const_add 1).log h1v0_ne).const_mul (1 / 2 : ℝ)
    simpa [hv0] using h
  have hsq_num : HasDerivAt
      (fun τ : ℝ ↦ 1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) 0 0 := by
    have ht2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * 0) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).pow 2
      change HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (↑2 * id 0 ^ (2 - 1) * 1) 0 at h
      simpa using h
    have hprod := (ht2.const_mul (n : ℝ)).mul (hd_v.pow 2)
    simpa [normalLocationPosteriorVar_zero_temp] using hprod.const_add 1
  have hden2 : HasDerivAt (fun τ : ℝ ↦ 2 * (1 + normalLocationPosteriorVar n τ 1 σ₀))
      (2 * (-(n : ℝ) * σ₀ ^ 4)) 0 := (hd_v.const_add 1).const_mul 2
  have hfrac := hsq_num.div hden2 (by rw [hv0]; positivity)
  have htot := (hlog.add hfrac).sub (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ))
  convert htot using 1
  · ext τ; exact normalLocationRisk_def n τ σ₀
  · rw [hv0]
    have h1 : 1 + σ₀ ^ 2 ≠ 0 := by positivity
    field_simp [h1]; ring

/-- For any centered prior variance $\sigma_0^2 > 0$ and any sample size `n ≥ 1`, sufficiently
small positive temperatures $\tau > 0$ strictly improve upon the prior predictive $\tau = 0$. -/
theorem normalLocationRisk_strictly_improves_zero_temp {n : ℕ} (hn : 1 ≤ n) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) :
    ∀ᶠ τ in nhdsWithin (0 : ℝ) (Ioi 0), normalLocationRisk n τ σ₀ < normalLocationRisk n 0 σ₀ := by
  have hd := hasDerivAt_normalLocationRisk_zero hn hσ₀
  have hneg : -(n : ℝ) * σ₀ ^ 6 / (2 * (1 + σ₀ ^ 2) ^ 2) < 0 := by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hσ₀ 6]) (by positivity)
  have hnhds : Tendsto (slope (fun τ : ℝ ↦ normalLocationRisk n τ σ₀) 0) (nhdsWithin 0 (Ioi 0))
      (nhds (-(n : ℝ) * σ₀ ^ 6 / (2 * (1 + σ₀ ^ 2) ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ h.ne')
  filter_upwards [hnhds.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with τ hτ_sl hτ_pos
  have hdiv : (normalLocationRisk n τ σ₀ - normalLocationRisk n 0 σ₀) / τ < 0 := by
    simpa [slope_def_field] using hτ_sl
  have hτ_gt : 0 < τ := mem_Ioi.mp hτ_pos
  have hsub : normalLocationRisk n τ σ₀ - normalLocationRisk n 0 σ₀ < 0 := by
    by_contra! hge
    have hnn : 0 ≤ (normalLocationRisk n τ σ₀ - normalLocationRisk n 0 σ₀) / τ :=
      div_nonneg hge hτ_gt.le
    linarith
  linarith

/-- For the well-centered tight prior $\pi(\theta) = \mathcal{N}(0, 0.25^2)$ at small sample sizes
`n = 1` and `n = 5`, tempered inference with $\tau = 0.1$ strictly outperforms untempered Bayes
($\tau = 1$) in Kullback–Leibler predictive risk, whereas as $n \to \infty$ the risk vanishes for
every fixed $\tau > 0$. -/
theorem normalLocationRisk_tempered_lt_one_benchmark :
    normalLocationRisk 1 (1 / 10 : ℝ) (1 / 4 : ℝ) < normalLocationRisk 1 1 (1 / 4 : ℝ) ∧
    normalLocationRisk 5 (1 / 10 : ℝ) (1 / 4 : ℝ) < normalLocationRisk 5 1 (1 / 4 : ℝ) ∧
    ∀ {τ σ₀ : ℝ}, 0 < τ → 0 < σ₀ →
      Tendsto (fun n : ℕ ↦ normalLocationRisk n τ σ₀) atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hv01 : normalLocationPosteriorVar 1 (1 / 10 : ℝ) 1 (1 / 4 : ℝ) = 10 / 161 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    have hv1 : normalLocationPosteriorVar 1 1 1 (1 / 4 : ℝ) = 1 / 17 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    rw [normalLocationRisk_def, normalLocationRisk_def, hv01, hv1]
    have hlog_diff : Real.log (1 + (10 / 161 : ℝ)) - Real.log (1 + (1 / 17 : ℝ)) ≤ 9 / 2898 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have hdiv : (1 + (10 / 161 : ℝ)) / (1 + (1 / 17 : ℝ)) = 1 + 9 / 2898 := by norm_num
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast; linarith [hlog_diff]
  · have hv01 : normalLocationPosteriorVar 5 (1 / 10 : ℝ) 1 (1 / 4 : ℝ) = 2 / 33 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    have hv1 : normalLocationPosteriorVar 5 1 1 (1 / 4 : ℝ) = 1 / 21 := by
      rw [normalLocationPosteriorVar_def]; norm_num
    rw [normalLocationRisk_def, normalLocationRisk_def, hv01, hv1]
    have hlog_diff : Real.log (1 + (2 / 33 : ℝ)) - Real.log (1 + (1 / 21 : ℝ)) ≤ 9 / 726 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have hdiv : (1 + (2 / 33 : ℝ)) / (1 + (1 / 21 : ℝ)) = 1 + 9 / 726 := by norm_num
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast; linarith [hlog_diff]
  · intro τ σ₀ hτ hσ₀
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hvar : Tendsto (fun n : ℕ ↦ normalLocationPosteriorVar n τ 1 σ₀) atTop (nhds 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ) atTop atTop := hnat.atTop_mul_const hτ
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ / (1 : ℝ) ^ 2) atTop atTop := by
        simpa using hmul
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ / (1 : ℝ) ^ 2 + 1 / σ₀ ^ 2) atTop atTop :=
        hdiv.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hden
    have hquad : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2)
        atTop (nhds 0) := by
      have hsub : ∀ n : ℕ, 1 ≤ n →
          0 ≤ (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2 ∧
            (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2 ≤ ((n : ℝ))⁻¹ := by
        intro n hn
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        have hv_pos := normalLocationPosteriorVar_pos n hτ.le 1 hσ₀.ne'
        refine ⟨by positivity, ?_⟩
        have hle_inv : normalLocationPosteriorVar n τ 1 σ₀ ≤ ((n : ℝ) * τ)⁻¹ := by
          rw [normalLocationPosteriorVar_def]
          exact inv_anti₀ (mul_pos hn_pos hτ)
            (by have : 0 < 1 / σ₀ ^ 2 := by positivity
                simp only [one_pow, div_one]; linarith)
        have hsq : normalLocationPosteriorVar n τ 1 σ₀ ^ 2 ≤ (((n : ℝ) * τ)⁻¹) ^ 2 :=
          pow_le_pow_left₀ hv_pos.le hle_inv 2
        calc (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2
            ≤ (n : ℝ) * τ ^ 2 * (((n : ℝ) * τ)⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (n : ℝ)⁻¹ := by have := hn_pos.ne'; have := hτ.ne'; field_simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp hnat) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (hsub n hn).1
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (hsub n hn).2
    have hlog : Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + normalLocationPosteriorVar n τ 1 σ₀))
        atTop (nhds 0) := by
      have h1 :
          Tendsto (fun n : ℕ ↦ 1 + normalLocationPosteriorVar n τ 1 σ₀) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hvar
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1)).const_mul
        (1 / 2 : ℝ)
    have hfrac : Tendsto
        (fun n : ℕ ↦ (1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) /
          (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀))) atTop (nhds (1 / 2 : ℝ)) := by
      have hnum :
          Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2)
            atTop (nhds (1 + 0)) := tendsto_const_nhds.add hquad
      have hden : Tendsto (fun n : ℕ ↦ 2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)) atTop
          (nhds (2 * (1 + 0))) := (tendsto_const_nhds.add hvar).const_mul 2
      have h := hnum.div hden (by norm_num)
      change Tendsto
          (fun n : ℕ ↦ (1 + (n : ℝ) * τ ^ 2 * normalLocationPosteriorVar n τ 1 σ₀ ^ 2) /
            (2 * (1 + normalLocationPosteriorVar n τ 1 σ₀)))
          atTop (nhds ((1 + 0) / (2 * (1 + 0)))) at h
      simpa [one_div] using h
    have htot := (hlog.add hfrac).sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa only [normalLocationRisk_def, zero_add, sub_self] using htot

/-- Coarsened-posterior inverse-sample-size temperature schedule
$\tau_n(\alpha) = \alpha / (\alpha + n)$. -/
noncomputable def coarsenedTemp (α : ℝ) (n : ℕ) : ℝ := α / (α + (n : ℝ))

/-- Definitional unfolding of `coarsenedTemp`. -/
theorem coarsenedTemp_def (α : ℝ) (n : ℕ) : coarsenedTemp α n = α / (α + (n : ℝ)) := by rfl

/-- Limiting risk of the flat-prior normal location model under the coarsened schedule
$\tau_n(\alpha) = \alpha / (\alpha + n)$:
$\mathrm{risk}_{\mathrm{coarsened},\infty}(\alpha) = \frac{1}{2}\log(1 + \alpha^{-1}) +
\frac{1}{2(1 + \alpha^{-1})} - \frac{1}{2}$. -/
noncomputable def normalLocationCoarsenedLimitRisk (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + α⁻¹) + 1 / (2 * (1 + α⁻¹)) - (1 / 2 : ℝ)

/-- Definitional unfolding of `normalLocationCoarsenedLimitRisk`. -/
theorem normalLocationCoarsenedLimitRisk_def (α : ℝ) :
    normalLocationCoarsenedLimitRisk α =
      (1 / 2 : ℝ) * Real.log (1 + α⁻¹) + 1 / (2 * (1 + α⁻¹)) - (1 / 2 : ℝ) := by rfl

/-- **Coarsened-posterior non-vanishing asymptotic risk limit**: under $\tau_n(\alpha) =
\alpha / (\alpha + n)$ ($\alpha > 0$), `n * coarsenedTemp α n → α` (violating $n\tau_n \to \infty$),
so `normalLocationFlatRisk n (coarsenedTemp α n)` converges to the strictly positive
$\alpha$-dependent limit `normalLocationCoarsenedLimitRisk α`. -/
theorem tendsto_normalLocationCoarsenedRisk {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ normalLocationFlatRisk n (coarsenedTemp α n)) atTop
      (nhds (normalLocationCoarsenedLimitRisk α)) ∧
      0 < normalLocationCoarsenedLimitRisk α := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnt : Tendsto (fun n : ℕ ↦ ((n : ℝ) * coarsenedTemp α n)⁻¹) atTop (nhds α⁻¹) := by
    have heq : ∀ {n : ℕ}, 1 ≤ n →
        ((n : ℝ) * coarsenedTemp α n)⁻¹ = α⁻¹ + (n : ℝ)⁻¹ := fun {n} hn ↦ by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [coarsenedTemp_def]; field_simp [hn_pos.ne', hα.ne']; ring
    have hlim : Tendsto (fun n : ℕ ↦ α⁻¹ + (n : ℝ)⁻¹) atTop (nhds α⁻¹) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hnat)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (heq hn).symm
  have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have h1α : 0 < 1 + α⁻¹ := by positivity
  have hlog : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 + ((n : ℝ) * coarsenedTemp α n)⁻¹))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 + α⁻¹))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) * coarsenedTemp α n)⁻¹) atTop (nhds (1 + α⁻¹)) :=
      tendsto_const_nhds.add hnt
    exact ((Real.continuousAt_log h1α.ne').tendsto.comp h1).const_mul _
  have hfrac : Tendsto
      (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * coarsenedTemp α n)⁻¹))) atTop
      (nhds (1 / (2 * (1 + α⁻¹)))) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hn1
    have hden : Tendsto (fun n : ℕ ↦ 2 * (1 + ((n : ℝ) * coarsenedTemp α n)⁻¹)) atTop
        (nhds (2 * (1 + α⁻¹))) := (tendsto_const_nhds.add hnt).const_mul 2
    have h := hnum.div hden (by positivity)
    change Tendsto
        (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) / (2 * (1 + ((n : ℝ) * coarsenedTemp α n)⁻¹))) atTop
        (nhds ((1 + 0) / (2 * (1 + α⁻¹)))) at h
    simpa [one_div] using h
  refine ⟨?_, ?_⟩
  · simpa only [normalLocationFlatRisk_def, normalLocationCoarsenedLimitRisk_def] using
      (hlog.add hfrac).sub tendsto_const_nhds
  · rw [normalLocationCoarsenedLimitRisk_def]
    have hx : 0 < α⁻¹ := inv_pos.mpr hα
    have hlog_gt : α⁻¹ / (1 + α⁻¹) < Real.log (1 + α⁻¹) := by
      have hstrict : 1 - (1 + α⁻¹)⁻¹ < Real.log (1 + α⁻¹) := by
        have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1α)
          (fun h ↦ by have : 1 + α⁻¹ = 1 := inv_injective (by simpa using h); linarith)
        rw [Real.log_inv] at hlt; linarith
      have heq : 1 - (1 + α⁻¹)⁻¹ = α⁻¹ / (1 + α⁻¹) := by
        have hne : 1 + α⁻¹ ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith
    have hfrac_eq : 1 / (2 * (1 + α⁻¹)) - (1 / 2 : ℝ) = -(1 / 2 : ℝ) * (α⁻¹ / (1 + α⁻¹)) := by
      have hne : 1 + α⁻¹ ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith

/-- Strict antitonicity of `normalLocationCoarsenedLimitRisk` on `(0, ∞)` (distinct `α` under
`expMeasure 1` yield distinct asymptotic predictive risks almost surely). -/
theorem strictAnti_normalLocationCoarsenedLimitRisk :
    StrictAntiOn normalLocationCoarsenedLimitRisk (Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ (fun α hα ↦ ?_)
  · intro α hα
    have hα_pos : 0 < α := hα
    have h1α : 0 < 1 + α⁻¹ := by positivity
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-α ^ (-2 : ℤ)) α := by
      simpa using (hasDerivAt_inv hα_pos.ne').const_add 1
    have hden := hinv.const_mul (2 : ℝ)
    have hden_ne : 2 * (1 + α⁻¹) ≠ 0 := by positivity
    have hd : HasDerivAt normalLocationCoarsenedLimitRisk
        ((1 / 2 : ℝ) * (-α ^ (-2 : ℤ) / (1 + α⁻¹)) +
          (-(2 * -α ^ (-2 : ℤ)) / (2 * (1 + α⁻¹)) ^ 2)) α := by
      have h1 := (((hinv.log h1α.ne').const_mul (1 / 2 : ℝ)).add (hden.inv hden_ne)).sub
        (hasDerivAt_const α (1 / 2 : ℝ))
      convert h1 using 1
      · ext t; simp [normalLocationCoarsenedLimitRisk_def, one_div]
      · simp
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hα
    have hα_pos : 0 < α := hα
    have h1α : 0 < 1 + α⁻¹ := by positivity
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-α ^ (-2 : ℤ)) α := by
      simpa using (hasDerivAt_inv hα_pos.ne').const_add 1
    have hden := hinv.const_mul (2 : ℝ)
    have hden_ne : 2 * (1 + α⁻¹) ≠ 0 := by positivity
    have hd : HasDerivAt normalLocationCoarsenedLimitRisk
        ((1 / 2 : ℝ) * (-α ^ (-2 : ℤ) / (1 + α⁻¹)) +
          (-(2 * -α ^ (-2 : ℤ)) / (2 * (1 + α⁻¹)) ^ 2)) α := by
      have h1 := (((hinv.log h1α.ne').const_mul (1 / 2 : ℝ)).add (hden.inv hden_ne)).sub
        (hasDerivAt_const α (1 / 2 : ℝ))
      convert h1 using 1
      · ext t; simp [normalLocationCoarsenedLimitRisk_def, one_div]
      · simp
    rw [hd.deriv]
    have hinv_z : -α ^ (-2 : ℤ) = -(α ^ 2)⁻¹ := by simp [_root_.zpow_neg, zpow_ofNat]
    have hsimp : (1 / 2 : ℝ) * (-α ^ (-2 : ℤ) / (1 + α⁻¹)) +
        (-(2 * -α ^ (-2 : ℤ)) / (2 * (1 + α⁻¹)) ^ 2) =
        -(2 * (α + 1) ^ 2 * α)⁻¹ := by
      rw [hinv_z]
      have h1 : α + 1 ≠ 0 := by positivity
      field_simp [hα_pos.ne', h1]; ring
    rw [hsimp]
    exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))

end PreAsymptoticAndCoarsening

/-! ### 4. Well-Specified √n TV Convergence and Misspecified Normal Location Separation -/

section TVRatesAndMisspecification

/-- Under the well-specified normal location model ($\theta^\star = 0$, $\sigma = 1$), the
normalized total-variation distance between $\mathcal{N}(0, 1)$ and $\mathcal{N}(\bar{y}_{1:n}, 1)$
is bounded by $\frac{1}{2}|\bar{y}_{1:n}|$, hence $\sqrt{n} \, d_{\mathrm{TV}}\{f_{\theta^\star},
f_{\hat{\theta}_n}\}$ is bounded in high probability by a constant (explicitly, Chebyshev gives
$\mathbb{P}(\sqrt{n}\,d_{\mathrm{TV}} \le c/2) \ge 1 - c^{-2}$ for every $c > 0$). -/
theorem normalLocation_sqrt_n_tvDist_chebyshev {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    1 - c⁻¹ ^ 2 ≤
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {y : Fin n → ℝ |
          Real.sqrt n * predictiveTvDist (gaussianReal 0 1) (gaussianReal (sampleMean y) 1) ≤
            c / 2} := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htv_le : ∀ y : Fin n → ℝ,
      predictiveTvDist (gaussianReal 0 1) (gaussianReal (sampleMean y) 1) ≤
        |sampleMean y| / 2 := fun y ↦ by
    have hkl : InformationTheory.klDiv (gaussianReal 0 1) (gaussianReal (sampleMean y) 1) =
        ENNReal.ofReal (sampleMean y ^ 2 / 2) := by
      rw [InformationTheory.klDiv_gaussianReal_same_var 0 (sampleMean y) one_ne_zero]
      congr 1; simp
    have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv
      (μ := gaussianReal 0 1) (ν := gaussianReal (sampleMean y) 1)
    rw [hkl, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ofReal_tvDist] at hpinsker
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpinsker
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal tvDist_nonneg,
      ENNReal.toReal_ofReal (by positivity)] at hto
    have hsq : (predictiveTvDist (gaussianReal 0 1) (gaussianReal (sampleMean y) 1)) ^ 2 ≤
        (|sampleMean y| / 2) ^ 2 := by
      have hrhs : (|sampleMean y| / 2) ^ 2 = sampleMean y ^ 2 / 4 := by
        rw [div_pow, sq_abs]; norm_num
      rw [hrhs, predictiveTvDist_def, mul_pow]
      linarith
    have hpt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (predictiveTvDist_nonneg _ _), Real.sqrt_sq (by positivity)] at hpt
  have hsm_meas : Measurable (fun y : Fin n → ℝ ↦ sampleMean y) := by
    rw [show (fun y : Fin n → ℝ ↦ sampleMean y) = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, y i from
      funext sampleMean_def]
    fun_prop
  let E : Set (Fin n → ℝ) := {y | |sampleMean y| ≤ c / Real.sqrt n}
  have hE_meas : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp hsm_meas)
    measurable_const
  have hsm_int : Integrable (fun y : Fin n → ℝ ↦ sampleMean y ^ 2) P := by
    have hsm : MemLp (fun y : Fin n → ℝ ↦ sampleMean y) 2 P := by
      have hsum_mem : MemLp (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i) 2 P :=
        memLp_finsetSum Finset.univ (p := (2 : ℝ≥0∞)) fun i _ ↦ by
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) i
          exact (memLp_id_gaussianReal 2).comp_measurePreserving hmp
      have hsm_eq : (fun y : Fin n → ℝ ↦ sampleMean y) =
          fun y ↦ (n : ℝ)⁻¹ • (∑ i : Fin n, y i) := by
        ext y; rw [sampleMean_def, smul_eq_mul]
      rw [hsm_eq]
      exact hsum_mem.const_smul ((n : ℝ)⁻¹)
    exact hsm.integrable_sq
  have hE_compl : P.real Eᶜ ≤ c⁻¹ ^ 2 := by
    have hpt : ∀ᵐ y ∂P.restrict Eᶜ, (c / Real.sqrt n) ^ 2 ≤ sampleMean y ^ 2 := by
      filter_upwards [ae_restrict_mem hE_meas.compl] with y hy
      change ¬ |sampleMean y| ≤ c / Real.sqrt n at hy
      have hlt : c / Real.sqrt n < |sampleMean y| := lt_of_not_ge hy
      have hsq := pow_le_pow_left₀ (by positivity) hlt.le 2
      rwa [sq_abs] at hsq
    have hset : P.real Eᶜ * (c / Real.sqrt n) ^ 2 ≤ ∫ y, sampleMean y ^ 2 ∂P :=
      calc P.real Eᶜ * (c / Real.sqrt n) ^ 2
          = ∫ _ in Eᶜ, (c / Real.sqrt n) ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in Eᶜ, sampleMean y ^ 2 ∂P :=
            integral_mono_ae (integrable_const _) hsm_int.integrableOn hpt
        _ ≤ ∫ y, sampleMean y ^ 2 ∂P :=
            setIntegral_le_integral hsm_int (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [integral_sampleMean_sq_pi_gaussianReal hn, div_pow, Real.sq_sqrt hn_pos.le] at hset
    have hden_pos : 0 < c ^ 2 / (n : ℝ) := by positivity
    calc P.real Eᶜ
        ≤ (n : ℝ)⁻¹ / (c ^ 2 / (n : ℝ)) := (le_div_iff₀ hden_pos).mpr hset
      _ = c⁻¹ ^ 2 := by
          have := hn_pos.ne'; have := hc.ne'; field_simp
  have hE_ge : 1 - c⁻¹ ^ 2 ≤ P.real E := by
    rw [measureReal_compl hE_meas, probReal_univ] at hE_compl; linarith
  refine hE_ge.trans (measureReal_mono fun y hy ↦ ?_)
  change |sampleMean y| ≤ c / Real.sqrt n at hy
  change Real.sqrt n * predictiveTvDist (gaussianReal 0 1) (gaussianReal (sampleMean y) 1) ≤ c / 2
  have h1 := mul_le_mul_of_nonneg_left (htv_le y) (Real.sqrt_nonneg n)
  have h2 : Real.sqrt n * (|sampleMean y| / 2) ≤ Real.sqrt n * ((c / Real.sqrt n) / 2) := by
    gcongr
  have h3 : Real.sqrt n * ((c / Real.sqrt n) / 2) = c / 2 := by
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsqrt_ne]
  exact h1.trans (h2.trans_eq h3)

/-- **Misspecified normal location asymptotic separation floor**: whenever the true data-generating
distribution `qStar : Measure ℝ` differs from the population-optimal Gaussian oracle
`gaussianReal θStar 1` (for example, any heavy-tailed `Student-t` law or symmetric bimodal
distribution), `predictiveTvDist qStar (gaussianReal θStar 1) > 0`, and any predictive measure
sequence converging to the oracle in total variation remains uniformly bounded away from `qStar` by
at least half this oracle gap eventually. -/
theorem normalLocation_misspecified_tvDist_floor {qStar : Measure ℝ} [IsProbabilityMeasure qStar]
    {θStar : ℝ} (hne : qStar ≠ gaussianReal θStar 1)
    {pSeq : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (pSeq n)]
    (htend : Tendsto (fun n : ℕ ↦ predictiveTvDist (gaussianReal θStar 1) (pSeq n))
      atTop (nhds 0)) :
    0 < predictiveTvDist qStar (gaussianReal θStar 1) ∧
      ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * predictiveTvDist qStar (gaussianReal θStar 1) ≤
          predictiveTvDist qStar (pSeq n) := by
  have hpos : 0 < predictiveTvDist qStar (gaussianReal θStar 1) := by
    refine lt_of_le_of_ne (predictiveTvDist_nonneg _ _) fun h0 ↦ hne ?_
    exact (predictiveTvDist_eq_zero_iff).mp h0.symm
  refine ⟨hpos, ?_⟩
  filter_upwards [htend.eventually (ge_mem_nhds (by positivity :
    0 < (1 / 2 : ℝ) * predictiveTvDist qStar (gaussianReal θStar 1)))] with n hn
  have htri := predictiveTvDist_triangle qStar (pSeq n) (gaussianReal θStar 1)
  rw [predictiveTvDist_comm (pSeq n) (gaussianReal θStar 1)] at htri
  linarith

end TVRatesAndMisspecification

end Papers.arxiv_2408_08806


