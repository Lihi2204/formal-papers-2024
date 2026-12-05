module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Shen, Matthew A. Psioda, Luiz M.
   Carvalho, Joseph G. Ibrahim, "ANPP: the Adapted Normalized Power Prior for Borrowing
   Information from Multiple Historical Datasets in Clinical Trials", arXiv:2404.02453 (v2),
   https://arxiv.org/abs/2404.02453. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Clustering.Standardization

/-!
# Definitions for the Normalized Power Prior and Bayesian Hierarchical Models

Foundational definitions, sufficient-statistic decompositions, Gaussian completion-of-the-square
integrals, and single-historical-dataset Bayesian hierarchical model (BHM) and normalized power
prior (NPP) carriers for i.i.d. normal observations with known variances (`arXiv:2404.02453v2`,
*ANPP: the Adapted Normalized Power Prior for Borrowing Information from Multiple Historical
Datasets
in Clinical Trials*, Section 2.1 and Appendix A.1).

## Main declarations

- `ProbabilityTheory.sampleMean`, `Papers.«arxiv-2404.02453».sumSqSub`,
  `Papers.«arxiv-2404.02453».sumSq`: sample mean $\bar{y}$ (reused from
  `PaperLib.Statistics.Clustering.Standardization`), sum of squared deviations
  $\sum_{i=1}^n (y_i - \theta)^2$, and raw sum of squares $\sum_{i=1}^n y_i^2$.
- `Papers.«arxiv-2404.02453».normalDensity`,
  `Papers.«arxiv-2404.02453».integral_exp_neg_half_quad`: bridge to
  `ProbabilityTheory.gaussianPDFReal` and closed-form one-dimensional Gaussian integral for
  completed quadratic forms $\int_{\mathbb{R}} \exp(-\frac{1}{2}(a x^2 - 2 b x) + c)\,dx$.
- `Papers.«arxiv-2404.02453».powerPriorKernel`,
  `Papers.«arxiv-2404.02453».nppNormalizingConst`,
  `Papers.«arxiv-2404.02453».nppJointPriorKernel`: general power prior and normalized power prior
  for an arbitrary likelihood $L(\theta \mid D_0)$ and initial prior $\pi_0(\theta)$.
- `Papers.«arxiv-2404.02453».singleHistDiscountedLikelihood`,
  `Papers.«arxiv-2404.02453».singleNPPNormalizingConst`,
  `Papers.«arxiv-2404.02453».singleNPPJointPriorKernel`,
  `Papers.«arxiv-2404.02453».singleNPPJointPosteriorKernel`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior`: single-dataset i.i.d. normal NPP
  quantities (Equation (2)).
- `Papers.«arxiv-2404.02453».singleNPPPostVar`,
  `Papers.«arxiv-2404.02453».singleNPPPostStd`,
  `Papers.«arxiv-2404.02453».singleNPPPostMean`,
  `Papers.«arxiv-2404.02453».singleNPPCondPosterior`: conditional NPP posterior parameters
  $\sigma_p^2, \sigma_p, \mu_p$ and Gaussian conditional density
  $\pi_{\mathrm{NPP}}(\theta \mid a_0)$.
- `Papers.«arxiv-2404.02453».singleBHMProperJointKernel`,
  `Papers.«arxiv-2404.02453».singleBHMProperMarginalKernel`,
  `Papers.«arxiv-2404.02453».singleBHMJointKernel`,
  `Papers.«arxiv-2404.02453».singleBHMThetaVKernel`,
  `Papers.«arxiv-2404.02453».singleBHMMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».singleBHMMarginalPosterior`: single-dataset BHM joint and marginal
  posterior kernels (Equation (1)) under proper $\mu \sim N(\alpha, \nu^2)$ and improper flat
  $\pi(\mu) \propto 1$ hyperpriors.
- `Papers.«arxiv-2404.02453».singleBHMU`, `Papers.«arxiv-2404.02453».singleBHMW`,
  `Papers.«arxiv-2404.02453».singleBHMA`, `Papers.«arxiv-2404.02453».singleBHMB`,
  `Papers.«arxiv-2404.02453».singleBHMALimit`, `Papers.«arxiv-2404.02453».singleBHMBLimit`,
  `Papers.«arxiv-2404.02453».singleBHMPostVar`, `Papers.«arxiv-2404.02453».singleBHMPostMean`,
  `Papers.«arxiv-2404.02453».singleBHMCondPosterior`: intermediate BHM precision and linear
  coefficients $U, W, A, B$ and their flat-hyperprior limits ($\alpha = 0, \nu \to \infty$).
- `Papers.«arxiv-2404.02453».singleDiscountMap`,
  `Papers.«arxiv-2404.02453».singleDiscountMapInv`,
  `Papers.«arxiv-2404.02453».singleDiscountJacobianFactor`,
  `Papers.«arxiv-2404.02453».singleInducedPriorV`: single-dataset variance-to-discounting map
  $f(v) = (\frac{2 v n_0}{\sigma_0^2} + 1)^{-1}$, its inverse on $(0, 1)$, and the induced BHM
  variance prior $\pi(v) = (\frac{2 v n_0}{\sigma_0^2} + 1)^{-2} \pi(f(v))$.

## Source correspondence

- `paper2_JBS.tex` (`arXiv:2404.02453v2`):
  - Section 2.1, Equation (1): `singleBHMProperJointKernel`, `singleBHMProperMarginalKernel`,
    `singleBHMJointKernel`, `singleBHMMarginalPosteriorKernel`, `singleBHMMarginalPosterior`.
  - Section 2.1, Equation (2): `powerPriorKernel`, `nppNormalizingConst`, `nppJointPriorKernel`,
    `singleHistDiscountedLikelihood`, `singleNPPNormalizingConst`, `singleNPPJointPriorKernel`,
    `singleNPPJointPosteriorKernel`, `singleNPPMarginalPosteriorKernel`,
    `singleNPPMarginalPosterior`.
  - Section 2.1 (Theorem 2.1) & Appendix A.1: `singleNPPPostVar`, `singleNPPPostStd`,
    `singleNPPPostMean`, `singleNPPCondPosterior`, `singleBHMU`, `singleBHMW`, `singleBHMA`,
    `singleBHMB`, `singleBHMALimit`, `singleBHMBLimit`, `singleBHMPostVar`, `singleBHMPostMean`,
    `singleBHMCondPosterior`, `singleDiscountMap`, `singleDiscountMapInv`,
    `singleDiscountJacobianFactor`, `singleInducedPriorV`.

In Appendix A.1 of `paper2_JBS.tex`, the displayed definition of $A$ writes $+\frac{1}{v^2 U}$ for
the third term, whereas collecting the coefficient of $-\frac{1}{2}\theta^2$ (and taking the
flat-hyperprior limit) requires $-\frac{1}{v^2 U}$. `singleBHMA` uses the consistent
$-\frac{1}{v^2 U}$ sign (see `Papers.«arxiv-2404.02453».singleBHMA_printed_sign_discrepancy` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Sample statistics and sum-of-squares decompositions -/

/-- Sum of squared residuals $\sum_{i=1}^n (y_i - \theta)^2$ of a sample `y` around $\theta$. -/
def sumSqSub {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, (y i - θ) ^ 2

lemma sumSqSub_def {n : ℕ} (y : Fin n → ℝ) (θ : ℝ) :
    sumSqSub y θ = ∑ i : Fin n, (y i - θ) ^ 2 := by rfl

/-- Raw sum of squares $\sum_{i=1}^n y_i^2$ of a sample `y : Fin n → ℝ`. -/
def sumSq {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, y i ^ 2

lemma sumSq_def {n : ℕ} (y : Fin n → ℝ) :
    sumSq y = ∑ i : Fin n, y i ^ 2 := by rfl

lemma sum_eq_card_mul_sampleMean {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) :
    (∑ i : Fin n, y i) = (n : ℝ) * sampleMean y := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ hn']

/-- Quadratic expansion $\sum_{i=1}^n (y_i - \theta)^2 = \sum_{i=1}^n y_i^2 - 2 n \bar{y} \theta +
n \theta^2$ for a nonempty sample. -/
lemma sumSqSub_eq_sumSq_sub_two_mul_add {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) (θ : ℝ) :
    sumSqSub y θ = sumSq y - 2 * (n : ℝ) * sampleMean y * θ + (n : ℝ) * θ ^ 2 := by
  have h1 : ∀ i : Fin n, (y i - θ) ^ 2 = y i ^ 2 - 2 * θ * y i + θ ^ 2 := fun i ↦ by ring
  simp_rw [sumSqSub, sumSq, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_eq_card_mul_sampleMean hn y, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Sufficient-statistic decomposition
$\sum_{i=1}^n (y_i - \theta)^2 = (\sum_{i=1}^n y_i^2 - n \bar{y}^2) + n (\bar{y} - \theta)^2$. -/
lemma sumSqSub_eq_Centered_add_sq {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) (θ : ℝ) :
    sumSqSub y θ = (sumSq y - (n : ℝ) * sampleMean y ^ 2) + (n : ℝ) * (sampleMean y - θ) ^ 2 := by
  rw [sumSqSub_eq_sumSq_sub_two_mul_add hn]
  ring

lemma sumSq_ge_card_mul_sampleMean_sq {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) :
    (n : ℝ) * sampleMean y ^ 2 ≤ sumSq y := by
  have h0 : 0 ≤ sumSqSub y (sampleMean y) :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rw [sumSqSub_eq_Centered_add_sq hn y (sampleMean y), sub_self, zero_pow two_ne_zero,
    mul_zero, add_zero, sub_nonneg] at h0
  exact h0

/-! ### Normal density bridge and 1D Gaussian completion-of-the-square integral -/

/-- Univariate normal probability density function $N(x \mid \mu, v)$ with mean $\mu \in \mathbb{R}$
and variance $v \in \mathbb{R}$, bridged directly to `ProbabilityTheory.gaussianPDFReal`. -/
noncomputable def normalDensity (μ v x : ℝ) : ℝ :=
  gaussianPDFReal μ v.toNNReal x

lemma normalDensity_def (μ v x : ℝ) :
    normalDensity μ v x = gaussianPDFReal μ v.toNNReal x := by rfl

/-- Explicit formula $N(x \mid \mu, v) = (2 \pi v)^{-1/2} \exp(-\frac{(x - \mu)^2}{2 v})$ for
$v \ge 0$. -/
lemma normalDensity_of_nonneg {μ v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    normalDensity μ v x = (√(2 * π * v))⁻¹ * rexp (-(x - μ) ^ 2 / (2 * v)) := by
  simp [normalDensity, gaussianPDFReal, Real.coe_toNNReal v hv]

lemma normalDensity_nonneg (μ v x : ℝ) : 0 ≤ normalDensity μ v x :=
  gaussianPDFReal_nonneg μ v.toNNReal x

lemma normalDensity_pos {μ v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < normalDensity μ v x :=
  gaussianPDFReal_pos μ v.toNNReal x (Real.toNNReal_pos.mpr hv).ne'

lemma integrable_normalDensity (μ v : ℝ) : Integrable (normalDensity μ v) :=
  integrable_gaussianPDFReal μ v.toNNReal

lemma integral_normalDensity_eq_one (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, normalDensity μ v x = 1 :=
  integral_gaussianPDFReal_eq_one μ (Real.toNNReal_pos.mpr hv).ne'

/-- For $\sigma > 0$, $\sigma N(\theta \mid \mu, \sigma^2) = (2\pi)^{-1/2}
\exp(-\frac{(\theta - \mu)^2}{2\sigma^2})$. -/
lemma std_mul_normalDensity {μ σ θ : ℝ} (hσ : 0 < σ) :
    σ * normalDensity μ (σ ^ 2) θ =
      (√(2 * π))⁻¹ * rexp (-(θ - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [normalDensity_of_nonneg (sq_nonneg σ)]
  have hsqrt : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt, mul_inv]
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp

/-- Completion of the square connecting $\exp(-\frac{1}{2}(a \theta^2 - 2 b \theta))$ to the normal
density $N(\theta \mid \mu_p, \sigma_p^2)$ with $\sigma_p^2 = a^{-1}$, $\sigma_p = \sqrt{a^{-1}}$,
and $\mu_p = b / a$. -/
lemma exp_neg_half_quad_eq_normalDensity {a b θ : ℝ} (ha : 0 < a) :
    rexp (-(1 / 2) * (a * θ ^ 2 - 2 * b * θ)) =
      √(2 * π) * √(a⁻¹) * normalDensity (b / a) a⁻¹ θ * rexp ((b / a) ^ 2 / (2 * a⁻¹)) := by
  have hσ : 0 < √(a⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr ha)
  have hsq : √(a⁻¹) ^ 2 = a⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ha.le)
  have hstd := std_mul_normalDensity (μ := b / a) (σ := √(a⁻¹)) (θ := θ) hσ
  rw [hsq] at hstd
  have h2pi : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h1 : √(2 * π) * √(a⁻¹) * normalDensity (b / a) a⁻¹ θ =
      rexp (-(θ - b / a) ^ 2 / (2 * a⁻¹)) := by
    rw [mul_assoc, hstd, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  rw [h1, ← Real.exp_add]
  congr 1
  have hane : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- Master one-dimensional Gaussian integral for a completed quadratic exponent: for $a > 0$ and
$b, c \in \mathbb{R}$,
$\int_{\mathbb{R}} \exp(-\frac{1}{2}(a x^2 - 2 b x) + c)\,dx =
\sqrt{2\pi}\,a^{-1/2} \exp(\frac{b^2}{2a} + c)$. -/
theorem integral_exp_neg_half_quad {a b c : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, rexp (-(1 / 2) * (a * x ^ 2 - 2 * b * x) + c)) =
      √(2 * π) * (a ^ (-(1 / 2 : ℝ))) * rexp (b ^ 2 / (2 * a) + c) := by
  have hane : a ≠ 0 := ha.ne'
  have hrew : ∀ x : ℝ, -(1 / 2) * (a * x ^ 2 - 2 * b * x) + c =
      (b ^ 2 / (2 * a) + c) + (-(a / 2) * (x - b / a) ^ 2) := fun x ↦ by
    field_simp
    ring
  simp_rw [hrew, Real.exp_add, integral_const_mul]
  rw [integral_sub_right_eq_self (fun u : ℝ ↦ rexp (-(a / 2) * u ^ 2)) (b / a)]
  rw [integral_gaussian (a / 2)]
  have hdiv : π / (a / 2) = 2 * π * a⁻¹ := by
    field_simp
  have hrpow : a ^ (-(1 / 2 : ℝ)) = √(a⁻¹) := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  rw [hdiv, Real.sqrt_mul (by positivity), hrpow]
  ring

/-- Integrability of $\exp(-\frac{1}{2}(a x^2 - 2 b x) + c)$ over $\mathbb{R}$ for $a > 0$. -/
theorem integrable_exp_neg_half_quad {a b c : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ rexp (-(1 / 2) * (a * x ^ 2 - 2 * b * x) + c)) := by
  have hane : a ≠ 0 := ha.ne'
  have hrew : (fun x : ℝ ↦ rexp (-(1 / 2) * (a * x ^ 2 - 2 * b * x) + c)) =
      fun x : ℝ ↦ rexp (b ^ 2 / (2 * a) + c) * rexp (-(a / 2) * (x - b / a) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hrew]
  refine Integrable.const_mul ?_ _
  have hg : Integrable (fun u : ℝ ↦ rexp (-(a / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (half_pos ha)
  exact hg.comp_sub_right (b / a)

/-! ### General Power Prior and Normalized Power Prior (Section 2.1) -/

/-- Unnormalized power prior kernel $\pi(\theta \mid D_0, a_0) \propto L(\theta \mid D_0)^{a_0}
\pi_0(\theta)$ with discounting parameter $a_0$ and initial prior $\pi_0(\theta)$. -/
noncomputable def powerPriorKernel (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (a₀ θ : ℝ) : ℝ :=
  L θ ^ a₀ * π₀ θ

lemma powerPriorKernel_def (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (a₀ θ : ℝ) :
    powerPriorKernel L π₀ a₀ θ = L θ ^ a₀ * π₀ θ := by rfl

/-- Normalizing constant
$c(a_0) = \int_{\mathbb{R}} L(\theta \mid y_0)^{a_0} \pi_0(\theta)\,d\theta$
of the normalized power prior. -/
noncomputable def nppNormalizingConst (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (a₀ : ℝ) : ℝ :=
  ∫ θ : ℝ, powerPriorKernel L π₀ a₀ θ

lemma nppNormalizingConst_def (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (a₀ : ℝ) :
    nppNormalizingConst L π₀ a₀ = ∫ θ : ℝ, powerPriorKernel L π₀ a₀ θ := by rfl

/-- Joint normalized power prior density $\pi(\theta, a_0 \mid y_0) =
\frac{L(\theta \mid y_0)^{a_0} \pi_0(\theta)}{c(a_0)} \pi(a_0)$. -/
noncomputable def nppJointPriorKernel (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) : ℝ :=
  powerPriorKernel L π₀ a₀ θ / nppNormalizingConst L π₀ a₀ * π_a₀ a₀

lemma nppJointPriorKernel_def (L : ℝ → ℝ) (π₀ : ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) :
    nppJointPriorKernel L π₀ π_a₀ θ a₀ =
      powerPriorKernel L π₀ a₀ θ / nppNormalizingConst L π₀ a₀ * π_a₀ a₀ := by rfl

/-! ### Single-Dataset Normal NPP Model (Section 2.1, Equation (2)) -/

/-- Current-data i.i.d. normal likelihood factor
$\exp(-\frac{1}{2\sigma^2} \sum_{i=1}^n (y_i - \theta)^2)$. -/
noncomputable def currentNormalLikelihood {n : ℕ} (y : Fin n → ℝ) (σsq θ : ℝ) : ℝ :=
  rexp (-(1 / (2 * σsq)) * sumSqSub y θ)

lemma currentNormalLikelihood_def {n : ℕ} (y : Fin n → ℝ) (σsq θ : ℝ) :
    currentNormalLikelihood y σsq θ = rexp (-(1 / (2 * σsq)) * sumSqSub y θ) := by rfl

lemma currentNormalLikelihood_pos {n : ℕ} (y : Fin n → ℝ) (σsq θ : ℝ) :
    0 < currentNormalLikelihood y σsq θ :=
  Real.exp_pos _

lemma currentNormalLikelihood_le_one {n : ℕ} (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 ≤ σsq)
    (θ : ℝ) : currentNormalLikelihood y σsq θ ≤ 1 := by
  rw [currentNormalLikelihood_def, Real.exp_le_one_iff]
  have hss : 0 ≤ sumSqSub y θ := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hss

lemma continuous_currentNormalLikelihood {n : ℕ} (y : Fin n → ℝ) (σsq : ℝ) :
    Continuous (currentNormalLikelihood y σsq) := by
  unfold currentNormalLikelihood sumSqSub
  fun_prop

lemma integrable_currentNormalLikelihood {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {σsq : ℝ}
    (hσsq : 0 < σsq) : Integrable (currentNormalLikelihood y σsq) := by
  have ha : 0 < (n : ℝ) / σsq := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hσsq
  have hfun : currentNormalLikelihood y σsq =
      fun θ : ℝ ↦ rexp (-(1 / 2) * (((n : ℝ) / σsq) * θ ^ 2 -
        2 * ((n : ℝ) * sampleMean y / σsq) * θ) + (-sumSq y / (2 * σsq))) := by
    ext θ
    rw [currentNormalLikelihood_def, sumSqSub_eq_sumSq_sub_two_mul_add hn y θ]
    congr 1; ring
  rw [hfun]
  exact integrable_exp_neg_half_quad ha

lemma integral_currentNormalLikelihood_pos {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {σsq : ℝ}
    (hσsq : 0 < σsq) : 0 < ∫ θ : ℝ, currentNormalLikelihood y σsq θ :=
  integral_pos_of_integrable_nonneg_ne_zero (continuous_currentNormalLikelihood y σsq)
    (integrable_currentNormalLikelihood hn y hσsq)
    (fun θ ↦ (currentNormalLikelihood_pos y σsq θ).le)
    (currentNormalLikelihood_pos y σsq 0).ne'

/-- Discounted historical likelihood
$[\sigma_0^{-n_0} \exp(-\frac{1}{2\sigma_0^2} \sum_{i=1}^{n_0} (y_{0i} - \theta)^2)]^{a_0}$ for a
single historical dataset $y_0$ of sample size $n_0$ and standard deviation $\sigma_0$. -/
noncomputable def singleHistDiscountedLikelihood {n₀ : ℕ} (y₀ : Fin n₀ → ℝ)
    (σ₀ : ℝ) (a₀ θ : ℝ) : ℝ :=
  (σ₀ ^ (-(n₀ : ℝ)) * rexp (-(1 / (2 * σ₀ ^ 2)) * sumSqSub y₀ θ)) ^ a₀

lemma singleHistDiscountedLikelihood_def {n₀ : ℕ} (y₀ : Fin n₀ → ℝ)
    (σ₀ : ℝ) (a₀ θ : ℝ) :
    singleHistDiscountedLikelihood y₀ σ₀ a₀ θ =
      (σ₀ ^ (-(n₀ : ℝ)) * rexp (-(1 / (2 * σ₀ ^ 2)) * sumSqSub y₀ θ)) ^ a₀ := by rfl

/-- Normalizing constant
$c(a_0) = \int_{\mathbb{R}} [\sigma_0^{-n_0} \exp(-\frac{1}{2\sigma_0^2}
\sum_{i=1}^{n_0} (y_{0i} - \theta)^2)]^{a_0}\,d\theta$ for the single-dataset normal NPP with flat
initial prior $\pi_0(\theta) \propto 1$. -/
noncomputable def singleNPPNormalizingConst {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ a₀ : ℝ) : ℝ :=
  ∫ θ : ℝ, singleHistDiscountedLikelihood y₀ σ₀ a₀ θ

lemma singleNPPNormalizingConst_def {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ a₀ : ℝ) :
    singleNPPNormalizingConst y₀ σ₀ a₀ =
      ∫ θ : ℝ, singleHistDiscountedLikelihood y₀ σ₀ a₀ θ := by rfl

/-- Single-dataset NPP joint prior kernel $\pi(\theta, a_0 \mid y_0)$ with flat initial prior
$\pi_0(\theta) = 1$. -/
noncomputable def singleNPPJointPriorKernel {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ)
    (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) : ℝ :=
  singleHistDiscountedLikelihood y₀ σ₀ a₀ θ / singleNPPNormalizingConst y₀ σ₀ a₀ * π_a₀ a₀

lemma singleNPPJointPriorKernel_def {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ)
    (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) :
    singleNPPJointPriorKernel y₀ σ₀ π_a₀ θ a₀ =
      singleHistDiscountedLikelihood y₀ σ₀ a₀ θ /
        singleNPPNormalizingConst y₀ σ₀ a₀ * π_a₀ a₀ := by rfl

lemma singleHistDiscountedLikelihood_eq_powerPriorKernel {n₀ : ℕ} (y₀ : Fin n₀ → ℝ)
    (σ₀ a₀ θ : ℝ) :
    singleHistDiscountedLikelihood y₀ σ₀ a₀ θ =
      powerPriorKernel (fun t ↦ σ₀ ^ (-(n₀ : ℝ)) * rexp (-(1 / (2 * σ₀ ^ 2)) * sumSqSub y₀ t))
        (fun _ ↦ 1) a₀ θ := by
  simp [singleHistDiscountedLikelihood_def, powerPriorKernel_def]

lemma singleNPPNormalizingConst_eq_nppNormalizingConst {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ a₀ : ℝ) :
    singleNPPNormalizingConst y₀ σ₀ a₀ =
      nppNormalizingConst (fun t ↦ σ₀ ^ (-(n₀ : ℝ)) * rexp (-(1 / (2 * σ₀ ^ 2)) * sumSqSub y₀ t))
        (fun _ ↦ 1) a₀ := by
  simp [singleNPPNormalizingConst_def, nppNormalizingConst_def,
    singleHistDiscountedLikelihood_eq_powerPriorKernel]

lemma singleNPPJointPriorKernel_eq_nppJointPriorKernel {n₀ : ℕ} (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ)
    (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) :
    singleNPPJointPriorKernel y₀ σ₀ π_a₀ θ a₀ =
      nppJointPriorKernel (fun t ↦ σ₀ ^ (-(n₀ : ℝ)) * rexp (-(1 / (2 * σ₀ ^ 2)) * sumSqSub y₀ t))
        (fun _ ↦ 1) π_a₀ θ a₀ := by
  simp [singleNPPJointPriorKernel_def, nppJointPriorKernel_def,
    singleHistDiscountedLikelihood_eq_powerPriorKernel,
    singleNPPNormalizingConst_eq_nppNormalizingConst]

/-- Single-dataset NPP joint posterior kernel $\pi(\theta, a_0 \mid y, y_0)$ (integrand of
Equation `\label{post_npp}`). -/
noncomputable def singleNPPJointPosteriorKernel {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) : ℝ :=
  currentNormalLikelihood y σsq θ * singleNPPJointPriorKernel y₀ σ₀ π_a₀ θ a₀

lemma singleNPPJointPosteriorKernel_def {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) :
    singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀ =
      currentNormalLikelihood y σsq θ * singleNPPJointPriorKernel y₀ σ₀ π_a₀ θ a₀ := by rfl

/-- Single-dataset NPP unnormalized marginal posterior kernel for $\theta$ integrated over
$a_0 \in (0, 1)$ (`\label{post_npp}`). -/
noncomputable def singleNPPMarginalPosteriorKernel {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ a₀ in Ioo (0 : ℝ) 1, singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀

lemma singleNPPMarginalPosteriorKernel_def {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ =
      ∫ a₀ in Ioo (0 : ℝ) 1, singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀ := by rfl

/-- Single-dataset normalized NPP marginal posterior density
$\pi_{\mathrm{NPP}}(\theta \mid y, y_0)$ obtained by normalizing
`singleNPPMarginalPosteriorKernel` over $\theta \in \mathbb{R}$. -/
noncomputable def singleNPPMarginalPosterior {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ /
    ∫ θ' : ℝ, singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ'

lemma singleNPPMarginalPosterior_def {n n₀ : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) (σ₀ : ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ /
        ∫ θ' : ℝ, singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ' := by rfl

/-- Conditional posterior variance
$\sigma_p^2 = (\frac{n}{\sigma^2} + \frac{a_0 n_0}{\sigma_0^2})^{-1}$
of $\theta$ given $a_0$ under the single-dataset power prior / NPP. -/
noncomputable def singleNPPPostVar (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq a₀ : ℝ) : ℝ :=
  ((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq)⁻¹

lemma singleNPPPostVar_def (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq a₀ : ℝ) :
    singleNPPPostVar n σsq n₀ σ₀sq a₀ = ((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq)⁻¹ := by rfl

/-- Conditional posterior standard deviation $\sigma_p = \sqrt{\sigma_p^2}$ of $\theta$ given $a_0$
under the single-dataset power prior / NPP. -/
noncomputable def singleNPPPostStd (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq a₀ : ℝ) : ℝ :=
  √(singleNPPPostVar n σsq n₀ σ₀sq a₀)

lemma singleNPPPostStd_def (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq a₀ : ℝ) :
    singleNPPPostStd n σsq n₀ σ₀sq a₀ = √(singleNPPPostVar n σsq n₀ σ₀sq a₀) := by rfl

/-- Conditional posterior mean
$\mu_p = \frac{\frac{n\bar{y}}{\sigma^2} + \frac{a_0 n_0 \bar{y}_0}{\sigma_0^2}}{\frac{n}{\sigma^2}
+ \frac{a_0 n_0}{\sigma_0^2}}$ of $\theta$ given $a_0$ under the single-dataset power prior or
NPP. -/
noncomputable def singleNPPPostMean (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar a₀ : ℝ) : ℝ :=
  ((n : ℝ) * yBar / σsq + a₀ * (n₀ : ℝ) * y₀Bar / σ₀sq) /
    ((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq)

lemma singleNPPPostMean_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar a₀ : ℝ) :
    singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀ =
      ((n : ℝ) * yBar / σsq + a₀ * (n₀ : ℝ) * y₀Bar / σ₀sq) /
        ((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq) := by rfl

/-- Conditional posterior density
$\pi_{\mathrm{NPP}}(\theta \mid a_0) = N(\theta \mid \mu_p, \sigma_p^2)$
of $\theta$ given $a_0$ under the single-dataset NPP. -/
noncomputable def singleNPPCondPosterior (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar a₀ θ : ℝ) :
    ℝ :=
  normalDensity (singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀)
    (singleNPPPostVar n σsq n₀ σ₀sq a₀) θ

lemma singleNPPCondPosterior_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar a₀ θ : ℝ) :
    singleNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar a₀ θ =
      normalDensity (singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀)
        (singleNPPPostVar n σsq n₀ σ₀sq a₀) θ := by rfl

/-! ### Single-Dataset Bayesian Hierarchical Model (Section 2.1, Equation (1) & Appendix A.1) -/

/-- Single-dataset BHM joint posterior kernel $\pi(\theta, \theta_0, \mu, v \mid y, y_0)$ with
proper Gaussian hyperprior $\mu \sim N(\alpha, \nu^2)$ (`\label{post_bhm}`). -/
noncomputable def singleBHMProperJointKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ θ₀ μ v : ℝ) : ℝ :=
  (1 / v) *
    rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
      (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
      ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) -
      (μ - α) ^ 2 / (2 * νsq)) * π_v v

lemma singleBHMProperJointKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ θ₀ μ v : ℝ) :
    singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v =
      (1 / v) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) -
          (μ - α) ^ 2 / (2 * νsq)) * π_v v := by rfl

/-- Single-dataset proper-hyperprior BHM $(\theta, v)$ joint posterior kernel obtained by
integrating out $\mu$ and $\theta_0$ over $\mathbb{R}$. -/
noncomputable def singleBHMProperThetaVKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ v : ℝ) : ℝ :=
  ∫ θ₀ : ℝ, ∫ μ : ℝ, singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v

lemma singleBHMProperThetaVKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ v : ℝ) :
    singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v =
      ∫ θ₀ : ℝ, ∫ μ : ℝ,
        singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v := by rfl

/-- Single-dataset BHM marginal posterior kernel for $\theta$ with proper Gaussian hyperprior
$\mu \sim N(\alpha, \nu^2)$, integrating out $\mu \in \mathbb{R}$, $\theta_0 \in \mathbb{R}$, and
$v \in (0, \infty)$ (`\label{post_bhm}`). -/
noncomputable def singleBHMProperMarginalKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v

lemma singleBHMProperMarginalKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (α νsq : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ =
      ∫ v in Ioi (0 : ℝ),
        singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v := by rfl

/-- Single-dataset normalized BHM marginal posterior density $\pi(\theta \mid y, y_0)$ under the
proper Gaussian hyperprior $\mu \sim N(\alpha, \nu^2)$ (`\label{post_bhm}`). -/
noncomputable def singleBHMProperMarginalPosterior (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (α νsq : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ /
    ∫ θ' : ℝ, singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ'

lemma singleBHMProperMarginalPosterior_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (α νsq : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMProperMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ =
      singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ /
        ∫ θ' : ℝ, singleBHMProperMarginalKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ' := by rfl

/-- Single-dataset BHM joint posterior kernel $\pi(\theta, \theta_0, \mu, v \mid y, y_0)$ under the
flat hyperprior limit ($\alpha = 0, \nu^2 \to \infty$, i.e. $\pi(\mu) \propto 1$). -/
noncomputable def singleBHMJointKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (π_v : ℝ → ℝ) (θ θ₀ μ v : ℝ) : ℝ :=
  (1 / v) *
    rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
      (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
      ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v)) * π_v v

lemma singleBHMJointKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (π_v : ℝ → ℝ) (θ θ₀ μ v : ℝ) :
    singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v =
      (1 / v) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v)) * π_v v := by rfl

/-- Single-dataset BHM $(\theta, v)$ joint posterior kernel obtained by integrating out $\mu$ and
$\theta_0$ over $\mathbb{R}$. -/
noncomputable def singleBHMThetaVKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (π_v : ℝ → ℝ) (θ v : ℝ) : ℝ :=
  ∫ θ₀ : ℝ, ∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v

lemma singleBHMThetaVKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar : ℝ)
    (π_v : ℝ → ℝ) (θ v : ℝ) :
    singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v =
      ∫ θ₀ : ℝ, ∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v := by rfl

/-- Single-dataset BHM unnormalized marginal posterior kernel for $\theta$ integrated over
$v \in (0, \infty)$ under the flat hyperprior limit ($\alpha = 0, \nu^2 \to \infty$). -/
noncomputable def singleBHMMarginalPosteriorKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v

lemma singleBHMMarginalPosteriorKernel_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ =
      ∫ v in Ioi (0 : ℝ), singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v := by rfl

/-- Single-dataset normalized BHM marginal posterior density
$\pi_{\mathrm{BHM}}(\theta \mid y, y_0)$ obtained by normalizing
`singleBHMMarginalPosteriorKernel` over $\theta \in \mathbb{R}$. -/
noncomputable def singleBHMMarginalPosterior (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ /
    ∫ θ' : ℝ, singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ'

lemma singleBHMMarginalPosterior_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ =
      singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ /
        ∫ θ' : ℝ, singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ' := by rfl

/-! ### Intermediate BHM Quantities from Appendix A.1 (`\label{single_proof}`) -/

/-- Precision coefficient $U = \frac{2}{v} + \frac{1}{\nu^2}$ from integrating out $\mu$ in the
single-dataset BHM. -/
noncomputable def singleBHMU (v νsq : ℝ) : ℝ :=
  2 / v + 1 / νsq

lemma singleBHMU_def (v νsq : ℝ) : singleBHMU v νsq = 2 / v + 1 / νsq := by rfl

/-- Precision coefficient $W = \frac{n_0}{\sigma_0^2} + \frac{1}{v} - \frac{1 / v^2}{U}$ from
integrating out $\theta_0$ in the single-dataset BHM. -/
noncomputable def singleBHMW (n₀ : ℕ) (σ₀sq v νsq : ℝ) : ℝ :=
  (n₀ : ℝ) / σ₀sq + 1 / v - (1 / v ^ 2) / singleBHMU v νsq

lemma singleBHMW_def (n₀ : ℕ) (σ₀sq v νsq : ℝ) :
    singleBHMW n₀ σ₀sq v νsq = (n₀ : ℝ) / σ₀sq + 1 / v - (1 / v ^ 2) / singleBHMU v νsq := by
  rfl

/-- Quadratic precision coefficient $A = \frac{n}{\sigma^2} + \frac{1}{v} - \frac{1}{v^2 U} -
\frac{1}{(v^2 U)^2 W}$ of $\theta$ in the single-dataset BHM with hyperprior variance $\nu^2$. -/
noncomputable def singleBHMA (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v νsq : ℝ) : ℝ :=
  (n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * singleBHMU v νsq) -
    1 / ((v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq)

lemma singleBHMA_def (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v νsq : ℝ) :
    singleBHMA n σsq n₀ σ₀sq v νsq =
      (n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * singleBHMU v νsq) -
        1 / ((v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq) := by rfl

/-- Linear coefficient
$B = \frac{n\bar{y}}{\sigma^2} + \frac{\alpha}{v \nu^2 U} +
\frac{\frac{n_0 \bar{y}_0}{\sigma_0^2} + \frac{\alpha}{v \nu^2 U}}{v^2 U W}$ of $\theta$ in the
single-dataset BHM with hyperprior parameters $(\alpha, \nu^2)$. -/
noncomputable def singleBHMB (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar α v νsq : ℝ) : ℝ :=
  (n : ℝ) * yBar / σsq + α / (v * νsq * singleBHMU v νsq) +
    ((n₀ : ℝ) * y₀Bar / σ₀sq + α / (v * νsq * singleBHMU v νsq)) /
      (v ^ 2 * singleBHMU v νsq * singleBHMW n₀ σ₀sq v νsq)

lemma singleBHMB_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar α v νsq : ℝ) :
    singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq =
      (n : ℝ) * yBar / σsq + α / (v * νsq * singleBHMU v νsq) +
        ((n₀ : ℝ) * y₀Bar / σ₀sq + α / (v * νsq * singleBHMU v νsq)) /
          (v ^ 2 * singleBHMU v νsq * singleBHMW n₀ σ₀sq v νsq) := by rfl

/-- Flat-hyperprior ($\alpha = 0, \nu \to \infty$) limiting quadratic precision coefficient
$A_\infty(v) = \frac{n}{\sigma^2} + \frac{n_0 / \sigma_0^2}{2 v (n_0 / \sigma_0^2 + 1 / (2 v))}$. -/
noncomputable def singleBHMALimit (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v : ℝ) : ℝ :=
  (n : ℝ) / σsq + ((n₀ : ℝ) / σ₀sq) / (2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)))

lemma singleBHMALimit_def (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v : ℝ) :
    singleBHMALimit n σsq n₀ σ₀sq v =
      (n : ℝ) / σsq + ((n₀ : ℝ) / σ₀sq) / (2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))) := by rfl

/-- Flat-hyperprior ($\alpha = 0, \nu \to \infty$) limiting linear coefficient
$B_\infty(v) = \frac{n\bar{y}}{\sigma^2} +
\frac{n_0 \bar{y}_0}{\sigma_0^2 (1 + 2 v n_0 / \sigma_0^2)}$. -/
noncomputable def singleBHMBLimit (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v : ℝ) : ℝ :=
  (n : ℝ) * yBar / σsq + (n₀ : ℝ) * y₀Bar / (σ₀sq * (1 + 2 * v * (n₀ : ℝ) / σ₀sq))

lemma singleBHMBLimit_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v : ℝ) :
    singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v =
      (n : ℝ) * yBar / σsq + (n₀ : ℝ) * y₀Bar / (σ₀sq * (1 + 2 * v * (n₀ : ℝ) / σ₀sq)) := by rfl

/-- Conditional BHM posterior variance $\sigma_b^2(v) = A_\infty(v)^{-1}$ of $\theta$ given $v$. -/
noncomputable def singleBHMPostVar (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v : ℝ) : ℝ :=
  (singleBHMALimit n σsq n₀ σ₀sq v)⁻¹

lemma singleBHMPostVar_def (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v : ℝ) :
    singleBHMPostVar n σsq n₀ σ₀sq v = (singleBHMALimit n σsq n₀ σ₀sq v)⁻¹ := by rfl

/-- Conditional BHM posterior mean $\mu_b(v) = B_\infty(v) / A_\infty(v)$ of $\theta$ given $v$. -/
noncomputable def singleBHMPostMean (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v : ℝ) : ℝ :=
  singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v / singleBHMALimit n σsq n₀ σ₀sq v

lemma singleBHMPostMean_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v : ℝ) :
    singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v =
      singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v / singleBHMALimit n σsq n₀ σ₀sq v := by rfl

/-- Conditional BHM posterior density $\pi_{\mathrm{BHM}}(\theta \mid v) =
N(\theta \mid B_\infty(v) / A_\infty(v), A_\infty(v)^{-1})$ of $\theta$ given $v$. -/
noncomputable def singleBHMCondPosterior (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v θ : ℝ) :
    ℝ :=
  normalDensity (singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v)
    (singleBHMPostVar n σsq n₀ σ₀sq v) θ

lemma singleBHMCondPosterior_def (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) (σ₀sq y₀Bar v θ : ℝ) :
    singleBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ =
      normalDensity (singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v)
        (singleBHMPostVar n σsq n₀ σ₀sq v) θ := by rfl

/-! ### Single-Dataset Variance-to-Discounting Transformation (`\label{single}`) -/

/-- Variance-to-discounting transformation
$f(v) = \frac{1}{\frac{2 v n_0}{\sigma_0^2} + 1}$ mapping the BHM heterogeneity variance $v > 0$ to
the NPP discounting parameter $a_0 \in (0, 1)$ (`\label{single}`). -/
noncomputable def singleDiscountMap (n₀ : ℕ) (σ₀sq v : ℝ) : ℝ :=
  1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1)

lemma singleDiscountMap_def (n₀ : ℕ) (σ₀sq v : ℝ) :
    singleDiscountMap n₀ σ₀sq v = 1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1) := by rfl

/-- Inverse transformation $f^{-1}(a_0) = \frac{\sigma_0^2}{2 n_0} (\frac{1}{a_0} - 1)$ mapping
$a_0 \in (0, 1)$ to $v \in (0, \infty)$. -/
noncomputable def singleDiscountMapInv (n₀ : ℕ) (σ₀sq a₀ : ℝ) : ℝ :=
  σ₀sq / (2 * (n₀ : ℝ)) * (1 / a₀ - 1)

lemma singleDiscountMapInv_def (n₀ : ℕ) (σ₀sq a₀ : ℝ) :
    singleDiscountMapInv n₀ σ₀sq a₀ = σ₀sq / (2 * (n₀ : ℝ)) * (1 / a₀ - 1) := by rfl

/-- Unnormalized Jacobian factor $(\frac{2 v n_0}{\sigma_0^2} + 1)^{-2} = f(v)^2$ appearing in the
prior matching condition of `\label{single}`. -/
noncomputable def singleDiscountJacobianFactor (n₀ : ℕ) (σ₀sq v : ℝ) : ℝ :=
  (2 * v * (n₀ : ℝ) / σ₀sq + 1) ^ (-2 : ℤ)

lemma singleDiscountJacobianFactor_def (n₀ : ℕ) (σ₀sq v : ℝ) :
    singleDiscountJacobianFactor n₀ σ₀sq v = (2 * v * (n₀ : ℝ) / σ₀sq + 1) ^ (-2 : ℤ) := by rfl

/-- Exact absolute derivative $\lvert\frac{df(v)}{dv}\rvert =
\frac{2 n_0}{\sigma_0^2} (\frac{2 v n_0}{\sigma_0^2} + 1)^{-2}$ of `singleDiscountMap`. -/
noncomputable def singleDiscountAbsDeriv (n₀ : ℕ) (σ₀sq v : ℝ) : ℝ :=
  (2 * (n₀ : ℝ) / σ₀sq) * singleDiscountJacobianFactor n₀ σ₀sq v

lemma singleDiscountAbsDeriv_def (n₀ : ℕ) (σ₀sq v : ℝ) :
    singleDiscountAbsDeriv n₀ σ₀sq v =
      (2 * (n₀ : ℝ) / σ₀sq) * singleDiscountJacobianFactor n₀ σ₀sq v := by rfl

/-- Induced BHM variance prior $\pi(v) = (\frac{2 v n_0}{\sigma_0^2} + 1)^{-2} \pi(f(v))$ on
$(0, \infty)$ corresponding to an NPP prior $\pi(a_0)$ (`\label{single}`). -/
noncomputable def singleInducedPriorV (n₀ : ℕ) (σ₀sq : ℝ) (π_a₀ : ℝ → ℝ) (v : ℝ) : ℝ :=
  singleDiscountJacobianFactor n₀ σ₀sq v * π_a₀ (singleDiscountMap n₀ σ₀sq v)

lemma singleInducedPriorV_def (n₀ : ℕ) (σ₀sq : ℝ) (π_a₀ : ℝ → ℝ) (v : ℝ) :
    singleInducedPriorV n₀ σ₀sq π_a₀ v =
      singleDiscountJacobianFactor n₀ σ₀sq v * π_a₀ (singleDiscountMap n₀ σ₀sq v) := by rfl

end Papers.arxiv_2404_02453
