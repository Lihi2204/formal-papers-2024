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

public import Papers.arxiv_2404_02453.Defs
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Single-Dataset Equivalence of the Normalized Power Prior and BHM (Theorem 2.1 Forward)

Formalization of Section 2.1 (Theorem 2.1 forward direction) and Appendix A.1 of
`arXiv:2404.02453v2` (`paper2_JBS.tex`).

## Main results

- `Papers.«arxiv-2404.02453».singleHistDiscountedLikelihood_eq_exp`,
  `Papers.«arxiv-2404.02453».singleNPPNormalizingConst_eq`,
  `Papers.«arxiv-2404.02453».singleNPPPowerPriorPart_eq`,
  `Papers.«arxiv-2404.02453».singleNPPJointPriorKernel_div_eq`,
  `Papers.«arxiv-2404.02453».singleNPPJointPosteriorKernel_eq`: closed form of $c(a_0)$,
  completion of the square, and factorization of the single-dataset NPP joint kernels.
- `Papers.«arxiv-2404.02453».integral_singleBHM_mu`,
  `Papers.«arxiv-2404.02453».integral_singleBHM_theta0`,
  `Papers.«arxiv-2404.02453».singleBHMProper_theta_exponent_eq`,
  `Papers.«arxiv-2404.02453».singleBHMProperThetaVKernel_eq`,
  `Papers.«arxiv-2404.02453».tendsto_singleBHMA_atTop`,
  `Papers.«arxiv-2404.02453».tendsto_singleBHMB_zero_atTop`: Gaussian marginalization of $\mu$ and
  $\theta_0$ in the proper-hyperprior BHM ($\mu \sim N(\alpha, \nu^2)$) and
  $\nu^2 \to \infty$ limits.
- `Papers.«arxiv-2404.02453».singleBHMA_printed_sign_discrepancy`,
  `Papers.«arxiv-2404.02453».singleBHM_line520_prefactor_discrepancy`,
  `Papers.«arxiv-2404.02453».singleBHM_line541_exponent_const`,
  `Papers.«arxiv-2404.02453».singleBHM_line544_discrepancy`: formal verification of the Appendix A.1
  intermediate formula discrepancies (`README.md#formalization-notes`).
- `Papers.«arxiv-2404.02453».singleDiscountMap_bijOn`,
  `Papers.«arxiv-2404.02453».hasDerivAt_singleDiscountMap`,
  `Papers.«arxiv-2404.02453».singleBHMPostVar_eq_singleNPPPostVar_iff`,
  `Papers.«arxiv-2404.02453».singleBHMPostMean_eq_singleNPPPostMean_iff`,
  `Papers.«arxiv-2404.02453».singleBHMCondPosterior_eq_singleNPPCondPosterior_iff`: bijection,
  Jacobian, and necessary-and-sufficient conditional posterior matching (Theorem 2.1).
- `Papers.«arxiv-2404.02453».integrable_singleNPPMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».integral_singleNPPMarginalPosterior_eq_one`,
  `Papers.«arxiv-2404.02453».singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior`:
  integrability, density normalization ($\int = 1$), and the forward direction of **Theorem 2.1**.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Appendix A.1: Single-Dataset NPP Normalizing Constant and Joint Posterior Simplification -/

lemma singleHistDiscountedLikelihood_eq_exp {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y₀ : Fin n₀ → ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (a₀ θ : ℝ) :
    singleHistDiscountedLikelihood y₀ σ₀ a₀ θ =
      σ₀ ^ (-(n₀ : ℝ) * a₀) * rexp (-(1 / 2) * ((a₀ * (n₀ : ℝ) / σ₀ ^ 2) * θ ^ 2 -
        2 * (a₀ * (n₀ : ℝ) * sampleMean y₀ / σ₀ ^ 2) * θ) - a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) := by
  rw [singleHistDiscountedLikelihood_def,
    Real.mul_rpow (Real.rpow_nonneg hσ₀.le _) (Real.exp_pos _).le,
    ← Real.rpow_mul hσ₀.le, ← Real.exp_mul, sumSqSub_eq_sumSq_sub_two_mul_add hn₀ y₀ θ]
  congr 2; ring

lemma singleHistDiscountedLikelihood_eq_centered_exp {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y₀ : Fin n₀ → ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (a₀ θ : ℝ) :
    singleHistDiscountedLikelihood y₀ σ₀ a₀ θ =
      σ₀ ^ (-(n₀ : ℝ) * a₀) * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) *
        rexp (-(n₀ : ℝ) * a₀ / (2 * σ₀ ^ 2) * (-sampleMean y₀ ^ 2 + sumSq y₀ / (n₀ : ℝ))) := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  rw [singleHistDiscountedLikelihood_eq_exp hn₀ y₀ hσ₀ a₀ θ]
  symm; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring

/-- Closed-form evaluation of the single-dataset NPP normalizing constant $c(a_0)$
(Appendix A.1, line 457). -/
theorem singleNPPNormalizingConst_eq {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y₀ : Fin n₀ → ℝ)
    {σ₀ a₀ : ℝ} (hσ₀ : 0 < σ₀) (ha₀ : 0 < a₀) :
    singleNPPNormalizingConst y₀ σ₀ a₀ =
      σ₀ ^ (-(n₀ : ℝ) * a₀) * √(2 * π * σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) *
        rexp (-(n₀ : ℝ) * a₀ / (2 * σ₀ ^ 2) * (-sampleMean y₀ ^ 2 + sumSq y₀ / (n₀ : ℝ))) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hn₀' : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
  have hσ₀' : σ₀ ≠ 0 := hσ₀.ne'
  have ha₀' : a₀ ≠ 0 := ha₀.ne'
  have ha : 0 < a₀ * (n₀ : ℝ) / σ₀ ^ 2 := by positivity
  have hfun : (fun θ : ℝ ↦ singleHistDiscountedLikelihood y₀ σ₀ a₀ θ) =
      fun θ : ℝ ↦ σ₀ ^ (-(n₀ : ℝ) * a₀) * rexp (-(1 / 2) * ((a₀ * (n₀ : ℝ) / σ₀ ^ 2) * θ ^ 2 -
        2 * (a₀ * (n₀ : ℝ) * sampleMean y₀ / σ₀ ^ 2) * θ) + -(a₀ * sumSq y₀ / (2 * σ₀ ^ 2))) := by
    ext θ; rw [singleHistDiscountedLikelihood_eq_exp hn₀ y₀ hσ₀ a₀ θ, sub_eq_add_neg]
  rw [singleNPPNormalizingConst_def, hfun, integral_const_mul, integral_exp_neg_half_quad ha]
  have hrpow : (a₀ * (n₀ : ℝ) / σ₀ ^ 2) ^ (-(1 / 2 : ℝ)) = √(σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div, mul_comm a₀]
  have hsqrt : √(2 * π) * √(σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) = √(2 * π * σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) := by
    rw [← Real.sqrt_mul (by positivity), mul_div_assoc']
  have hexp : (a₀ * (n₀ : ℝ) * sampleMean y₀ / σ₀ ^ 2) ^ 2 / (2 * (a₀ * (n₀ : ℝ) / σ₀ ^ 2)) +
      -(a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) =
      -(n₀ : ℝ) * a₀ / (2 * σ₀ ^ 2) * (-sampleMean y₀ ^ 2 + sumSq y₀ / (n₀ : ℝ)) := by
    field_simp; ring
  rw [hrpow, hexp, ← mul_assoc, ← mul_assoc, mul_assoc (σ₀ ^ (-(n₀ : ℝ) * a₀)), hsqrt]

lemma singleNPPNormalizingConst_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y₀ : Fin n₀ → ℝ)
    {σ₀ a₀ : ℝ} (hσ₀ : 0 < σ₀) (ha₀ : 0 < a₀) :
    0 < singleNPPNormalizingConst y₀ σ₀ a₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  rw [singleNPPNormalizingConst_eq hn₀ y₀ hσ₀ ha₀]; positivity

lemma singleNPPPostVar_pos {n n₀ : ℕ} (hn : n ≠ 0) {σsq σ₀sq a₀ : ℝ}
    (hσsq : 0 < σsq) (hσ₀sq : 0 < σ₀sq) (ha₀ : 0 ≤ a₀) :
    0 < singleNPPPostVar n σsq n₀ σ₀sq a₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [singleNPPPostVar_def]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg (by positivity) (by positivity))

/-- Completion of the square for the product of the current and discounted historical normal
likelihoods (Appendix A.1, lines 460–464). -/
theorem singleNPPPowerPriorPart_eq {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (y₀ : Fin n₀ → ℝ) {σsq σ₀ a₀ : ℝ}
    (hσsq : 0 < σsq) (hσ₀ : 0 < σ₀) (ha₀ : 0 < a₀) (θ : ℝ) :
    currentNormalLikelihood y σsq θ * singleHistDiscountedLikelihood y₀ σ₀ a₀ θ =
      σ₀ ^ (-(n₀ : ℝ) * a₀) * √(2 * π) * singleNPPPostStd n σsq n₀ (σ₀ ^ 2) a₀ *
        singleNPPCondPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ θ *
        rexp (singleNPPPostMean n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ ^ 2 /
          (2 * singleNPPPostVar n σsq n₀ (σ₀ ^ 2) a₀)) *
        rexp (-sumSq y / (2 * σsq)) * rexp (-a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have ha : 0 < (n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀ ^ 2 := by positivity
  rw [currentNormalLikelihood_def, sumSqSub_eq_sumSq_sub_two_mul_add hn y θ,
    singleHistDiscountedLikelihood_eq_exp hn₀ y₀ hσ₀ a₀ θ,
    ← mul_left_comm (σ₀ ^ (-(n₀ : ℝ) * a₀)), ← Real.exp_add]
  have hexp_split :
      -(1 / (2 * σsq)) * (sumSq y - 2 * (n : ℝ) * sampleMean y * θ + (n : ℝ) * θ ^ 2) +
        (-(1 / 2) * ((a₀ * (n₀ : ℝ) / σ₀ ^ 2) * θ ^ 2 -
          2 * (a₀ * (n₀ : ℝ) * sampleMean y₀ / σ₀ ^ 2) * θ) - a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) =
      -(1 / 2) * (((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀ ^ 2) * θ ^ 2 -
        2 * ((n : ℝ) * sampleMean y / σsq + a₀ * (n₀ : ℝ) * sampleMean y₀ / σ₀ ^ 2) * θ) +
        (-sumSq y / (2 * σsq)) + (-a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) := by ring
  rw [hexp_split, Real.exp_add, Real.exp_add, exp_neg_half_quad_eq_normalDensity ha]
  simp only [singleNPPPostStd_def, singleNPPPostVar_def, singleNPPCondPosterior_def,
    singleNPPPostMean_def]
  ring

/-- Cancellation of $\sigma_0^{-n_0 a_0}$ and $\sum y_{0i}^2$ terms in `singleNPPJointPriorKernel`
(Appendix A.1, lines 456–457). -/
theorem singleNPPJointPriorKernel_div_eq {n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y₀ : Fin n₀ → ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ : ℝ → ℝ) (θ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    singleNPPJointPriorKernel y₀ σ₀ π_a₀ θ a₀ =
      (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ * √a₀ *
        rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * π_a₀ a₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  rw [singleNPPJointPriorKernel_def, singleHistDiscountedLikelihood_eq_centered_exp hn₀ y₀ hσ₀ a₀ θ,
    singleNPPNormalizingConst_eq hn₀ y₀ hσ₀ ha₀]
  have h1 : σ₀ ^ (-(n₀ : ℝ) * a₀) ≠ 0 := (Real.rpow_pos_of_pos hσ₀ _).ne'
  have h2 : rexp (-(n₀ : ℝ) * a₀ / (2 * σ₀ ^ 2) *
      (-sampleMean y₀ ^ 2 + sumSq y₀ / (n₀ : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  have hsqrt : √(2 * π * σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) = √(2 * π * σ₀ ^ 2 / (n₀ : ℝ)) / √a₀ := by
    rw [← Real.sqrt_div (by positivity), div_div]
  have h3 : √(2 * π * σ₀ ^ 2 / (n₀ : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h4 : √a₀ ≠ 0 := Real.sqrt_ne_zero'.mpr ha₀
  rw [hsqrt]; field_simp

/-- Factored form of `singleNPPJointPosteriorKernel` in terms of $\sigma_p, \mu_p$, and
$N(\theta \mid \mu_p, \sigma_p^2)$ (Appendix A.1, lines 466–469 and 530–532). -/
theorem singleNPPJointPosteriorKernel_eq {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (y₀ : Fin n₀ → ℝ) {σsq σ₀ : ℝ} (hσsq : 0 < σsq) (hσ₀ : 0 < σ₀)
    (π_a₀ : ℝ → ℝ) (θ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀ =
      (√(n₀ : ℝ) / σ₀ * rexp (-sumSq y / (2 * σsq))) *
        (singleNPPPostStd n σsq n₀ (σ₀ ^ 2) a₀ *
          rexp (singleNPPPostMean n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ ^ 2 /
            (2 * singleNPPPostVar n σsq n₀ (σ₀ ^ 2) a₀) -
            (n₀ : ℝ) * a₀ * sampleMean y₀ ^ 2 / (2 * σ₀ ^ 2)) *
          √a₀ * singleNPPCondPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ θ *
          π_a₀ a₀) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hn₀' : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
  rw [singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_def, ← mul_assoc, mul_div_assoc',
    singleNPPPowerPriorPart_eq hn hn₀ y y₀ hσsq hσ₀ ha₀ θ,
    singleNPPNormalizingConst_eq hn₀ y₀ hσ₀ ha₀]
  have hexp_denom : -(n₀ : ℝ) * a₀ / (2 * σ₀ ^ 2) * (-sampleMean y₀ ^ 2 + sumSq y₀ / (n₀ : ℝ)) =
      ((n₀ : ℝ) * a₀ * sampleMean y₀ ^ 2 / (2 * σ₀ ^ 2)) + (-a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) := by
    field_simp; ring
  have hsqrt_denom : √(2 * π * σ₀ ^ 2 / ((n₀ : ℝ) * a₀)) =
      √(2 * π) * σ₀ / (√(n₀ : ℝ) * √a₀) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₀.le,
      Real.sqrt_mul hn₀_pos.le]
  rw [hexp_denom, Real.exp_add, hsqrt_denom, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  have h1 : σ₀ ^ (-(n₀ : ℝ) * a₀) ≠ 0 := (Real.rpow_pos_of_pos hσ₀ _).ne'
  have h2 : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h3 : σ₀ ≠ 0 := hσ₀.ne'
  have h4 : √(n₀ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn₀_pos
  have h5 : √a₀ ≠ 0 := Real.sqrt_ne_zero'.mpr ha₀
  have h6 : rexp ((n₀ : ℝ) * a₀ * sampleMean y₀ ^ 2 / (2 * σ₀ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have h7 : rexp (-a₀ * sumSq y₀ / (2 * σ₀ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  set S := singleNPPPostStd n σsq n₀ (σ₀ ^ 2) a₀
  set C := singleNPPCondPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ θ
  set E := rexp (singleNPPPostMean n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) a₀ ^ 2 /
    (2 * singleNPPPostVar n σsq n₀ (σ₀ ^ 2) a₀))
  field_simp [h1, h2, h3, h4, h5, h6, h7]

/-! ### Appendix A.1: Proper-Hyperprior BHM Marginalization and Errata -/

lemma singleBHMU_pos {v νsq : ℝ} (hv : 0 < v) (hνsq : 0 < νsq) : 0 < singleBHMU v νsq := by
  rw [singleBHMU_def]; positivity

lemma singleBHMW_pos (n₀ : ℕ) {σ₀sq v νsq : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) (hνsq : 0 < νsq) : 0 < singleBHMW n₀ σ₀sq v νsq := by
  have hU : 0 < singleBHMU v νsq := singleBHMU_pos hv hνsq
  have hdiff : 0 < 1 / v - (1 / v ^ 2) / singleBHMU v νsq := by
    have h1 : 1 / v - (1 / v ^ 2) / singleBHMU v νsq =
        (1 / v + 1 / νsq) / (v * singleBHMU v νsq) := by
      have hv' : v ≠ 0 := hv.ne'
      have hν' : νsq ≠ 0 := hνsq.ne'
      have hU' : singleBHMU v νsq ≠ 0 := hU.ne'
      rw [singleBHMU_def] at hU' ⊢; field_simp; ring
    rw [h1]; positivity
  rw [singleBHMW_def, add_sub_assoc]
  exact add_pos_of_nonneg_of_pos (by positivity) hdiff

lemma singleBHMA_pos {n n₀ : ℕ} (hn : n ≠ 0) {σsq σ₀sq v νsq : ℝ}
    (hσsq : 0 < σsq) (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) (hνsq : 0 < νsq) :
    0 < singleBHMA n σsq n₀ σ₀sq v νsq := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hU := singleBHMU_pos hv hνsq
  have hW := singleBHMW_pos n₀ hσ₀sq hv hνsq
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hU' : singleBHMU v νsq ≠ 0 := hU.ne'
  let P : ℝ := v ^ 2 * singleBHMU v νsq
  let d : ℝ := 1 / v - 1 / P
  have hP : 0 < P := mul_pos (sq_pos_of_pos hv) hU
  have hd_eq : d = (1 / v + 1 / νsq) / (v * singleBHMU v νsq) := by
    dsimp [d, P]; rw [singleBHMU_def] at hU' ⊢; field_simp; ring
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hdP : d * P = 1 + v / νsq := by
    dsimp [d, P]; rw [singleBHMU_def] at hU' ⊢; field_simp; ring
  have hW_eq : singleBHMW n₀ σ₀sq v νsq = (n₀ : ℝ) / σ₀sq + d := by
    dsimp [d, P]; rw [singleBHMW_def, div_div]; ring
  have hden_pos : 0 < P ^ 2 * singleBHMW n₀ σ₀sq v νsq := mul_pos (sq_pos_of_pos hP) hW
  have hnum_eq : d - 1 / (P ^ 2 * singleBHMW n₀ σ₀sq v νsq) =
      (d * P ^ 2 * ((n₀ : ℝ) / σ₀sq) + (2 * v / νsq + (v / νsq) ^ 2)) /
        (P ^ 2 * singleBHMW n₀ σ₀sq v νsq) := by
    rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne', hW_eq]
    have hsq : (d * P) ^ 2 - 1 = 2 * v / νsq + (v / νsq) ^ 2 := by rw [hdP]; ring
    linarith [hsq]
  have hnum_pos : 0 < d - 1 / (P ^ 2 * singleBHMW n₀ σ₀sq v νsq) := by
    rw [hnum_eq]
    exact div_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) hden_pos
  rw [singleBHMA_def, add_sub_assoc, add_sub_assoc]
  exact add_pos (by positivity) hnum_pos

/-- Inner Gaussian integral over $\mu \in \mathbb{R}$ in the proper-hyperprior BHM
(Appendix A.1, lines 480–483). -/
theorem integral_singleBHM_mu {v νsq : ℝ} (hv : 0 < v) (hνsq : 0 < νsq) (θ θ₀ α : ℝ) :
    (∫ μ : ℝ, rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq))) =
      √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
          (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)) := by
  have hU : 0 < singleBHMU v νsq := singleBHMU_pos hv hνsq
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hrew : ∀ μ : ℝ, -((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq) =
      -(1 / 2) * (singleBHMU v νsq * μ ^ 2 - 2 * ((θ + θ₀) / v + α / νsq) * μ) +
        (-(θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)) := fun μ ↦ by
    rw [singleBHMU_def]; field_simp; ring
  simp_rw [hrew]; rw [integral_exp_neg_half_quad hU]; congr 2; ring

/-- Second Gaussian integral over $\theta_0 \in \mathbb{R}$ in the proper-hyperprior BHM in terms
of $U$ and $W$ (Appendix A.1, lines 492–500). -/
theorem integral_singleBHM_theta0 (n₀ : ℕ) {σ₀sq v νsq : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) (hνsq : 0 < νsq) (y₀Bar θ α : ℝ) :
    (∫ θ₀ : ℝ, rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
        ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq))) =
      √(2 * π) * (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (((n₀ : ℝ) * y₀Bar / σ₀sq + (θ / v ^ 2) / singleBHMU v νsq +
          (α / (v * νsq)) / singleBHMU v νsq) ^ 2 / (2 * singleBHMW n₀ σ₀sq v νsq) +
          ((θ / v) ^ 2 + 2 * θ * α / (v * νsq) + α ^ 2 / νsq ^ 2) /
            (2 * singleBHMU v νsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq)) := by
  have hU : 0 < singleBHMU v νsq := singleBHMU_pos hv hνsq
  have hW : 0 < singleBHMW n₀ σ₀sq v νsq := singleBHMW_pos n₀ hσ₀sq hv hνsq
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hU' : singleBHMU v νsq ≠ 0 := hU.ne'
  have hrew : ∀ θ₀ : ℝ,
      -(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
        ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) =
      -(1 / 2) * (singleBHMW n₀ σ₀sq v νsq * θ₀ ^ 2 -
        2 * ((n₀ : ℝ) * y₀Bar / σ₀sq + (θ / v ^ 2) / singleBHMU v νsq +
          (α / (v * νsq)) / singleBHMU v νsq) * θ₀) +
        (((θ / v) ^ 2 + 2 * θ * α / (v * νsq) + α ^ 2 / νsq ^ 2) /
          (2 * singleBHMU v νsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq)) := fun θ₀ ↦ by
    rw [singleBHMW_def]; field_simp; ring
  simp_rw [hrew]; rw [integral_exp_neg_half_quad hW]; congr 2; ring

/-- Algebraic reorganization of the $\theta$-dependent exponent in the proper-hyperprior BHM into
$-\frac{1}{2}(A \theta^2 - 2 B \theta)$ (Appendix A.1, lines 510–514). -/
theorem singleBHMProper_theta_exponent_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar α v νsq θ : ℝ) :
    (n : ℝ) * yBar * θ / σsq - (n : ℝ) * θ ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) +
      (1 / 2) * (θ ^ 2 / v ^ 2) / singleBHMU v νsq + (θ * α / (v * νsq)) / singleBHMU v νsq +
      (1 / 2) * (((θ / v ^ 2) / singleBHMU v νsq) ^ 2 +
        2 * ((θ / v ^ 2) / singleBHMU v νsq) *
          ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq)) /
        singleBHMW n₀ σ₀sq v νsq =
      -(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
        2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ) := by
  rw [singleBHMA_def, singleBHMB_def]; simp only [div_div]; ring

/-- Closed-form evaluation of `singleBHMProperThetaVKernel` in terms of `singleBHMU`, `singleBHMW`,
`singleBHMA`, and `singleBHMB` (Appendix A.1, lines 503–513). -/
theorem singleBHMProperThetaVKernel_eq (n : ℕ) {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ)
    (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar α : ℝ) {νsq v : ℝ} (hνsq : 0 < νsq)
    (hv : 0 < v) (π_v : ℝ → ℝ) (θ : ℝ) :
    singleBHMProperThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ v =
      (2 * π / v) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) * π_v v *
        rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
          α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
          ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
            (2 * singleBHMW n₀ σ₀sq v νsq)) *
        rexp (-(1 / 2) * (singleBHMA n σsq n₀ σ₀sq v νsq * θ ^ 2 -
          2 * singleBHMB n σsq yBar n₀ σ₀sq y₀Bar α v νsq * θ)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hν' : νsq ≠ 0 := hνsq.ne'
  have hσsq' : σsq ≠ 0 := hσsq.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hU' : (singleBHMU v νsq) ≠ 0 := (singleBHMU_pos hv hνsq).ne'
  have hW' : (singleBHMW n₀ σ₀sq v νsq) ≠ 0 := (singleBHMW_pos n₀ hσ₀sq hv hνsq).ne'
  rw [singleBHMProperThetaVKernel_def]
  have hmu : ∀ θ₀ : ℝ,
      (∫ μ : ℝ, singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) =
      ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq))) *
        rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
          ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by
    intro θ₀
    have hsplit : (fun μ : ℝ ↦
          singleBHMProperJointKernel n σsq yBar n₀ σ₀sq y₀Bar α νsq π_v θ θ₀ μ v) =
        fun μ : ℝ ↦ ((1 / v) * π_v v *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
          rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq)) := by
      ext μ
      rw [singleBHMProperJointKernel_def]
      have hmul : ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
            rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq)) =
          (1 / v) * (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
            rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) - (μ - α) ^ 2 / (2 * νsq))) *
            π_v v := by ring
      rw [hmul, ← Real.exp_add]; congr 3; ring
    rw [hsplit, integral_const_mul, integral_singleBHM_mu hv hνsq θ θ₀ α]
    have hexp : (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) +
          (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
            (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)) =
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq)) +
          (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
            ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq)) := by ring
    calc ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
          (√(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
            rexp (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
              (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq)))
        = ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ))) *
            (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
              (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
            rexp (((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq) -
              (θ ^ 2 + θ₀ ^ 2) / (2 * v) - α ^ 2 / (2 * νsq))) := by ring
      _ = ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ))) *
            (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) -
              α ^ 2 / (2 * νsq)) *
            rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) - θ₀ ^ 2 / (2 * v) +
              ((θ + θ₀) / v + α / νsq) ^ 2 / (2 * singleBHMU v νsq))) := by
            rw [← Real.exp_add, hexp, Real.exp_add]
      _ = _ := by ring
  simp_rw [hmu]
  rw [integral_const_mul, integral_singleBHM_theta0 n₀ hσ₀sq hv hνsq y₀Bar θ α]
  have hpi : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have hexp_all :
      (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq)) +
        (((n₀ : ℝ) * y₀Bar / σ₀sq + (θ / v ^ 2) / singleBHMU v νsq +
          (α / (v * νsq)) / singleBHMU v νsq) ^ 2 / (2 * singleBHMW n₀ σ₀sq v νsq) +
          ((θ / v) ^ 2 + 2 * θ * α / (v * νsq) + α ^ 2 / νsq ^ 2) /
            (2 * singleBHMU v νsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq)) =
      (-(n : ℝ) * yBar ^ 2 / (2 * σsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) -
          α ^ 2 / (2 * νsq) + (α / νsq) ^ 2 / (2 * singleBHMU v νsq) +
          ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq) ^ 2 /
            (2 * singleBHMW n₀ σ₀sq v νsq)) +
        ((n : ℝ) * yBar * θ / σsq - (n : ℝ) * θ ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) +
          (1 / 2) * (θ ^ 2 / v ^ 2) / singleBHMU v νsq + (θ * α / (v * νsq)) / singleBHMU v νsq +
          (1 / 2) * (((θ / v ^ 2) / singleBHMU v νsq) ^ 2 +
            2 * ((θ / v ^ 2) / singleBHMU v νsq) *
              ((n₀ : ℝ) * y₀Bar / σ₀sq + (α / (v * νsq)) / singleBHMU v νsq)) /
            singleBHMW n₀ σ₀sq v νsq) := by
    field_simp; ring
  calc ((1 / v) * π_v v * √(2 * π) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq))) *
        (√(2 * π) * (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) *
          rexp (((n₀ : ℝ) * y₀Bar / σ₀sq + (θ / v ^ 2) / singleBHMU v νsq +
            (α / (v * νsq)) / singleBHMU v νsq) ^ 2 / (2 * singleBHMW n₀ σ₀sq v νsq) +
            ((θ / v) ^ 2 + 2 * θ * α / (v * νsq) + α ^ 2 / νsq ^ 2) /
              (2 * singleBHMU v νsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq)))
      = ((1 / v) * (√(2 * π) * √(2 * π)) * (singleBHMU v νsq) ^ (-(1 / 2 : ℝ)) *
          (singleBHMW n₀ σ₀sq v νsq) ^ (-(1 / 2 : ℝ)) * π_v v) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) - α ^ 2 / (2 * νsq)) *
            rexp (((n₀ : ℝ) * y₀Bar / σ₀sq + (θ / v ^ 2) / singleBHMU v νsq +
              (α / (v * νsq)) / singleBHMU v νsq) ^ 2 / (2 * singleBHMW n₀ σ₀sq v νsq) +
              ((θ / v) ^ 2 + 2 * θ * α / (v * νsq) + α ^ 2 / νsq ^ 2) /
                (2 * singleBHMU v νsq) - (n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq))) := by ring
    _ = _ := by
        rw [hpi, ← Real.exp_add, hexp_all, singleBHMProper_theta_exponent_eq, Real.exp_add]
        ring

/-- Literal expression printed in Appendix A.1 of `paper2_JBS.tex` (`+ 1 / (v^2 U)` instead of
`- 1 / (v^2 U)`). -/
noncomputable def singleBHMALiteralPrinted (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq v νsq : ℝ) : ℝ :=
  (n : ℝ) / σsq + 1 / v + 1 / (v ^ 2 * singleBHMU v νsq) -
    1 / ((v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq)

/-- Counterexample witnessing the printed sign typo in $A$ in Appendix A.1 of `paper2_JBS.tex`
($+ 1 / (v^2 U)$ vs. $- 1 / (v^2 U)$) for every $v, \nu^2 > 0$. -/
theorem singleBHMA_printed_sign_discrepancy (n : ℕ) (σsq : ℝ) (n₀ : ℕ) (σ₀sq : ℝ)
    {v νsq : ℝ} (hv : 0 < v) (hνsq : 0 < νsq) :
    singleBHMALiteralPrinted n σsq n₀ σ₀sq v νsq ≠
      singleBHMA n σsq n₀ σ₀sq v νsq := by
  have hU : 0 < singleBHMU v νsq := singleBHMU_pos hv hνsq
  have hpos : 0 < 1 / (v ^ 2 * singleBHMU v νsq) := by positivity
  rw [singleBHMALiteralPrinted, singleBHMA_def]
  intro h
  linarith

/-- Appendix A.1 prefactor discrepancy in `paper2_JBS.tex`: `(1/v) * (2/v)^(-1/2) = (2v)^(-1/2)`,
whereas Appendix A.1 prints `2 v^(-1/2)`. -/
theorem singleBHM_line520_prefactor_discrepancy (n₀ : ℕ) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    (1 / v) * (2 / v) ^ (-(1 / 2 : ℝ)) * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) ^ (-(1 / 2 : ℝ)) =
      √(singleDiscountMap n₀ σ₀sq v) ∧
      (1 / v) * (2 / v) ^ (-(1 / 2 : ℝ)) ≠ 2 * v ^ (-(1 / 2 : ℝ)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hW : 0 < (n₀ : ℝ) / σ₀sq + 1 / (2 * v) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hleft : (1 / v) * (2 / v) ^ (-(1 / 2 : ℝ)) = (2 * v) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, one_div, ← mul_inv]
    congr 1
    calc v * √(2 / v) = √(v ^ 2) * √(2 / v) := by rw [Real.sqrt_sq hv.le]
      _ = √(v ^ 2 * (2 / v)) := (Real.sqrt_mul (sq_nonneg v) _).symm
      _ = √(2 * v) := by congr 1; field_simp
  refine ⟨?_, ?_⟩
  · rw [hleft, ← Real.mul_rpow (by positivity) hW.le, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, singleDiscountMap_def]
    congr 2; field_simp
  · rw [hleft, Real.rpow_neg (by positivity), Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ne_eq]
    intro h
    have hmul : √v = 2 * √(2 * v) := by
      have h1 : (√(2 * v))⁻¹ = 2 * (√v)⁻¹ := h
      have h2 := congrArg (fun x ↦ √v * √(2 * v) * x) h1
      have ha : √(2 * v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have hb : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
      field_simp [ha, hb] at h2
      linarith
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hmul
    simp only [mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * v)] at hsq
    nlinarith

/-- Appendix A.1 exponent identity: substituting $a_0 = f(v)$ makes
$a_0 (1 + 2 v n_0 / \sigma_0^2) = 1$, so the intermediate exponent collapses to a constant in $v$
(as simplified in the final step of Appendix A.1 in `paper2_JBS.tex`). -/
theorem singleBHM_line541_exponent_const (n₀ : ℕ) {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v)
    (y₀Bar : ℝ) :
    -(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / (2 * σ₀sq) * y₀Bar ^ 2 *
        (1 + 2 * v * (n₀ : ℝ) / σ₀sq) =
      -(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) := by
  have hden : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  rw [singleDiscountMap_def]; field_simp; ring

/-- Proportionality check for the uncollapsed exponent: whenever $n_0 \ne 0$, $\sigma_0^2 > 0$,
and $\bar{y}_0 \ne 0$, the product $\exp(-n_0 a_0 \bar{y}_0^2 / (2\sigma_0^2)) \lvert f'(v)\rvert$
is not proportional to $(2 v n_0 / \sigma_0^2 + 1)^{-2}$ because $a_0 = f(v)$ varies strictly with
$v$, explaining why $a_0$ must be eliminated in the final step of Appendix A.1 in
`paper2_JBS.tex`. -/
theorem singleBHM_line544_discrepancy {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq y₀Bar : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hy₀ : y₀Bar ≠ 0) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hvne : v₁ ≠ v₂) :
    let ratio : ℝ → ℝ := fun v ↦
      rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / (2 * σ₀sq) * y₀Bar ^ 2) *
        singleDiscountAbsDeriv n₀ σ₀sq v / singleDiscountJacobianFactor n₀ σ₀sq v
    ratio v₁ ≠ ratio v₂ := by
  intro ratio h
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hr : ∀ v : ℝ, 0 < v →
      ratio v = (2 * (n₀ : ℝ) / σ₀sq) *
        rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / (2 * σ₀sq) * y₀Bar ^ 2) := fun v hv ↦ by
    dsimp [ratio]
    rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]
    have hden : 0 < 2 * v * (n₀ : ℝ) / σ₀sq + 1 :=
      add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
    have hpow : (2 * v * (n₀ : ℝ) / σ₀sq + 1) ^ (-2 : ℤ) ≠ 0 := (zpow_pos hden (-2)).ne'
    field_simp [hpow]
  rw [hr v₁ hv₁, hr v₂ hv₂] at h
  have hfac : 2 * (n₀ : ℝ) / σ₀sq ≠ 0 := by positivity
  have hexp := Real.exp_eq_exp.mp (mul_left_cancel₀ hfac h)
  have hcoeff : -((n₀ : ℝ) / (2 * σ₀sq) * y₀Bar ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (by positivity)
  have hmap : singleDiscountMap n₀ σ₀sq v₁ = singleDiscountMap n₀ σ₀sq v₂ := by
    apply mul_left_cancel₀ hcoeff
    calc -((n₀ : ℝ) / (2 * σ₀sq) * y₀Bar ^ 2) * singleDiscountMap n₀ σ₀sq v₁
        = -(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v₁ / (2 * σ₀sq) * y₀Bar ^ 2 := by ring
      _ = -(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v₂ / (2 * σ₀sq) * y₀Bar ^ 2 := hexp
      _ = -((n₀ : ℝ) / (2 * σ₀sq) * y₀Bar ^ 2) * singleDiscountMap n₀ σ₀sq v₂ := by ring
  rw [singleDiscountMap_def, singleDiscountMap_def, one_div, one_div, inv_inj] at hmap
  have hlin : 2 * v₁ * (n₀ : ℝ) / σ₀sq = 2 * v₂ * (n₀ : ℝ) / σ₀sq := by linarith
  have hdiv : (2 * (n₀ : ℝ) / σ₀sq) * v₁ = (2 * (n₀ : ℝ) / σ₀sq) * v₂ := by
    calc (2 * (n₀ : ℝ) / σ₀sq) * v₁ = 2 * v₁ * (n₀ : ℝ) / σ₀sq := by ring
      _ = 2 * v₂ * (n₀ : ℝ) / σ₀sq := hlin
      _ = (2 * (n₀ : ℝ) / σ₀sq) * v₂ := by ring
  exact hvne (mul_left_cancel₀ hfac hdiv)

lemma tendsto_singleBHMU_atTop (v : ℝ) :
    Tendsto (fun νsq : ℝ ↦ singleBHMU v νsq) atTop (𝓝 (2 / v)) := by
  simpa [singleBHMU_def] using
    tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)

lemma tendsto_singleBHMW_atTop (n₀ : ℕ) (σ₀sq : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun νsq : ℝ ↦ singleBHMW n₀ σ₀sq v νsq) atTop
      (𝓝 ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))) := by
  have hv' : v ≠ 0 := hv.ne'
  have h2v : (2 / v : ℝ) ≠ 0 := by positivity
  have hlim : (n₀ : ℝ) / σ₀sq + 1 / v - (1 / v ^ 2) / (2 / v) =
      (n₀ : ℝ) / σ₀sq + 1 / (2 * v) := by field_simp; ring
  have hfun : (fun νsq : ℝ ↦ singleBHMW n₀ σ₀sq v νsq) =
      fun νsq : ℝ ↦ (n₀ : ℝ) / σ₀sq + 1 / v - (1 / v ^ 2) / singleBHMU v νsq := by
    ext νsq; exact singleBHMW_def n₀ σ₀sq v νsq
  rw [hfun, ← hlim]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.div (tendsto_singleBHMU_atTop v) h2v)

/-- Flat-hyperprior limit $A(\nu^2) \to A_\infty(v)$ as $\nu^2 \to \infty$
(Appendix A.1, line 515). -/
theorem tendsto_singleBHMA_atTop (n : ℕ) (σsq : ℝ) (n₀ : ℕ) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    Tendsto (fun νsq : ℝ ↦ singleBHMA n σsq n₀ σ₀sq v νsq) atTop
      (𝓝 (singleBHMALimit n σsq n₀ σ₀sq v)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hW_lim_pos : 0 < (n₀ : ℝ) / σ₀sq + 1 / (2 * v) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hU_mul : Tendsto (fun νsq : ℝ ↦ v ^ 2 * singleBHMU v νsq) atTop (𝓝 (2 * v)) := by
    have heq : v ^ 2 * (2 / v) = 2 * v := by field_simp
    rw [← heq]; exact tendsto_const_nhds.mul (tendsto_singleBHMU_atTop v)
  have h1 : Tendsto (fun νsq : ℝ ↦ 1 / (v ^ 2 * singleBHMU v νsq)) atTop (𝓝 (1 / (2 * v))) :=
    tendsto_const_nhds.div hU_mul (by positivity)
  have h2_denom :
      Tendsto (fun νsq : ℝ ↦ (v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq)
        atTop (𝓝 ((2 * v) ^ 2 * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)))) :=
    (hU_mul.pow 2).mul (tendsto_singleBHMW_atTop n₀ σ₀sq hv)
  have h2 :
      Tendsto (fun νsq : ℝ ↦ 1 / ((v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq))
        atTop (𝓝 (1 / ((2 * v) ^ 2 * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))))) :=
    tendsto_const_nhds.div h2_denom (by positivity)
  have hlim_eq : (n : ℝ) / σsq + 1 / v - 1 / (2 * v) -
      1 / ((2 * v) ^ 2 * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))) =
      singleBHMALimit n σsq n₀ σ₀sq v := by
    have hW_ne : (n₀ : ℝ) / σ₀sq + 1 / (2 * v) ≠ 0 := hW_lim_pos.ne'
    rw [singleBHMALimit_def]; field_simp; ring
  have hfun : (fun νsq : ℝ ↦ singleBHMA n σsq n₀ σ₀sq v νsq) =
      fun νsq : ℝ ↦ (n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * singleBHMU v νsq) -
        1 / ((v ^ 2 * singleBHMU v νsq) ^ 2 * singleBHMW n₀ σ₀sq v νsq) := by
    ext νsq; exact singleBHMA_def n σsq n₀ σ₀sq v νsq
  rw [hfun, ← hlim_eq]; exact (tendsto_const_nhds.sub h1).sub h2

/-- Flat-hyperprior limit $B(\alpha = 0, \nu^2) \to B_\infty(v)$ as $\nu^2 \to \infty$
(Appendix A.1, line 515). -/
theorem tendsto_singleBHMB_zero_atTop (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ}
    (y₀Bar : ℝ) {v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    Tendsto (fun νsq : ℝ ↦ singleBHMB n σsq yBar n₀ σ₀sq y₀Bar 0 v νsq) atTop
      (𝓝 (singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v)) := by
  have hv' : v ≠ 0 := hv.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hW_lim_pos : 0 < (n₀ : ℝ) / σ₀sq + 1 / (2 * v) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hU_mul : Tendsto (fun νsq : ℝ ↦ v ^ 2 * singleBHMU v νsq) atTop (𝓝 (2 * v)) := by
    have heq : v ^ 2 * (2 / v) = 2 * v := by field_simp
    rw [← heq]; exact tendsto_const_nhds.mul (tendsto_singleBHMU_atTop v)
  have hdenom :
      Tendsto (fun νsq : ℝ ↦ v ^ 2 * singleBHMU v νsq * singleBHMW n₀ σ₀sq v νsq)
        atTop (𝓝 (2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)))) :=
    hU_mul.mul (tendsto_singleBHMW_atTop n₀ σ₀sq hv)
  have hfun : (fun νsq : ℝ ↦ singleBHMB n σsq yBar n₀ σ₀sq y₀Bar 0 v νsq) =
      fun νsq : ℝ ↦ (n : ℝ) * yBar / σsq + ((n₀ : ℝ) * y₀Bar / σ₀sq) /
        (v ^ 2 * singleBHMU v νsq * singleBHMW n₀ σ₀sq v νsq) := by
    ext νsq; simp [singleBHMB_def]
  have hlim_eq : (n : ℝ) * yBar / σsq +
      ((n₀ : ℝ) * y₀Bar / σ₀sq) / (2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))) =
      singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v := by
    have hW_ne : (n₀ : ℝ) / σ₀sq + 1 / (2 * v) ≠ 0 := hW_lim_pos.ne'
    have h1 : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 := by positivity
    rw [singleBHMBLimit_def]; field_simp; ring
  rw [hfun, ← hlim_eq]; exact tendsto_const_nhds.add (tendsto_const_nhds.div hdenom (by positivity))

/-! ### Variance-to-Discounting Bijection and Conditional Posterior Matching -/

lemma singleDiscountMap_pos (n₀ : ℕ) {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    0 < singleDiscountMap n₀ σ₀sq v := by
  rw [singleDiscountMap_def]
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)

lemma singleDiscountMap_lt_one {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) : singleDiscountMap n₀ σ₀sq v < 1 := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  rw [singleDiscountMap_def, div_lt_iff₀ (by positivity), one_mul, lt_add_iff_pos_left]; positivity

lemma singleDiscountMap_mem_Ioo {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : v ∈ Ioi (0 : ℝ)) :
    singleDiscountMap n₀ σ₀sq v ∈ Ioo (0 : ℝ) 1 :=
  ⟨singleDiscountMap_pos n₀ hσ₀sq hv, singleDiscountMap_lt_one hn₀ hσ₀sq hv⟩

lemma singleDiscountMapInv_pos {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq a₀ : ℝ}
    (hσ₀sq : 0 < σ₀sq) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) : 0 < singleDiscountMapInv n₀ σ₀sq a₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have h1 : 0 < 1 / a₀ - 1 := sub_pos.mpr ((one_lt_div ha₀.1).mpr ha₀.2)
  rw [singleDiscountMapInv_def]; positivity

lemma singleDiscountMap_singleDiscountMapInv {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq a₀ : ℝ}
    (hσ₀sq : 0 < σ₀sq) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) :
    singleDiscountMap n₀ σ₀sq (singleDiscountMapInv n₀ σ₀sq a₀) = a₀ := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have ha₀' : a₀ ≠ 0 := ha₀.1.ne'
  rw [singleDiscountMap_def, singleDiscountMapInv_def]; field_simp; ring

lemma singleDiscountMapInv_singleDiscountMap {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    singleDiscountMapInv n₀ σ₀sq (singleDiscountMap n₀ σ₀sq v) = v := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hdenom : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  rw [singleDiscountMapInv_def, singleDiscountMap_def]; field_simp; ring

theorem singleDiscountMap_bijOn {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) :
    BijOn (singleDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) (Ioo (0 : ℝ) 1) := by
  refine ⟨fun v hv ↦ singleDiscountMap_mem_Ioo hn₀ hσ₀sq hv, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    have h1 := congrArg (singleDiscountMapInv n₀ σ₀sq) hEq
    rwa [singleDiscountMapInv_singleDiscountMap hn₀ hσ₀sq hv₁,
      singleDiscountMapInv_singleDiscountMap hn₀ hσ₀sq hv₂] at h1
  · intro a₀ ha₀
    exact ⟨singleDiscountMapInv n₀ σ₀sq a₀, singleDiscountMapInv_pos hn₀ hσ₀sq ha₀,
      singleDiscountMap_singleDiscountMapInv hn₀ hσ₀sq ha₀⟩

theorem image_singleDiscountMap_Ioi {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) :
    singleDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
  (singleDiscountMap_bijOn hn₀ hσ₀sq).image_eq

theorem hasDerivAt_singleDiscountMap (n₀ : ℕ) {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    HasDerivAt (singleDiscountMap n₀ σ₀sq) (-singleDiscountAbsDeriv n₀ σ₀sq v) v := by
  have hdenom_pos : 0 < 2 * v * (n₀ : ℝ) / σ₀sq + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hg : HasDerivAt (fun x : ℝ ↦ 2 * x * (n₀ : ℝ) / σ₀sq + 1) (2 * (n₀ : ℝ) / σ₀sq) v := by
    have hlin : (fun x : ℝ ↦ 2 * x * (n₀ : ℝ) / σ₀sq + 1) =
        fun x : ℝ ↦ x * (2 * (n₀ : ℝ) / σ₀sq) + 1 := by ext x; ring
    rw [hlin]
    simpa using (hasDerivAt_id v).mul_const (2 * (n₀ : ℝ) / σ₀sq) |>.add_const 1
  have hinv : HasDerivAt (fun x : ℝ ↦ (2 * x * (n₀ : ℝ) / σ₀sq + 1)⁻¹)
      (-(2 * (n₀ : ℝ) / σ₀sq) / (2 * v * (n₀ : ℝ) / σ₀sq + 1) ^ 2) v := hg.inv hdenom_pos.ne'
  have hfun : (fun x : ℝ ↦ (2 * x * (n₀ : ℝ) / σ₀sq + 1)⁻¹) = singleDiscountMap n₀ σ₀sq := by
    ext x; simp [singleDiscountMap_def]
  rw [hfun] at hinv; convert hinv using 1
  rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def, zpow_neg,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; ring

theorem abs_deriv_singleDiscountMap (n₀ : ℕ) {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    |deriv (singleDiscountMap n₀ σ₀sq) v| = singleDiscountAbsDeriv n₀ σ₀sq v := by
  have hdenom_pos : 0 < 2 * v * (n₀ : ℝ) / σ₀sq + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have hnonneg : 0 ≤ singleDiscountAbsDeriv n₀ σ₀sq v := by
    rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]; positivity
  rw [(hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).deriv, abs_neg, abs_of_nonneg hnonneg]

lemma singleBHMALimit_eq_inv_singleNPPPostVar (n : ℕ) (σsq : ℝ) (n₀ : ℕ)
    {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    singleBHMALimit n σsq n₀ σ₀sq v =
      (n : ℝ) / σsq + (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / σ₀sq := by
  have hv' : v ≠ 0 := hv.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hdenom : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  have hW : (n₀ : ℝ) / σ₀sq + 1 / (2 * v) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  rw [singleBHMALimit_def, singleDiscountMap_def]; field_simp

lemma singleBHMBLimit_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (y₀Bar : ℝ) {v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    singleBHMBLimit n σsq yBar n₀ σ₀sq y₀Bar v =
      (n : ℝ) * yBar / σsq + (n₀ : ℝ) * y₀Bar * singleDiscountMap n₀ σ₀sq v / σ₀sq := by
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hdenom : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  have hdenom2 : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 := by rw [add_comm]; exact hdenom
  rw [singleBHMBLimit_def, singleDiscountMap_def]; field_simp; ring

theorem singleBHMPostVar_eq_singleNPPPostVar_iff (n : ℕ) {n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (σsq : ℝ) {σ₀sq v : ℝ} (a₀ : ℝ) (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    singleBHMPostVar n σsq n₀ σ₀sq v = singleNPPPostVar n σsq n₀ σ₀sq a₀ ↔
      a₀ = singleDiscountMap n₀ σ₀sq v := by
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  rw [singleBHMPostVar_def, singleNPPPostVar_def,
    singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv, inv_inj]
  constructor
  · intro h
    have h2 : (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v = a₀ * (n₀ : ℝ) :=
      (div_left_inj₀ hσ₀').mp (add_left_cancel h)
    exact mul_right_cancel₀ hn₀' (by linarith)
  · rintro rfl; ring

lemma singleBHMPostMean_eq_singleNPPPostMean_of_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (y₀Bar : ℝ) {v a₀ : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v)
    (ha₀ : a₀ = singleDiscountMap n₀ σ₀sq v) :
    singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v =
      singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀ := by
  subst ha₀
  rw [singleBHMPostMean_def, singleNPPPostMean_def,
    singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv,
    singleBHMBLimit_eq n σsq yBar n₀ y₀Bar hσ₀sq hv]; ring

theorem singleBHMPostMean_eq_singleNPPPostMean_iff {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    {σsq yBar σ₀sq y₀Bar v a₀ : ℝ} (hσsq : 0 < σsq) (hσ₀sq : 0 < σ₀sq)
    (hy : yBar ≠ y₀Bar) (hv : 0 < v) (ha₀ : 0 < a₀) :
    singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v =
      singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀ ↔
      a₀ = singleDiscountMap n₀ σ₀sq v := by
  refine ⟨fun h ↦ ?_,
    singleBHMPostMean_eq_singleNPPPostMean_of_eq n σsq yBar n₀ y₀Bar hσ₀sq hv⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hf_pos : 0 < singleDiscountMap n₀ σ₀sq v := singleDiscountMap_pos n₀ hσ₀sq hv
  rw [singleBHMPostMean_def, singleNPPPostMean_def,
    singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv,
    singleBHMBLimit_eq n σsq yBar n₀ y₀Bar hσ₀sq hv] at h
  have hd₁ : (n : ℝ) / σsq + (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / σ₀sq ≠ 0 := by positivity
  have hd₂ : (n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq ≠ 0 := by positivity
  rw [div_eq_div_iff hd₁ hd₂] at h
  have hfactor : ((n : ℝ) / σsq) * ((n₀ : ℝ) / σ₀sq) * (yBar - y₀Bar) *
      (a₀ - singleDiscountMap n₀ σ₀sq v) = 0 := by
    calc ((n : ℝ) / σsq) * ((n₀ : ℝ) / σ₀sq) * (yBar - y₀Bar) *
          (a₀ - singleDiscountMap n₀ σ₀sq v) =
        ((n : ℝ) * yBar / σsq + (n₀ : ℝ) * y₀Bar * singleDiscountMap n₀ σ₀sq v / σ₀sq) *
          ((n : ℝ) / σsq + a₀ * (n₀ : ℝ) / σ₀sq) -
        ((n : ℝ) * yBar / σsq + a₀ * (n₀ : ℝ) * y₀Bar / σ₀sq) *
          ((n : ℝ) / σsq + (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v / σ₀sq) := by ring
      _ = 0 := sub_eq_zero.mpr h
  have hcoeff : ((n : ℝ) / σsq) * ((n₀ : ℝ) / σ₀sq) * (yBar - y₀Bar) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (sub_ne_zero.mpr hy)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hcoeff)

private lemma normalDensity_var_eq_of_forall_eq {μ₁ v₁ μ₂ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (h : ∀ θ : ℝ, normalDensity μ₁ v₁ θ = normalDensity μ₂ v₂ θ) :
    v₁ = v₂ := by
  have hpeak : ∀ {μ v : ℝ} (hv : 0 < v), normalDensity μ v μ = (√(2 * π * v))⁻¹ := fun hv ↦ by
    rw [normalDensity_of_nonneg hv.le]; simp
  have hle : ∀ {μ v : ℝ} (hv : 0 < v) (θ : ℝ), normalDensity μ v θ ≤ (√(2 * π * v))⁻¹ :=
    fun hv θ ↦ by
      rw [normalDensity_of_nonneg hv.le]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have h1 : (√(2 * π * v₁))⁻¹ ≤ (√(2 * π * v₂))⁻¹ := by rw [← hpeak hv₁, h μ₁]; exact hle hv₂ μ₁
  have h2 : (√(2 * π * v₂))⁻¹ ≤ (√(2 * π * v₁))⁻¹ := by rw [← hpeak hv₂, ← h μ₂]; exact hle hv₁ μ₂
  have hsqrt : √(2 * π * v₁) = √(2 * π * v₂) := inv_inj.mp (le_antisymm h1 h2)
  exact mul_left_cancel₀ (by positivity)
    ((Real.sqrt_inj (by positivity) (by positivity)).mp hsqrt)

theorem singleBHMCondPosterior_eq_singleNPPCondPosterior_iff
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) {σsq σ₀sq v a₀ : ℝ}
    (yBar y₀Bar : ℝ) (hσsq : 0 < σsq) (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) (ha₀ : 0 < a₀) :
    (∀ θ : ℝ, singleBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ =
      singleNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar a₀ θ) ↔
      a₀ = singleDiscountMap n₀ σ₀sq v := by
  constructor
  · intro h
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hf_pos : 0 < singleDiscountMap n₀ σ₀sq v := singleDiscountMap_pos n₀ hσ₀sq hv
    have hv₁ : 0 < singleBHMPostVar n σsq n₀ σ₀sq v := by
      rw [singleBHMPostVar_def, singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv]
      positivity
    have hv₂ : 0 < singleNPPPostVar n σsq n₀ σ₀sq a₀ :=
      singleNPPPostVar_pos hn hσsq hσ₀sq ha₀.le
    have hnorm : ∀ θ : ℝ,
        normalDensity (singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v)
          (singleBHMPostVar n σsq n₀ σ₀sq v) θ =
        normalDensity (singleNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀)
          (singleNPPPostVar n σsq n₀ σ₀sq a₀) θ := fun θ ↦ by
      simpa only [singleBHMCondPosterior_def, singleNPPCondPosterior_def] using h θ
    exact (singleBHMPostVar_eq_singleNPPPostVar_iff n hn₀ σsq a₀ hσ₀sq hv).mp
      (normalDensity_var_eq_of_forall_eq hv₁ hv₂ hnorm)
  · intro ha₀_eq θ
    rw [singleBHMCondPosterior_def, singleNPPCondPosterior_def,
      singleBHMPostMean_eq_singleNPPPostMean_of_eq n σsq yBar n₀ y₀Bar hσ₀sq hv ha₀_eq,
      (singleBHMPostVar_eq_singleNPPPostVar_iff n hn₀ σsq a₀ hσ₀sq hv).mpr ha₀_eq]

/-! ### Flat-Hyperprior BHM Marginalization, Kernel Integrability, and Theorem 2.1 Forward -/

private lemma integral_flatBHM_mu {v : ℝ} (hv : 0 < v) (θ θ₀ : ℝ) :
    (∫ μ : ℝ, rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v))) =
      √(π * v) * rexp (-(θ - θ₀) ^ 2 / (4 * v)) := by
  have hv' : v ≠ 0 := hv.ne'
  have ha : 0 < 2 / v := by positivity
  have hrew : ∀ μ : ℝ, -((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) =
      -(1 / 2) * ((2 / v) * μ ^ 2 - 2 * ((θ + θ₀) / v) * μ) + (-(θ ^ 2 + θ₀ ^ 2) / (2 * v)) :=
    fun μ ↦ by field_simp; ring
  simp_rw [hrew]; rw [integral_exp_neg_half_quad ha]
  have hrpow : √(2 * π) * (2 / v) ^ (-(1 / 2 : ℝ)) = √(π * v) := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div,
      ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hexp : ((θ + θ₀) / v) ^ 2 / (2 * (2 / v)) + (-(θ ^ 2 + θ₀ ^ 2) / (2 * v)) =
      -(θ - θ₀) ^ 2 / (4 * v) := by field_simp; ring
  rw [hrpow, hexp]

theorem singleBHMThetaVKernel_eq (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) {v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v =
      2 * π * √(singleDiscountMap n₀ σ₀sq v) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) * π_v v := by
  have hv' : v ≠ 0 := hv.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have ha : 0 < (n₀ : ℝ) / σ₀sq + 1 / (2 * v) :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have ha' : (n₀ : ℝ) / σ₀sq + 1 / (2 * v) ≠ 0 := ha.ne'
  have hdenom : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  rw [singleBHMThetaVKernel_def]
  have hmu : ∀ θ₀ : ℝ,
      (∫ μ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
      ((1 / v) * √(π * v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
        rexp (-(1 / 2) * (((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) * θ₀ ^ 2 -
          2 * ((n₀ : ℝ) * y₀Bar / σ₀sq + θ / (2 * v)) * θ₀) +
          (-(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) - θ ^ 2 / (4 * v))) := by
    intro θ₀
    have hsplit : (fun μ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) =
        fun μ : ℝ ↦ ((1 / v) * π_v v *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
          rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v)) := by
      ext μ; rw [singleBHMJointKernel_def]
      have hmul : ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
            rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v)) =
          (1 / v) * (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
            rexp (-((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v))) * π_v v := by ring
      rw [hmul, ← Real.exp_add]; congr 3; ring
    rw [hsplit, integral_const_mul, integral_flatBHM_mu hv θ θ₀]
    have h1 : ((1 / v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq))) *
          (√(π * v) * rexp (-(θ - θ₀) ^ 2 / (4 * v))) =
        ((1 / v) * √(π * v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
          (rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) *
            rexp (-(θ - θ₀) ^ 2 / (4 * v))) := by
      have hexp1 : rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) =
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
            rexp (-(n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp1]; ring
    rw [h1, ← Real.exp_add]; congr 2; field_simp; ring
  simp_rw [hmu]; rw [integral_const_mul, integral_exp_neg_half_quad ha]
  have hexp : ((n₀ : ℝ) * y₀Bar / σ₀sq + θ / (2 * v)) ^ 2 /
      (2 * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))) +
      (-(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) - θ ^ 2 / (4 * v)) =
      -(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq) := by
    rw [singleDiscountMap_def]; field_simp; ring
  have hpref : (1 / v) * √(π * v) * √(2 * π) *
      ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) ^ (-(1 / 2 : ℝ)) =
      2 * π * √(singleDiscountMap n₀ σ₀sq v) := by
    rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    have hmul_sqrt : √(π * v) * √(2 * π) * √(((n₀ : ℝ) / σ₀sq + 1 / (2 * v))⁻¹) =
        √(2 * π ^ 2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))⁻¹) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hinside : 2 * π ^ 2 * v * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v))⁻¹ =
        (2 * π * v) ^ 2 * singleDiscountMap n₀ σ₀sq v := by
      rw [singleDiscountMap_def]; field_simp
    have h2πv : 0 ≤ 2 * π * v := by positivity
    calc (1 / v) * √(π * v) * √(2 * π) * √(((n₀ : ℝ) / σ₀sq + 1 / (2 * v))⁻¹)
        = (1 / v) * (√(π * v) * √(2 * π) * √(((n₀ : ℝ) / σ₀sq + 1 / (2 * v))⁻¹)) := by ring
      _ = (1 / v) * √((2 * π * v) ^ 2 * singleDiscountMap n₀ σ₀sq v) := by rw [hmul_sqrt, hinside]
      _ = (1 / v) * (2 * π * v * √(singleDiscountMap n₀ σ₀sq v)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2πv]
      _ = 2 * π * √(singleDiscountMap n₀ σ₀sq v) := by field_simp
  have hexp2 : -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) +
      -(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq) =
      -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq) := by ring
  rw [hexp]
  calc (1 / v * √(π * v) * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
        (√(2 * π) * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) ^ (-(1 / 2 : ℝ)) *
          rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)))
      = ((1 / v) * √(π * v) * √(2 * π) * ((n₀ : ℝ) / σ₀sq + 1 / (2 * v)) ^ (-(1 / 2 : ℝ))) *
          (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
            rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq))) *
          π_v v := by ring
    _ = 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) *
          π_v v := by rw [hpref, ← Real.exp_add, hexp2]

private lemma aestronglyMeasurable_singleNPPJointPosteriorKernel {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) (θ : ℝ) :
    AEStronglyMeasurable (singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let C : ℝ := (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹
  have hcongr : EqOn (singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ)
      (fun a₀ ↦ currentNormalLikelihood y σsq θ *
        (C * √a₀ * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * π_a₀ a₀))
      (Ioo (0 : ℝ) 1) := fun a₀ ha₀ ↦ by
    rw [singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀.1]
  have hm : AEStronglyMeasurable
      (fun a₀ ↦ currentNormalLikelihood y σsq θ *
        (C * √a₀ * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * π_a₀ a₀))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    AEStronglyMeasurable.const_mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hπ_int.aestronglyMeasurable) _
  exact hm.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun a₀ ha₀ ↦ (hcongr ha₀).symm)

private lemma singleNPPJointPosteriorKernel_norm_le {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    ∀ᵐ a₀ ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀‖ ≤
        ((√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ * currentNormalLikelihood y σsq θ) * |π_a₀ a₀| := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  let C : ℝ := (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹
  have hC_nn : 0 ≤ C := by positivity
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun a₀ ha₀ ↦ ?_
  rw [singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀.1,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (currentNormalLikelihood_pos y σsq θ), abs_of_nonneg hC_nn,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  have hsqrt : √a₀ ≤ 1 := (Real.sqrt_le_one).mpr ha₀.2.le
  have hexp : rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn₀_pos.le) ha₀.1.le) (sq_nonneg _))
      (by positivity)
  have hL_nn : 0 ≤ currentNormalLikelihood y σsq θ := (currentNormalLikelihood_pos y σsq θ).le
  calc currentNormalLikelihood y σsq θ *
        (C * √a₀ * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * |π_a₀ a₀|)
      ≤ currentNormalLikelihood y σsq θ * (C * 1 * 1 * |π_a₀ a₀|) := by gcongr
    _ = (C * currentNormalLikelihood y σsq θ) * |π_a₀ a₀| := by ring

lemma continuous_singleNPPMarginalPosteriorKernel {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) :
    Continuous (singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀) := by
  let C : ℝ := (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹
  rw [show singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ = fun θ ↦
      ∫ a₀ in Ioo (0 : ℝ) 1, singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀ from
    funext (singleNPPMarginalPosteriorKernel_def y σsq y₀ σ₀ π_a₀)]
  refine continuous_of_dominated (bound := fun a₀ ↦ C * |π_a₀ a₀|)
    (aestronglyMeasurable_singleNPPJointPosteriorKernel hn₀ y σsq y₀ hσ₀ hπ_int) ?_
    (hπ_int.abs.const_mul C) ?_
  · intro θ
    filter_upwards [singleNPPJointPosteriorKernel_norm_le hn₀ y σsq y₀ hσ₀ π_a₀ θ] with a₀ ha₀
    have hL : currentNormalLikelihood y σsq θ ≤ 1 := currentNormalLikelihood_le_one y hσsq.le θ
    have hC_nn : 0 ≤ C := by positivity
    calc ‖singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀‖
        ≤ (C * currentNormalLikelihood y σsq θ) * |π_a₀ a₀| := ha₀
      _ ≤ (C * 1) * |π_a₀ a₀| := by gcongr
      _ = C * |π_a₀ a₀| := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun a₀ _ ↦ ?_
    rw [show (fun θ : ℝ ↦ singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀) =
        fun θ : ℝ ↦ currentNormalLikelihood y σsq θ *
          (singleHistDiscountedLikelihood y₀ σ₀ a₀ θ /
            singleNPPNormalizingConst y₀ σ₀ a₀ * π_a₀ a₀) from funext fun θ ↦ by
      rw [singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_def]]
    have hcont_L : Continuous fun θ : ℝ ↦ singleHistDiscountedLikelihood y₀ σ₀ a₀ θ := by
      simp_rw [singleHistDiscountedLikelihood_def, sumSqSub_def]
      refine Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl ?_
      exact (mul_pos (Real.rpow_pos_of_pos hσ₀ _) (Real.exp_pos _)).ne'
    exact (continuous_currentNormalLikelihood y σsq).mul ((hcont_L.div_const _).mul_const _)

lemma singleNPPMarginalPosteriorKernel_le {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) (θ : ℝ) :
    ‖singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ‖ ≤
      ((√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ * ∫ a₀ in Ioo (0 : ℝ) 1, |π_a₀ a₀|) *
        currentNormalLikelihood y σsq θ := by
  let C : ℝ := (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹
  rw [singleNPPMarginalPosteriorKernel_def]
  have hint_g : IntegrableOn (fun a₀ ↦ (C * currentNormalLikelihood y σsq θ) * |π_a₀ a₀|)
      (Ioo (0 : ℝ) 1) := hπ_int.abs.const_mul _
  have hint : IntegrableOn (singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ) (Ioo (0 : ℝ) 1) :=
    hint_g.mono' (aestronglyMeasurable_singleNPPJointPosteriorKernel hn₀ y σsq y₀ hσ₀ hπ_int θ)
      (singleNPPJointPosteriorKernel_norm_le hn₀ y σsq y₀ hσ₀ π_a₀ θ)
  have hmono := (MeasureTheory.norm_integral_le_integral_norm
    (singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ : ℝ → ℝ)).trans
    (integral_mono_ae hint.norm hint_g
      (singleNPPJointPosteriorKernel_norm_le hn₀ y σsq y₀ hσ₀ π_a₀ θ))
  calc ‖∫ a₀ in Ioo (0 : ℝ) 1, singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ a₀‖
      ≤ ∫ a₀ in Ioo (0 : ℝ) 1, (C * currentNormalLikelihood y σsq θ) * |π_a₀ a₀| := hmono
    _ = (C * ∫ a₀ in Ioo (0 : ℝ) 1, |π_a₀ a₀|) * currentNormalLikelihood y σsq θ := by
        rw [integral_const_mul]; ring

theorem integrable_singleNPPMarginalPosteriorKernel {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1)) :
    Integrable (singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀) := by
  have hcont := continuous_singleNPPMarginalPosteriorKernel hn₀ y hσsq y₀ hσ₀ hπ_int
  have hdom : Integrable (fun θ : ℝ ↦
      ((√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ * ∫ a₀ in Ioo (0 : ℝ) 1, |π_a₀ a₀|) *
        currentNormalLikelihood y σsq θ) :=
    (integrable_currentNormalLikelihood hn y hσsq).const_mul _
  exact hdom.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (singleNPPMarginalPosteriorKernel_le hn₀ y σsq y₀ hσ₀ hπ_int))

lemma singleNPPMarginalPosteriorKernel_nonneg {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀) (θ : ℝ) :
    0 ≤ singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ := by
  rw [singleNPPMarginalPosteriorKernel_def]
  refine setIntegral_nonneg measurableSet_Ioo fun a₀ ha₀ ↦ ?_
  rw [singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀.1]
  have h1 : 0 ≤ currentNormalLikelihood y σsq θ := (currentNormalLikelihood_pos y σsq θ).le
  have h2 : 0 ≤ (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹ * √a₀ *
      rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2)) * π_a₀ a₀ :=
    mul_nonneg (by positivity) (hπ_nn a₀ ha₀)
  exact mul_nonneg h1 h2

lemma singleNPPMarginalPosteriorKernel_pos {n n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀) (θ : ℝ) :
    0 < singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ := by
  let C : ℝ := (√(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))⁻¹
  have hC_pos : 0 < C := by positivity
  refine lt_of_le_of_ne (singleNPPMarginalPosteriorKernel_nonneg hn₀ y σsq y₀ hσ₀ hπ_nn θ) ?_
  intro hzero
  rw [singleNPPMarginalPosteriorKernel_def] at hzero
  have hint : IntegrableOn (singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ) (Ioo (0 : ℝ) 1) :=
    (hπ_int.abs.const_mul _).mono'
      (aestronglyMeasurable_singleNPPJointPosteriorKernel hn₀ y σsq y₀ hσ₀ hπ_int θ)
      (singleNPPJointPosteriorKernel_norm_le hn₀ y σsq y₀ hσ₀ π_a₀ θ)
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      singleNPPJointPosteriorKernel y σsq y₀ σ₀ π_a₀ θ :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun a₀ ha₀ ↦ by
      rw [singleNPPJointPosteriorKernel_def,
        singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀.1]
      exact mul_nonneg (currentNormalLikelihood_pos y σsq θ).le
        (mul_nonneg (by positivity) (hπ_nn a₀ ha₀))
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hae_pi : ∀ᵐ a₀ ∂volume.restrict (Ioo (0 : ℝ) 1), π_a₀ a₀ = 0 := by
    have hmem : ∀ᵐ a₀ ∂volume.restrict (Ioo (0 : ℝ) 1), a₀ ∈ Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_zero, hmem] with a₀ ha₀_eq ha₀_mem
    rw [Pi.zero_apply, singleNPPJointPosteriorKernel_def,
      singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ ha₀_mem.1] at ha₀_eq
    have hfac : currentNormalLikelihood y σsq θ *
        (C * √a₀ * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2))) ≠ 0 :=
      (mul_pos (currentNormalLikelihood_pos y σsq θ)
        (mul_pos (mul_pos hC_pos (Real.sqrt_pos.mpr ha₀_mem.1)) (Real.exp_pos _))).ne'
    have ha₀_eq' : currentNormalLikelihood y σsq θ *
        (C * √a₀ * rexp (-(n₀ : ℝ) * a₀ * (sampleMean y₀ - θ) ^ 2 / (2 * σ₀ ^ 2))) *
        π_a₀ a₀ = 0 := by linear_combination ha₀_eq
    exact (mul_eq_zero.mp ha₀_eq').resolve_left hfac
  have hint_zero : ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀ = 0 := integral_eq_zero_of_ae hae_pi
  linarith

theorem integral_singleNPPMarginalPosteriorKernel_pos {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀) :
    0 < ∫ θ : ℝ, singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ :=
  integral_pos_of_integrable_nonneg_ne_zero
    (continuous_singleNPPMarginalPosteriorKernel hn₀ y hσsq y₀ hσ₀ hπ_int)
    (integrable_singleNPPMarginalPosteriorKernel hn hn₀ y hσsq y₀ hσ₀ hπ_int)
    (singleNPPMarginalPosteriorKernel_nonneg hn₀ y σsq y₀ hσ₀ hπ_nn)
    (singleNPPMarginalPosteriorKernel_pos hn₀ y σsq y₀ hσ₀ hπ_int hπ_nn hπ_pos 0).ne'

theorem integral_singleNPPMarginalPosterior_eq_one {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀) :
    ∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1 := by
  have hZ := (integral_singleNPPMarginalPosteriorKernel_pos hn hn₀ y hσsq y₀ hσ₀ hπ_int hπ_nn
    hπ_pos).ne'
  simp_rw [singleNPPMarginalPosterior_def, integral_div, div_self hZ]

lemma singleNPPMarginalPosterior_pos {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀) (θ : ℝ) :
    0 < singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ := by
  rw [singleNPPMarginalPosterior_def]
  exact div_pos (singleNPPMarginalPosteriorKernel_pos hn₀ y σsq y₀ hσ₀ hπ_int hπ_nn hπ_pos θ)
    (integral_singleNPPMarginalPosteriorKernel_pos hn hn₀ y hσsq y₀ hσ₀ hπ_int hπ_nn hπ_pos)

private lemma singleBHMThetaVKernel_norm_le (n : ℕ) (σsq : ℝ)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      ‖singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v‖ ≤
        (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := by
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv
  have hf_pos : 0 < singleDiscountMap n₀ σ₀sq v := singleDiscountMap_pos n₀ hσ₀sq hv_pos
  rw [singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv_pos, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos (mul_pos (by positivity : 0 < 2 * π) (Real.sqrt_pos.mpr hf_pos)),
    abs_of_pos (Real.exp_pos _)]
  have hnonneg : 0 ≤ 2 * v * (n₀ : ℝ) / σ₀sq := by positivity
  have hf_le : singleDiscountMap n₀ σ₀sq v ≤ 1 := by
    rw [singleDiscountMap_def, div_le_one (add_pos_of_nonneg_of_pos hnonneg zero_lt_one)]
    linarith
  have hsqrt : √(singleDiscountMap n₀ σ₀sq v) ≤ 1 := Real.sqrt_le_one.mpr hf_le
  have hexp_split :
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) =
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
        rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 :
      rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rw [neg_mul, neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hf_pos.le) (sq_nonneg _)
  have hexp1_nn : 0 ≤ rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) := (Real.exp_pos _).le
  rw [hexp_split]
  calc 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
        (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) *
          rexp (-(n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq))) *
        |π_v v|
      ≤ 2 * π * 1 * (rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) * 1) * |π_v v| := by gcongr
    _ = (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := by ring

private lemma aestronglyMeasurable_singleBHMThetaVKernel (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) {π_v : ℝ → ℝ}
    (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) (θ : ℝ) :
    AEStronglyMeasurable (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcongr : EqOn (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ)
      (fun v ↦ 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) * π_v v)
      (Ioi (0 : ℝ)) := fun v hv ↦ singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv
  have hmap : ContinuousOn (singleDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) := by
    rw [show singleDiscountMap n₀ σ₀sq = fun v ↦ 1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1) from
      funext (singleDiscountMap_def n₀ σ₀sq)]
    refine continuousOn_const.div (by fun_prop) fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    exact (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'
  have hcont_f : ContinuousOn (fun v ↦ 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
        (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq))) (Ioi (0 : ℝ)) :=
    (continuousOn_const.mul hmap.sqrt).mul
      (ContinuousOn.rexp (continuousOn_const.sub (((continuousOn_const.mul hmap).mul
        continuousOn_const).div_const _)))
  exact ((hcont_f.aestronglyMeasurable measurableSet_Ioi).mul hπ_int.aestronglyMeasurable).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ (hcongr hv).symm)

lemma continuous_singleBHMMarginalPosteriorKernel (n : ℕ) {σsq : ℝ} (hσsq : 0 < σsq)
    (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ)
    {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) :
    Continuous (singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v) := by
  rw [show singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v = fun θ ↦
      ∫ v in Ioi (0 : ℝ), singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v from
    funext (singleBHMMarginalPosteriorKernel_def n σsq yBar n₀ σ₀sq y₀Bar π_v)]
  refine continuous_of_dominated (bound := fun v ↦ 2 * π * |π_v v|)
    (aestronglyMeasurable_singleBHMThetaVKernel n σsq yBar n₀ hσ₀sq y₀Bar hπ_int) ?_
    (hπ_int.abs.const_mul (2 * π)) ?_
  · intro θ
    filter_upwards [singleBHMThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar π_v θ] with v hv
    have hexp1 : rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      rw [neg_mul, neg_nonpos]; positivity
    calc ‖singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v‖
        ≤ (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := hv
      _ ≤ (2 * π * 1) * |π_v v| := by gcongr
      _ = 2 * π * |π_v v| := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have heq : (fun θ : ℝ ↦ singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v) =
        fun θ : ℝ ↦ 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
            (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) * π_v v := by
      ext θ; exact singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv
    rw [heq]; fun_prop

theorem integrable_singleBHMMarginalPosteriorKernel {n : ℕ} (hn : n ≠ 0)
    {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ))) :
    Integrable (singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v) := by
  have hcont := continuous_singleBHMMarginalPosteriorKernel n hσsq yBar n₀ hσ₀sq y₀Bar hπ_int
  have hdom : Integrable (fun θ : ℝ ↦ (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) *
      rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) := by
    refine Integrable.const_mul ?_ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hrew : (fun θ : ℝ ↦ rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) =
        fun θ : ℝ ↦ rexp (-((n : ℝ) / (2 * σsq)) * (θ - yBar) ^ 2) := by
      ext θ; congr 1; ring
    rw [hrew]
    exact (integrable_exp_neg_mul_sq (div_pos hn_pos (by positivity))).comp_sub_right yBar
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, singleBHMMarginalPosteriorKernel_def]
  have hint_g : IntegrableOn (fun v ↦ (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
      |π_v v|) (Ioi (0 : ℝ)) :=
    hπ_int.abs.const_mul _
  have hint : IntegrableOn (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ) (Ioi (0 : ℝ)) :=
    hint_g.mono' (aestronglyMeasurable_singleBHMThetaVKernel n σsq yBar n₀ hσ₀sq y₀Bar hπ_int θ)
      (singleBHMThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar π_v θ)
  have hmono := (MeasureTheory.norm_integral_le_integral_norm
    (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ : ℝ → ℝ)).trans
    (integral_mono_ae hint.norm hint_g
      (singleBHMThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar π_v θ))
  rw [Real.norm_eq_abs] at hmono
  calc |∫ v in Ioi (0 : ℝ), singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v|
      ≤ ∫ v in Ioi (0 : ℝ),
          (2 * π * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) * |π_v v| := hmono
    _ = (2 * π * ∫ v in Ioi (0 : ℝ), |π_v v|) * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) := by
        rw [integral_const_mul]; ring

lemma singleBHMMarginalPosteriorKernel_nonneg (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) {π_v : ℝ → ℝ}
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v) (θ : ℝ) :
    0 ≤ singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ := by
  rw [singleBHMMarginalPosteriorKernel_def]
  refine setIntegral_nonneg measurableSet_Ioi fun v hv ↦ ?_
  rw [singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv]
  exact mul_nonneg (by positivity) (hπ_nn v hv)

lemma singleBHMMarginalPosteriorKernel_pos (n : ℕ) (σsq : ℝ) (yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) {π_v : ℝ → ℝ}
    (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) (θ : ℝ) :
    0 < singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ := by
  refine lt_of_le_of_ne (singleBHMMarginalPosteriorKernel_nonneg n σsq yBar n₀ hσ₀sq y₀Bar hπ_nn θ)
    ?_
  intro hzero
  rw [singleBHMMarginalPosteriorKernel_def] at hzero
  have hint : IntegrableOn (singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ) (Ioi (0 : ℝ)) :=
    (hπ_int.abs.const_mul _).mono'
      (aestronglyMeasurable_singleBHMThetaVKernel n σsq yBar n₀ hσ₀sq y₀Bar hπ_int θ)
      (singleBHMThetaVKernel_norm_le n σsq yBar n₀ hσ₀sq y₀Bar π_v θ)
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ by
      rw [singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv]
      exact mul_nonneg (by positivity) (hπ_nn v hv)
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hae_pi : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), π_v v = 0 := by
    have hmem : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), v ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [hae_zero, hmem] with v hv_eq hv_mem
    rw [Pi.zero_apply, singleBHMThetaVKernel_eq n σsq yBar n₀ y₀Bar π_v θ hσ₀sq hv_mem] at hv_eq
    have hfac : 2 * π * √(singleDiscountMap n₀ σ₀sq v) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (n₀ : ℝ) * singleDiscountMap n₀ σ₀sq v * (y₀Bar - θ) ^ 2 / (2 * σ₀sq)) ≠ 0 :=
      (mul_pos (mul_pos (by positivity)
        (Real.sqrt_pos.mpr (singleDiscountMap_pos n₀ hσ₀sq hv_mem))) (Real.exp_pos _)).ne'
    exact (mul_eq_zero.mp hv_eq).resolve_left hfac
  have hint_zero : ∫ v in Ioi (0 : ℝ), π_v v = 0 := integral_eq_zero_of_ae hae_pi
  linarith

theorem integral_singleBHMMarginalPosteriorKernel_pos {n : ℕ} (hn : n ≠ 0)
    {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    0 < ∫ θ : ℝ, singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ :=
  integral_pos_of_integrable_nonneg_ne_zero
    (continuous_singleBHMMarginalPosteriorKernel n hσsq yBar n₀ hσ₀sq y₀Bar hπ_int)
    (integrable_singleBHMMarginalPosteriorKernel hn hσsq yBar n₀ hσ₀sq y₀Bar hπ_int)
    (singleBHMMarginalPosteriorKernel_nonneg n σsq yBar n₀ hσ₀sq y₀Bar hπ_nn)
    (singleBHMMarginalPosteriorKernel_pos n σsq yBar n₀ hσ₀sq y₀Bar hπ_int hπ_nn hπ_pos 0).ne'

theorem integral_singleBHMMarginalPosterior_eq_one {n : ℕ} (hn : n ≠ 0)
    {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    ∫ θ : ℝ, singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ = 1 := by
  have hZ := (integral_singleBHMMarginalPosteriorKernel_pos hn hσsq yBar n₀ hσ₀sq y₀Bar
    hπ_int hπ_nn hπ_pos).ne'
  simp_rw [singleBHMMarginalPosterior_def, integral_div, div_self hZ]

lemma singleBHMMarginalPosterior_pos {n : ℕ} (hn : n ≠ 0)
    {σsq : ℝ} (hσsq : 0 < σsq) (yBar : ℝ) (n₀ : ℕ) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) {π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v)
    (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) (θ : ℝ) :
    0 < singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ := by
  rw [singleBHMMarginalPosterior_def]
  exact div_pos
    (singleBHMMarginalPosteriorKernel_pos n σsq yBar n₀ hσ₀sq y₀Bar hπ_int hπ_nn hπ_pos θ)
    (integral_singleBHMMarginalPosteriorKernel_pos hn hσsq yBar n₀ hσ₀sq y₀Bar
      hπ_int hπ_nn hπ_pos)

/-- Positive $\theta$- and $v$-independent proportionality factor relating the single-dataset NPP
marginal posterior kernel to the flat-hyperprior BHM marginal posterior kernel. -/
noncomputable def singleNPPToBHMConst {n : ℕ} (y : Fin n → ℝ) (σsq : ℝ) (n₀ : ℕ) (σ₀ : ℝ) : ℝ :=
  ((2 * (n₀ : ℝ) / σ₀ ^ 2) / (2 * π * √(2 * π * σ₀ ^ 2 / (n₀ : ℝ)))) *
    rexp (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq))

lemma singleNPPToBHMConst_pos {n n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) (σsq : ℝ)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : 0 < singleNPPToBHMConst y σsq n₀ σ₀ := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  rw [singleNPPToBHMConst]; positivity

theorem singleNPPMarginalPosteriorKernel_eq_mul_singleBHMMarginalPosteriorKernel_of_const
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ) (c : ℝ)
    (hπ : ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) (θ : ℝ) :
    singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ * c =
      singleNPPToBHMConst y σsq n₀ σ₀ *
        singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
          π_v θ := by
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  rw [singleNPPMarginalPosteriorKernel_def, ← image_singleDiscountMap_Ioi hn₀ hσ₀sq]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (singleDiscountMap n₀ (σ₀ ^ 2))
      (-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_singleDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
  have hinj : InjOn (singleDiscountMap n₀ (σ₀ ^ 2)) (Ioi (0 : ℝ)) :=
    (singleDiscountMap_bijOn hn₀ hσ₀sq).injOn
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    ← integral_mul_const, singleBHMMarginalPosteriorKernel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv
  have hf_pos : 0 < singleDiscountMap n₀ (σ₀ ^ 2) v := singleDiscountMap_pos n₀ hσ₀sq hv_pos
  have hdenom_pos : 0 < 2 * v * (n₀ : ℝ) / σ₀ ^ 2 + 1 :=
    add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  have habs : |-singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v| = singleDiscountAbsDeriv n₀ (σ₀ ^ 2) v := by
    rw [abs_neg, abs_of_nonneg]
    rw [singleDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]
    positivity
  rw [smul_eq_mul, habs, singleNPPJointPosteriorKernel_def,
    singleNPPJointPriorKernel_div_eq hn₀ y₀ hσ₀ π_a₀ θ hf_pos,
    currentNormalLikelihood_def, sumSqSub_eq_Centered_add_sq hn y θ,
    singleBHMThetaVKernel_eq n σsq (sampleMean y) n₀ (sampleMean y₀) π_v θ hσ₀sq hv_pos,
    hπ v hv_pos, singleInducedPriorV_def, singleDiscountAbsDeriv_def, singleNPPToBHMConst]
  have hexp_y : -(1 / (2 * σsq)) *
      ((sumSq y - (n : ℝ) * sampleMean y ^ 2) + (n : ℝ) * (sampleMean y - θ) ^ 2) =
      (-(sumSq y - (n : ℝ) * sampleMean y ^ 2) / (2 * σsq)) +
        (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)) := by ring
  rw [hexp_y, Real.exp_add, sub_eq_add_neg (-(n : ℝ) * (sampleMean y - θ) ^ 2 / (2 * σsq)),
    Real.exp_add]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hsqrt : √(2 * π * σ₀ ^ 2 / (n₀ : ℝ)) ≠ 0 := by
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp

theorem singleNPPMarginalPosteriorKernel_eq_mul_singleBHMMarginalPosteriorKernel
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) (σsq : ℝ)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ)
    (hπ : ∀ v > 0, π_v v = singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) (θ : ℝ) :
    singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ =
      singleNPPToBHMConst y σsq n₀ σ₀ *
        singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
          π_v θ := by
  simpa using singleNPPMarginalPosteriorKernel_eq_mul_singleBHMMarginalPosteriorKernel_of_const
    hn hn₀ y σsq y₀ hσ₀ π_a₀ π_v 1 (fun v hv ↦ by simpa using hπ v hv) θ

theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπ : ∀ v > 0, π_v v = c * singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) := by
  have hC : singleNPPToBHMConst y σsq n₀ σ₀ ≠ 0 := (singleNPPToBHMConst_pos hn₀ y σsq hσ₀).ne'
  have hc' : c ≠ 0 := hc.ne'
  have hkern : ∀ θ', singleBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ (σ₀ ^ 2)
      (sampleMean y₀) π_v θ' =
      (c / singleNPPToBHMConst y σsq n₀ σ₀) *
        singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_a₀ θ' := fun θ' ↦ by
    have h := singleNPPMarginalPosteriorKernel_eq_mul_singleBHMMarginalPosteriorKernel_of_const
      hn hn₀ y σsq y₀ hσ₀ π_a₀ π_v c hπ θ'
    field_simp at h ⊢
    linarith
  have heq : ∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ :=
    fun θ ↦ by
      rw [singleNPPMarginalPosterior_def, singleBHMMarginalPosterior_def, hkern θ]
      simp_rw [hkern]
      rw [integral_const_mul, mul_div_mul_left _ _ (div_ne_zero hc' hC)]
  have hint_npp : ∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1 :=
    integral_singleNPPMarginalPosterior_eq_one hn hn₀ y hσsq y₀ hσ₀ hπa_int hπa_nn hπa_pos
  have hint_bhm : ∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2)
      (sampleMean y₀) π_v θ = 1 := by
    have hfun : singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v =
        singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ := funext fun θ ↦ (heq θ).symm
    rw [hfun]
    exact hint_npp
  exact ⟨heq, hint_npp, hint_bhm⟩

theorem singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior
    {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq)
    (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ π_v : ℝ → ℝ)
    (hπa_int : IntegrableOn π_a₀ (Ioo (0 : ℝ) 1))
    (hπa_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_a₀ a₀)
    (hπa_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_a₀ a₀)
    (hπ : ∀ v > 0, π_v v = singleInducedPriorV n₀ (σ₀ ^ 2) π_a₀ v) :
    (∀ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ =
      singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀) π_v θ) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ π_a₀ θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq (sampleMean y) n₀ (σ₀ ^ 2) (sampleMean y₀)
      π_v θ = 1) :=
  singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_const
    hn hn₀ y hσsq y₀ hσ₀ π_a₀ π_v one_pos hπa_int hπa_nn hπa_pos
    (fun v hv ↦ by simpa using hπ v hv)

end Papers.arxiv_2404_02453
