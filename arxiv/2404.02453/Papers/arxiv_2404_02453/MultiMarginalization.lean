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

public import Papers.arxiv_2404_02453.MultipleDatasets
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multiple-Dataset Marginalizations, Normalizing Constant, and Change-of-Variables Map

Closed-form evaluations, Gaussian marginalizations, uniform likelihood bounds, and bijection
properties for the multiple-historical-dataset ANPP and BHM models (`arXiv:2404.02453v2`,
`paper2_JBS.tex`, Section 2.2 and Appendix A.2).

## Main results

- `Papers.«arxiv-2404.02453».multiNPPNormalizingConst_eq`,
  `Papers.«arxiv-2404.02453».bnppJointPosteriorKernel_at_multiDatasetDiscount_eq`,
  `Papers.«arxiv-2404.02453».bnppJointPosteriorKernel_at_multiEffectiveDiscount_eq`: closed form
  of $c(a_0)$ and ANPP joint posterior factorization.
- `Papers.«arxiv-2404.02453».multiHistNormalizedLikelihood_eq_normalDensity`,
  `Papers.«arxiv-2404.02453».multiHistNormalizedLikelihood_le`: exact Gaussian density formula and
  uniform upper bound on $L_0(\theta \mid y_0)^{a_0} / c(a_0)$.
- `Papers.«arxiv-2404.02453».multiBHMThetaMuVKernel_eq`,
  `Papers.«arxiv-2404.02453».multiBHMThetaVKernel_eq`: $\mathbb{R}^K$ and $\mathbb{R}$ Gaussian
  marginalizations of $\theta_0$ and $\mu$ in the multiple-dataset BHM.
- `Papers.«arxiv-2404.02453».hasDerivAt_multiDiscountMap`,
  `Papers.«arxiv-2404.02453».abs_deriv_multiDiscountMap`,
  `Papers.«arxiv-2404.02453».multiDiscountDeriv_printed_sign_discrepancy`,
  `Papers.«arxiv-2404.02453».strictAntiOn_multiDiscountMap`,
  `Papers.«arxiv-2404.02453».image_multiDiscountMap_Ioi`,
  `Papers.«arxiv-2404.02453».multiDiscountMap_bijOn`,
  `Papers.«arxiv-2404.02453».integral_image_multiDiscountMap_eq`: derivative, Appendix A.2 Jacobian
  sign discrepancy, bijection onto `bnppAdmissibleDomain K`, and 1D change of variables.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Closed-Form BNPP Normalizing Constant and Joint Posterior Factorization -/

private lemma multiHistDiscountedLikelihood_eq_prod_mul_exp {K : ℕ} {n₀ : Fin K → ℕ}
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (a₀k : Fin K → ℝ) (θ : ℝ) :
    multiHistDiscountedLikelihood y₀ σ₀ a₀k θ =
      (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
        rexp (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ) := by
  rw [multiHistDiscountedLikelihood_def]
  have hterm : ∀ k : Fin K, singleHistDiscountedLikelihood (y₀ k) (σ₀ k) (a₀k k) θ =
      σ₀ k ^ (-(n₀ k : ℝ) * a₀k k) *
        rexp (-((a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ)) := fun k ↦ by
    rw [singleHistDiscountedLikelihood_def,
      Real.mul_rpow (Real.rpow_nonneg (hσ₀ k).le _) (Real.exp_pos _).le,
      ← Real.rpow_mul (hσ₀ k).le, ← Real.exp_mul]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Closed-form evaluation of the multiple-dataset NPP normalizing constant $c(a_0)$
(Appendix A.2, lines 562, 572). -/
theorem multiNPPNormalizingConst_eq {K : ℕ} {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ a₀k : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) :
    multiNPPNormalizingConst y₀ σ₀ a₀k =
      (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
        rexp (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
          (sumSq (y₀ k) -
            (n₀ k : ℝ) *
              multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2)) *
        ((∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) ^ (-(1 / 2 : ℝ))) := by
  rw [multiNPPNormalizingConst_def]
  simp_rw [multiHistDiscountedLikelihood_eq_prod_mul_exp y₀ hσ₀ a₀k]
  rw [integral_const_mul]
  let A₀ := ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2
  let B₀ := ∑ k : Fin K, (n₀ k : ℝ) * a₀k k * sampleMean (y₀ k) / σ₀ k ^ 2
  let C₀ := -∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k)
  have hexp : ∀ θ : ℝ,
      (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ) =
        -(1 / 2) * (A₀ * θ ^ 2 - 2 * B₀ * θ) + C₀ := fun θ ↦ by
    have hsub : ∀ k : Fin K,
        (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ =
          (1 / 2) * (((n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) * θ ^ 2 -
            2 * ((n₀ k : ℝ) * a₀k k * sampleMean (y₀ k) / σ₀ k ^ 2) * θ) +
            (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k) := fun k ↦ by
      rw [sumSqSub_eq_sumSq_sub_two_mul_add (hn₀ k) (y₀ k) θ]; ring
    simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [A₀, B₀, C₀]; ring
  simp_rw [hexp]
  rw [integral_exp_neg_half_quad hA₀]
  have hM : B₀ ^ 2 / (2 * A₀) + C₀ =
      -∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
        (sumSq (y₀ k) -
          (n₀ k : ℝ) *
            multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2) := by
    have h1 : ∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
        (sumSq (y₀ k) -
          (n₀ k : ℝ) *
            multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2) =
        (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k)) -
          (1 / 2) * A₀ *
            multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      have hterm : ∀ k : Fin K,
          (a₀k k / (2 * σ₀ k ^ 2)) *
            ((n₀ k : ℝ) *
              multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2) =
            (1 / 2) * ((n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) *
              multiHistWeightedMean n₀ (fun j ↦ σ₀ j ^ 2) (fun j ↦ sampleMean (y₀ j)) a₀k ^ 2 :=
        fun k ↦ by ring
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
    rw [h1]
    rw [multiHistWeightedMean_def]
    dsimp [A₀, B₀, C₀]
    have hA₀ne : A₀ ≠ 0 := hA₀.ne'
    field_simp [hA₀ne]; ring
  have h2pi : √(2 * π) * A₀ ^ (-(1 / 2 : ℝ)) =
      (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) ^ (-(1 / 2 : ℝ)) := by
    have hsum2pi : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) = (2 * π)⁻¹ * A₀ := by
      dsimp [A₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum2pi, Real.mul_rpow (by positivity) hA₀.le, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [hM]
  change (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
    ((√(2 * π) * A₀ ^ (-(1 / 2 : ℝ))) * rexp _) = _
  rw [h2pi]; ring

/-- Factorization of the BNPP joint posterior kernel at the effective discounting weights
$h_k(a_0) = c_k(v) a_0$ (Appendix A.2, lines 653–662). -/
theorem bnppJointPosteriorKernel_at_multiDatasetDiscount_eq {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (hK : 0 < K)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ : ℝ → ℝ) {v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    let a₀k : Fin K → ℝ := fun k ↦ multiDatasetDiscount n₀ σ₀sq v k a₀
    bnppJointPosteriorKernel y σsq y₀ σ₀ (multiDatasetDiscount n₀ σ₀sq v) π_a₀ θ a₀ =
      rexp (-sumSq y / (2 * σsq)) *
        multiNPPCondPosteriorFactor n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k θ *
        multiQ n₀ σ₀sq y₀Bar v a₀ * π_a₀ a₀ := by
  intro σ₀sq y₀Bar a₀k
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hC : 0 < multiC n₀ σ₀sq v := multiC_pos hK hv hn₀ hσ₀sq
  have hsum_a₀k : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) = a₀ * multiC n₀ σ₀sq v := by
    rw [multiC_eq_sum_cWeight n₀ σ₀sq hv.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [a₀k, σ₀sq]; rw [multiDatasetDiscount_def]; ring
  have hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2 := hsum_a₀k ▸ mul_pos ha₀ hC
  have ha : 0 < (n : ℝ) / σsq + ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hσ.le) hA₀
  rw [bnppJointPosteriorKernel_def, currentNormalLikelihood_def,
    multiHistDiscountedLikelihood_eq_prod_mul_exp y₀ hσ₀ a₀k θ,
    multiNPPNormalizingConst_eq hn₀ y₀ hσ₀ hA₀]
  have hprod_ne : (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hσ₀ k) _).ne'
  rw [mul_assoc (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)), mul_div_mul_left _ _ hprod_ne]
  have hrad : ((∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) ^ (-(1 / 2 : ℝ)))⁻¹ =
      (√(2 * π))⁻¹ * √(a₀ * multiC n₀ σ₀sq v) := by
    have h1 : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) =
        (a₀ * multiC n₀ σ₀sq v) / (2 * π) := by
      rw [← hsum_a₀k, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (mul_pos ha₀ hC).le, div_eq_mul_inv, mul_comm]
  rw [div_mul_eq_div_div (rexp (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ)),
    ← Real.exp_sub, div_eq_mul_inv (rexp _), hrad]
  let a := (n : ℝ) / σsq + ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k
  let b := (n : ℝ) * sampleMean y / σsq + ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k * a₀k k / σ₀sq k
  have hB₀ : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k * y₀Bar k / σ₀sq k) =
      a₀ * ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [a₀k]
    rw [multiDatasetDiscount_def, multiY_def, multiCWeight_eq_multiN_div_v n₀ σ₀sq hv.ne' k]; ring
  have hM_term : (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
      (sumSq (y₀ k) - (n₀ k : ℝ) * multiHistWeightedMean n₀ σ₀sq y₀Bar a₀k ^ 2)) =
      (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k)) -
        a₀ / (2 * multiC n₀ σ₀sq v) *
          ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    have h2 : (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
        ((n₀ k : ℝ) * multiHistWeightedMean n₀ σ₀sq y₀Bar a₀k ^ 2)) =
        (1 / 2) * (a₀ * multiC n₀ σ₀sq v) * multiHistWeightedMean n₀ σ₀sq y₀Bar a₀k ^ 2 := by
      rw [← hsum_a₀k, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2, multiHistWeightedMean_def]
    let S := ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k
    change (1 / 2) * (a₀ * multiC n₀ σ₀sq v) *
        ((∑ k : Fin K, (n₀ k : ℝ) * a₀k k * y₀Bar k / σ₀sq k) /
          (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2)) ^ 2 =
      a₀ / (2 * multiC n₀ σ₀sq v) * ((1 / v) * S) ^ 2
    rw [hsum_a₀k, hB₀]
    have hvne : v ≠ 0 := hv.ne'
    have ha₀ne : a₀ ≠ 0 := ha₀.ne'
    have hCne : multiC n₀ σ₀sq v ≠ 0 := hC.ne'
    field_simp [ha₀ne, hCne, hvne]
    ring
  have hexp_combine :
      (-(1 / (2 * σsq)) * sumSqSub y θ) +
        ((-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ) -
          (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) *
            (sumSq (y₀ k) - (n₀ k : ℝ) * multiHistWeightedMean n₀ σ₀sq y₀Bar a₀k ^ 2))) =
      (-sumSq y / (2 * σsq)) + (-(1 / 2) * (a * θ ^ 2 - 2 * b * θ)) +
        (-a₀ / (2 * multiC n₀ σ₀sq v) *
          ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2) := by
    rw [hM_term, sumSqSub_eq_sumSq_sub_two_mul_add hn y θ]
    have hsub : (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ) =
        (1 / 2) * ((∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k) * θ ^ 2 -
          2 * (∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k * a₀k k / σ₀sq k) * θ) +
        ∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k) := by
      have hk : ∀ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ =
          (1 / 2) * (((n₀ k : ℝ) * a₀k k / σ₀sq k) * θ ^ 2 -
            2 * ((n₀ k : ℝ) * y₀Bar k * a₀k k / σ₀sq k) * θ) +
          (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k) := fun k ↦ by
        rw [sumSqSub_eq_sumSq_sub_two_mul_add (hn₀ k) (y₀ k) θ]; dsimp [σ₀sq, y₀Bar]; ring
      simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsub]; dsimp [a, b]; ring
  rw [← mul_assoc (rexp _), ← Real.exp_add, hexp_combine, Real.exp_add, Real.exp_add,
    exp_neg_half_quad_eq_normalDensity ha]
  have h2pi_ne : √(2 * π) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmean : b / a = multiNPPPostMean n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k := by
    rw [multiNPPPostMean_def, multiNPPPostVar_def]; dsimp [a, b]; ring
  have hvar : a⁻¹ = multiNPPPostVar n σsq n₀ σ₀sq a₀k := by rw [multiNPPPostVar_def]
  rw [hmean, hvar]
  rw [multiNPPCondPosteriorFactor_def, multiNPPCondPosterior_def, multiNPPPostStd_def, multiQ_def]
  have hcancel : √(2 * π) * (√(2 * π))⁻¹ = 1 := mul_inv_cancel₀ h2pi_ne
  calc
    rexp (-sumSq y / (2 * σsq)) *
        (√(2 * π) * √(multiNPPPostVar n σsq n₀ σ₀sq a₀k) *
          normalDensity (multiNPPPostMean n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k)
            (multiNPPPostVar n σsq n₀ σ₀sq a₀k) θ *
          rexp (multiNPPPostMean n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k ^ 2 /
            (2 * multiNPPPostVar n σsq n₀ σ₀sq a₀k))) *
        rexp (-a₀ / (2 * multiC n₀ σ₀sq v) *
          ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2) *
        ((√(2 * π))⁻¹ * √(a₀ * multiC n₀ σ₀sq v)) * π_a₀ a₀
      = (√(2 * π) * (√(2 * π))⁻¹) *
        (rexp (-sumSq y / (2 * σsq)) *
          (normalDensity (multiNPPPostMean n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k)
            (multiNPPPostVar n σsq n₀ σ₀sq a₀k) θ *
            √(multiNPPPostVar n σsq n₀ σ₀sq a₀k) *
            rexp (multiNPPPostMean n σsq (sampleMean y) n₀ σ₀sq y₀Bar a₀k ^ 2 /
              (2 * multiNPPPostVar n σsq n₀ σ₀sq a₀k))) *
          (rexp (-a₀ / (2 * multiC n₀ σ₀sq v) *
            ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2) *
            √(a₀ * multiC n₀ σ₀sq v)) * π_a₀ a₀) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Specialization of `bnppJointPosteriorKernel_at_multiDatasetDiscount_eq` to $a_0 = f(v)$, where
$h_k(f(v)) = c_k(v) f(v)$ (`multiEffectiveDiscount`, Appendix A.2 line 660). -/
theorem bnppJointPosteriorKernel_at_multiEffectiveDiscount_eq {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (hK : 0 < K)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ : ℝ → ℝ) {v : ℝ} (hv : 0 < v) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    bnppJointPosteriorKernel y σsq y₀ σ₀ (multiDatasetDiscount n₀ σ₀sq v) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v) =
      rexp (-sumSq y / (2 * σsq)) *
        multiNPPCondPosteriorFactor n σsq (sampleMean y) n₀ σ₀sq y₀Bar
          (multiEffectiveDiscount n₀ σ₀sq v) θ *
        multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        π_a₀ (multiDiscountMap n₀ σ₀sq v) := by
  intro σ₀sq y₀Bar
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hf : 0 < multiDiscountMap n₀ σ₀sq v := (multiDiscountMap_mem_Ioo hK hv hn₀ hσ₀sq).1
  have hfun : multiEffectiveDiscount n₀ σ₀sq v =
      fun k ↦ multiDatasetDiscount n₀ σ₀sq v k (multiDiscountMap n₀ σ₀sq v) := by
    ext k; rw [multiEffectiveDiscount_def, multiDatasetDiscount_def]
  rw [hfun]
  exact bnppJointPosteriorKernel_at_multiDatasetDiscount_eq hn y hσ hn₀ hK y₀ hσ₀ π_a₀ hv hf θ

/-- Exact Gaussian density form of the normalized multiple-dataset historical power-prior factor:
$L_0(\theta \mid y_0)^{a_0} / c(a_0) = N(\theta \mid M, A_0^{-1})$ where
$A_0 = \sum_{k=1}^K \frac{n_{0k} a_{0k}}{\sigma_{0k}^2}$ and
$M = \text{multiHistWeightedMean}$. -/
theorem multiHistNormalizedLikelihood_eq_normalDensity {K : ℕ} {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ a₀k : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀ k)
    (hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) (θ : ℝ) :
    multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k =
      normalDensity
        (multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2) (fun k ↦ sampleMean (y₀ k)) a₀k)
        (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2)⁻¹ θ := by
  let A₀ := ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2
  let B₀ := ∑ k : Fin K, (n₀ k : ℝ) * a₀k k * sampleMean (y₀ k) / σ₀ k ^ 2
  let C₀ := -∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k)
  let M := multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2) (fun k ↦ sampleMean (y₀ k)) a₀k
  have hM : M = B₀ / A₀ := by dsimp [M, A₀, B₀]; rw [multiHistWeightedMean_def]
  have hexp : (-∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ) =
      -(1 / 2) * (A₀ * θ ^ 2 - 2 * B₀ * θ) + C₀ := by
    have hsub : ∀ k : Fin K,
        (a₀k k / (2 * σ₀ k ^ 2)) * sumSqSub (y₀ k) θ =
          (1 / 2) * (((n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) * θ ^ 2 -
            2 * ((n₀ k : ℝ) * a₀k k * sampleMean (y₀ k) / σ₀ k ^ 2) * θ) +
            (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k) := fun k ↦ by
      rw [sumSqSub_eq_sumSq_sub_two_mul_add (hn₀ k) (y₀ k) θ]; ring
    simp_rw [hsub, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [A₀, B₀, C₀]; ring
  have hA₀' : 0 < A₀ := hA₀
  have hnum_eq : multiHistDiscountedLikelihood y₀ σ₀ a₀k θ =
      (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
        (√(2 * π) * √(A₀⁻¹) * normalDensity M A₀⁻¹ θ * rexp (B₀ ^ 2 / (2 * A₀) + C₀)) := by
    rw [multiHistDiscountedLikelihood_eq_prod_mul_exp y₀ hσ₀ a₀k θ, hexp,
      Real.exp_add (-(1 / 2) * (A₀ * θ ^ 2 - 2 * B₀ * θ)),
      exp_neg_half_quad_eq_normalDensity hA₀', hM,
      Real.exp_add (B₀ ^ 2 / (2 * A₀)) C₀]
    have hAne : A₀ ≠ 0 := hA₀'.ne'
    have hexp_sq : (B₀ / A₀) ^ 2 / (2 * A₀⁻¹) = B₀ ^ 2 / (2 * A₀) := by field_simp
    rw [hexp_sq]; ring
  have hden_eq : multiNPPNormalizingConst y₀ σ₀ a₀k =
      (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
        (√(2 * π) * √(A₀⁻¹) * rexp (B₀ ^ 2 / (2 * A₀) + C₀)) := by
    rw [multiNPPNormalizingConst_eq hn₀ y₀ hσ₀ hA₀']
    have hMC : B₀ ^ 2 / (2 * A₀) + C₀ =
        -∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * (sumSq (y₀ k) - (n₀ k : ℝ) * M ^ 2) := by
      have h1 : ∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * (sumSq (y₀ k) - (n₀ k : ℝ) * M ^ 2) =
          (∑ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * sumSq (y₀ k)) - (1 / 2) * A₀ * M ^ 2 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        have ht : ∀ k : Fin K, (a₀k k / (2 * σ₀ k ^ 2)) * ((n₀ k : ℝ) * M ^ 2) =
            (1 / 2) * ((n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) * M ^ 2 := fun k ↦ by ring
        simp_rw [ht, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      rw [h1, hM]; dsimp [C₀]; have hAne : A₀ ≠ 0 := hA₀'.ne'; field_simp; ring
    have h2pi : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) ^ (-(1 / 2 : ℝ)) =
        √(2 * π) * √(A₀⁻¹) := by
      have hsum2pi : (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / (2 * π * σ₀ k ^ 2)) =
          (2 * π)⁻¹ * A₀ := by
        dsimp [A₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum2pi, Real.mul_rpow (by positivity) hA₀'.le, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity), inv_inv, Real.rpow_neg hA₀'.le,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    rw [← hMC, h2pi]; ring
  have hprod_pos : 0 < ∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k) :=
    Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hσ₀ k) _
  have hfac_pos : 0 < (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
      (√(2 * π) * √(A₀⁻¹) * rexp (B₀ ^ 2 / (2 * A₀) + C₀)) :=
    mul_pos hprod_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (inv_pos.mpr hA₀'))) (Real.exp_pos _))
  rw [hnum_eq, hden_eq]
  rw [show (∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
      (√(2 * π) * √(A₀⁻¹) * normalDensity M A₀⁻¹ θ * rexp (B₀ ^ 2 / (2 * A₀) + C₀)) =
      ((∏ k : Fin K, σ₀ k ^ (-(n₀ k : ℝ) * a₀k k)) *
        (√(2 * π) * √(A₀⁻¹) * rexp (B₀ ^ 2 / (2 * A₀) + C₀))) *
        normalDensity M A₀⁻¹ θ from by ring,
    mul_div_cancel_left₀ _ hfac_pos.ne']

lemma multiHistNormalizedLikelihood_nonneg {K : ℕ} {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ a₀k : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀ k)
    (hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) (θ : ℝ) :
    0 ≤ multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k := by
  rw [multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ hA₀ θ]
  exact normalDensity_nonneg _ _ _

/-- Uniform upper bound $L_0(\theta \mid y_0)^{a_0} / c(a_0) \le
\sqrt{\frac{\sum_{k=1}^K n_{0k} / \sigma_{0k}^2}{2\pi}}$ valid for all $a_{0k} \le 1$ with
$A_0 > 0$. -/
theorem multiHistNormalizedLikelihood_le {K : ℕ} {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ a₀k : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀ k) (ha₀_le : ∀ k, a₀k k ≤ 1)
    (hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2) (θ : ℝ) :
    multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k ≤
      √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) := by
  let A₀ := ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2
  rw [multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ hA₀ θ,
    normalDensity_of_nonneg (inv_nonneg.mpr hA₀.le)]
  have hexp_le : rexp (-((θ - multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2)
      (fun k ↦ sampleMean (y₀ k)) a₀k) ^ 2) / (2 * A₀⁻¹)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hle1 : (√(2 * π * A₀⁻¹))⁻¹ * rexp (-((θ - multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2)
      (fun k ↦ sampleMean (y₀ k)) a₀k) ^ 2) / (2 * A₀⁻¹)) ≤ (√(2 * π * A₀⁻¹))⁻¹ :=
    mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp_le
  have hinv_eq : (√(2 * π * A₀⁻¹))⁻¹ = √(A₀ / (2 * π)) := by
    rw [← Real.sqrt_inv, show (2 * π * A₀⁻¹)⁻¹ = A₀ / (2 * π) from by
      have hAne : A₀ ≠ 0 := hA₀.ne'; field_simp]
  have hA₀_le : A₀ ≤ ∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hfac : 0 ≤ (n₀ k : ℝ) / σ₀ k ^ 2 := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2
        = ((n₀ k : ℝ) / σ₀ k ^ 2) * a₀k k := by ring
      _ ≤ ((n₀ k : ℝ) / σ₀ k ^ 2) * 1 := mul_le_mul_of_nonneg_left (ha₀_le k) hfac
      _ = (n₀ k : ℝ) / σ₀ k ^ 2 := mul_one _
  exact hle1.trans (by rw [hinv_eq]; exact Real.sqrt_le_sqrt (by gcongr))

/-! ### Multiple-Dataset BHM Marginalizations over $\theta_0$ and $\mu$ -/

/-- Exact marginalization of $\theta_0 \in \mathbb{R}^K$ in the multiple-dataset BHM
(Appendix A.2, lines 580–596). -/
theorem multiBHMThetaMuVKernel_eq {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀sq k) (y₀Bar : Fin K → ℝ)
    (π_v : ℝ → ℝ) (θ μ : ℝ) {v : ℝ} (hv : 0 < v) :
    multiBHMThetaMuVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ μ v =
      (√(2 * π)) ^ K *
        rexp (-∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) *
        π_v v * v ^ (-((K : ℝ) + 1) / 2) * (∏ k : Fin K, √(multiN n₀ σ₀sq v k)) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (θ - μ) ^ 2 / (2 * v) -
          (K : ℝ) * μ ^ 2 / (2 * v) +
          (1 / 2) * ∑ k : Fin K, (multiY n₀ σ₀sq y₀Bar k + μ / v) ^ 2 * multiN n₀ σ₀sq v k) := by
  rw [multiBHMThetaMuVKernel_def]
  have hrew : ∀ θ₀ : Fin K → ℝ,
      multiBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v =
        (π_v v * v ^ (-((K : ℝ) + 1) / 2) *
          rexp (-∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) *
          rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (θ - μ) ^ 2 / (2 * v) -
            (K : ℝ) * μ ^ 2 / (2 * v))) *
        ∏ k : Fin K,
          rexp (-(1 / 2) * (((n₀ k : ℝ) / σ₀sq k + 1 / v) * θ₀ k ^ 2 -
            2 * (multiY n₀ σ₀sq y₀Bar k + μ / v) * θ₀ k) + 0) := fun θ₀ ↦ by
    have hexp :
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (1 / 2) * (∑ k : Fin K, (n₀ k : ℝ) * (y₀Bar k - θ₀ k) ^ 2 / σ₀sq k) -
          (θ - μ) ^ 2 / (2 * v) - (1 / (2 * v)) * ∑ k : Fin K, (θ₀ k - μ) ^ 2) =
        ((-∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) +
          (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (θ - μ) ^ 2 / (2 * v) -
            (K : ℝ) * μ ^ 2 / (2 * v))) +
        ∑ k : Fin K,
          (-(1 / 2) * (((n₀ k : ℝ) / σ₀sq k + 1 / v) * θ₀ k ^ 2 -
            2 * (multiY n₀ σ₀sq y₀Bar k + μ / v) * θ₀ k) + 0) := by
      have hterm : ∀ k : Fin K,
          (-(1 / 2) * (((n₀ k : ℝ) / σ₀sq k + 1 / v) * θ₀ k ^ 2 -
            2 * (multiY n₀ σ₀sq y₀Bar k + μ / v) * θ₀ k) + 0) =
          -(1 / 2) * ((n₀ k : ℝ) * (y₀Bar k - θ₀ k) ^ 2 / σ₀sq k) -
            (1 / (2 * v)) * (θ₀ k - μ) ^ 2 +
            (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k) + μ ^ 2 / (2 * v) := fun k ↦ by
        rw [multiY_def]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [multiBHMJointKernel_def, hexp, Real.exp_add, Real.exp_add, Real.exp_sum]; ring
  simp_rw [hrew]
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (k : Fin K) (x : ℝ) ↦
        rexp (-(1 / 2) * (((n₀ k : ℝ) / σ₀sq k + 1 / v) * x ^ 2 -
          2 * (multiY n₀ σ₀sq y₀Bar k + μ / v) * x) + 0))]
  have hk_int : ∀ k : Fin K,
      (∫ x : ℝ, rexp (-(1 / 2) * (((n₀ k : ℝ) / σ₀sq k + 1 / v) * x ^ 2 -
        2 * (multiY n₀ σ₀sq y₀Bar k + μ / v) * x) + 0)) =
      √(2 * π) * √(multiN n₀ σ₀sq v k) *
        rexp ((1 / 2) * ((multiY n₀ σ₀sq y₀Bar k + μ / v) ^ 2 * multiN n₀ σ₀sq v k)) := fun k ↦ by
    have ha : 0 < (n₀ k : ℝ) / σ₀sq k + 1 / v :=
      add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le) (one_div_pos.mpr hv)
    rw [integral_exp_neg_half_quad ha]
    have hrpow : ((n₀ k : ℝ) / σ₀sq k + 1 / v) ^ (-(1 / 2 : ℝ)) = √(multiN n₀ σ₀sq v k) := by
      rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, multiN_def]
    rw [hrpow]
    congr 2
    rw [multiN_def, add_zero, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hk_int, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  rw [Real.exp_add (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (θ - μ) ^ 2 / (2 * v) -
    (K : ℝ) * μ ^ 2 / (2 * v))]
  ring

/-- Exact marginalization of $\mu \in \mathbb{R}$ in the multiple-dataset BHM, yielding the
$(\theta, v)$ joint posterior factorization in terms of `multiR` and
`multiBHMCondPosteriorFactor` (Appendix A.2, lines 598–626, 665–669). -/
theorem multiBHMThetaVKernel_eq {K : ℕ} {n : ℕ} (hn : n ≠ 0) {σsq : ℝ} (hσ : 0 < σsq) (yBar : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀sq k) (y₀Bar : Fin K → ℝ)
    (π_v : ℝ → ℝ) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    multiBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v =
      ((√(2 * π)) ^ (K + 2) *
        rexp (-(n : ℝ) * yBar ^ 2 / (2 * σsq) -
          ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k))) *
        multiBHMCondPosteriorFactor n σsq yBar n₀ σ₀sq y₀Bar v θ *
        multiR n₀ σ₀sq y₀Bar v * π_v v := by
  rw [multiBHMThetaVKernel_def]
  simp_rw [multiBHMThetaMuVKernel_eq n σsq yBar n₀ hσ₀ y₀Bar π_v θ _ hv]
  have hA : 0 < multiA n₀ σ₀sq v := multiA_pos hv hσ₀
  have hrew : ∀ μ : ℝ,
      (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (θ - μ) ^ 2 / (2 * v) -
        (K : ℝ) * μ ^ 2 / (2 * v) +
        (1 / 2) * ∑ k : Fin K, (multiY n₀ σ₀sq y₀Bar k + μ / v) ^ 2 * multiN n₀ σ₀sq v k) =
      (-(1 / 2) * (multiA n₀ σ₀sq v * μ ^ 2 - 2 * multiB n₀ σ₀sq y₀Bar v θ * μ) +
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) +
          (1 / 2) * ∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k)) := fun μ ↦ by
    have hsum : (∑ k : Fin K, (multiY n₀ σ₀sq y₀Bar k + μ / v) ^ 2 * multiN n₀ σ₀sq v k) =
        (∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k) +
          2 * (∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / v) * μ +
          ((∑ k : Fin K, multiN n₀ σ₀sq v k) / v ^ 2) * μ ^ 2 := by
      have hk : ∀ k : Fin K,
          (multiY n₀ σ₀sq y₀Bar k + μ / v) ^ 2 * multiN n₀ σ₀sq v k =
            multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k +
              2 * (multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / v) * μ +
              (multiN n₀ σ₀sq v k / v ^ 2) * μ ^ 2 := fun k ↦ by ring
      simp_rw [hk, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_div]
    rw [hsum, multiA_def, multiB_def]; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_exp_neg_half_quad hA]
  have hrpowA : multiA n₀ σ₀sq v ^ (-(1 / 2 : ℝ)) = (√(multiA n₀ σ₀sq v))⁻¹ := by
    rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  rw [hrpowA]
  let a_b := (n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v)
  let b_b := (n : ℝ) * yBar / σsq +
    ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / (v ^ 2 * multiA n₀ σ₀sq v)
  have ha_b : 0 < a_b := by
    have h1 : 0 < (n : ℝ) / σsq := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hσ
    have h2 : 0 ≤ 1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v) := by
      rw [(inv_v_sub_inv_v_sq_multiA n₀ hv hσ₀).2]
      exact mul_nonneg (multiDiscountMap_pos hv hσ₀).le (multiC_nonneg hv hσ₀)
    dsimp [a_b]; linarith
  have hexp_theta :
      multiB n₀ σ₀sq y₀Bar v θ ^ 2 / (2 * multiA n₀ σ₀sq v) +
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - θ ^ 2 / (2 * v) +
          (1 / 2) * ∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k) =
      (-(n : ℝ) * yBar ^ 2 / (2 * σsq)) +
        (-(1 / 2) * (a_b * θ ^ 2 - 2 * b_b * θ)) +
        ((∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k * multiN n₀ σ₀sq v k) ^ 2 /
          (2 * v ^ 2 * multiA n₀ σ₀sq v)) +
        ((1 / 2) * ∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k) := by
    have hsum1 : (∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / v) =
        (∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k * multiN n₀ σ₀sq v k) / v := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum2 : (∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k /
        (v ^ 2 * multiA n₀ σ₀sq v)) =
        (∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k * multiN n₀ σ₀sq v k) /
          (v ^ 2 * multiA n₀ σ₀sq v) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp [a_b, b_b]
    rw [multiB_def, hsum1, hsum2]
    have hvne : v ≠ 0 := hv.ne'
    have hAne : multiA n₀ σ₀sq v ≠ 0 := hA.ne'
    field_simp; ring
  rw [hexp_theta, Real.exp_add, Real.exp_add, Real.exp_add,
    exp_neg_half_quad_eq_normalDensity ha_b]
  have hmean : b_b / a_b = multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v := by
    rw [multiBHMPostMean_def, multiBHMPostVar_def]; dsimp [a_b, b_b]; rw [div_eq_mul_inv]
  have hvar : a_b⁻¹ = multiBHMPostVar n σsq n₀ σ₀sq v := by rw [multiBHMPostVar_def]
  rw [hmean, hvar]
  rw [multiBHMCondPosteriorFactor_def, multiBHMCondPosterior_def, multiBHMPostStd_def,
    multiR_def]
  rw [pow_succ (√(2 * π)) (K + 1), pow_succ (√(2 * π)) K]
  have hexp_const :
      (-(n : ℝ) * yBar ^ 2 / (2 * σsq) -
        ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) =
      (-∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) +
        (-(n : ℝ) * yBar ^ 2 / (2 * σsq)) := by ring
  rw [hexp_const, Real.exp_add]; ring

/-! ### Derivative of `multiDiscountMap` and Appendix A.2 Sign Discrepancy -/

/-- Exact derivative of the multiple-dataset variance-to-discounting transformation $f(v)$:
$f'(v) = -\text{multiDiscountAbsDeriv}(v)$ for $v > 0$ (Appendix A.2, line 672). -/
theorem hasDerivAt_multiDiscountMap {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀sq k) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (multiDiscountMap n₀ σ₀sq) (-(multiDiscountAbsDeriv n₀ σ₀sq v)) v := by
  let r : Fin K → ℝ := fun k ↦ (n₀ k : ℝ) / σ₀sq k
  have hr : ∀ k, 0 ≤ r k := fun k ↦ div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le
  have hterm : ∀ k : Fin K,
      HasDerivAt (fun x : ℝ ↦ r k / (r k + 1 / x))
        (r k * (r k + 1 / v) ^ (-2 : ℤ) * v ^ (-2 : ℤ)) v := fun k ↦ by
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(v ^ 2)⁻¹) v := by
      simpa only [one_div] using hasDerivAt_inv hv.ne'
    have hden : HasDerivAt (fun x : ℝ ↦ r k + 1 / x) (-(v ^ 2)⁻¹) v := hinv.const_add (r k)
    have hden_pos : 0 < r k + 1 / v := add_pos_of_nonneg_of_pos (hr k) (one_div_pos.mpr hv)
    convert (hasDerivAt_const v (r k)).div hden hden_pos.ne' using 1
    simp only [zpow_neg, zpow_two]; ring
  have hsum0 : HasDerivAt (fun x : ℝ ↦ ∑ k : Fin K, r k / (r k + 1 / x))
      (∑ k : Fin K, r k * (r k + 1 / v) ^ (-2 : ℤ) * v ^ (-2 : ℤ)) v := by
    simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k
  have hsum : HasDerivAt (fun x : ℝ ↦ 1 + ∑ k : Fin K, r k / (r k + 1 / x))
      (∑ k : Fin K, r k * (r k + 1 / v) ^ (-2 : ℤ) * v ^ (-2 : ℤ)) v := hsum0.const_add (1 : ℝ)
  have hsum_pos : 0 < 1 + ∑ k : Fin K, r k / (r k + 1 / v) := by
    have : 0 ≤ ∑ k : Fin K, r k / (r k + 1 / v) := Finset.sum_nonneg fun k _ ↦
      div_nonneg (hr k) (add_pos_of_nonneg_of_pos (hr k) (one_div_pos.mpr hv)).le
    linarith
  have hfun : (fun x : ℝ ↦ (1 + ∑ k : Fin K, r k / (r k + 1 / x))⁻¹) =
      multiDiscountMap n₀ σ₀sq := by
    ext x; rw [multiDiscountMap_def]
  rw [← hfun]
  refine (hsum.inv hsum_pos.ne').congr_deriv ?_
  rw [multiDiscountAbsDeriv_def]; dsimp [r]; simp only [zpow_neg, zpow_two]; ring

theorem multiDiscountAbsDeriv_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    0 < multiDiscountAbsDeriv n₀ σ₀sq v := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [multiDiscountAbsDeriv_def]
  have h1 : 0 < 1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    have : 0 ≤ ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le)
          (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le)
            (one_div_pos.mpr hv)).le
    linarith
  refine mul_pos (zpow_pos h1 (-2 : ℤ)) (Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty)
  have hr : 0 < (n₀ k : ℝ) / σ₀sq k :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
  exact mul_pos (mul_pos hr (zpow_pos (add_pos hr (one_div_pos.mpr hv)) (-2 : ℤ)))
    (zpow_pos hv (-2 : ℤ))

/-- Exact absolute derivative $\lvert f'(v)\rvert = \text{multiDiscountAbsDeriv}(v)$ for $v > 0$. -/
theorem abs_deriv_multiDiscountMap {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀sq k) {v : ℝ} (hv : 0 < v) :
    |deriv (multiDiscountMap n₀ σ₀sq) v| = multiDiscountAbsDeriv n₀ σ₀sq v := by
  rw [(hasDerivAt_multiDiscountMap n₀ hσ₀ hv).deriv, abs_neg, abs_of_nonneg]
  rw [multiDiscountAbsDeriv_def]
  have h1 : 0 < 1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    have : 0 ≤ ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) :=
      Finset.sum_nonneg fun k _ ↦
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le)
          (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le)
            (one_div_pos.mpr hv)).le
    linarith
  refine mul_nonneg (zpow_pos h1 (-2 : ℤ)).le (Finset.sum_nonneg fun k _ ↦ ?_)
  have hr : 0 ≤ (n₀ k : ℝ) / σ₀sq k := div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le
  exact mul_nonneg
    (mul_nonneg hr (zpow_pos (add_pos_of_nonneg_of_pos hr (one_div_pos.mpr hv)) (-2 : ℤ)).le)
    (zpow_pos hv (-2 : ℤ)).le

/-- The literal expression with a leading minus sign printed for $\lvert df(v)/dv\rvert$ in
Appendix A.2 (line 672) equals the signed derivative $f'(v) < 0$, whereas the absolute Jacobian
$\lvert f'(v)\rvert$ is strictly positive (`README.md#formalization-notes`). -/
theorem multiDiscountDeriv_printed_sign_discrepancy {K : ℕ} {n₀ : Fin K → ℕ}
    {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    deriv (multiDiscountMap n₀ σ₀sq) v = -(multiDiscountAbsDeriv n₀ σ₀sq v) ∧
      -(multiDiscountAbsDeriv n₀ σ₀sq v) < 0 ∧
      0 < |deriv (multiDiscountMap n₀ σ₀sq) v| := by
  have hpos := multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀
  refine ⟨(hasDerivAt_multiDiscountMap n₀ hσ₀ hv).deriv, neg_lt_zero.mpr hpos, ?_⟩
  rw [abs_deriv_multiDiscountMap n₀ hσ₀ hv]
  exact hpos

theorem strictAntiOn_multiDiscountMap {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    StrictAntiOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ fun v hv ↦ ?_
  · exact fun v hv ↦ (hasDerivAt_multiDiscountMap n₀ hσ₀ hv).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hv
    rw [(hasDerivAt_multiDiscountMap n₀ hσ₀ hv).deriv, neg_lt_zero]
    exact multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀

/-- For $v > 0$, $f(v) = \mathrm{multiDiscountMap}(v)$ lies in `bnppAdmissibleDomain K`
$= (\frac{1}{K+1}, 1)$. -/
theorem multiDiscountMap_mem_bnppAdmissibleDomain {K : ℕ} {n₀ : Fin K → ℕ}
    {σ₀sq : Fin K → ℝ} {v : ℝ} (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0)
    (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiDiscountMap n₀ σ₀sq v ∈ bnppAdmissibleDomain K := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [bnppAdmissibleDomain_def, mem_Ioo, multiDiscountMap_def]
  have hterm_lt : ∀ k : Fin K,
      ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) < 1 := fun k ↦ by
    have hr : 0 < (n₀ k : ℝ) / σ₀sq k :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
    have hinv : 0 < 1 / v := one_div_pos.mpr hv
    exact (div_lt_one (add_pos hr hinv)).mpr (lt_add_of_pos_right _ hinv)
  have hterm_pos : ∀ k : Fin K,
      0 < ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := fun k ↦ by
    have hr : 0 < (n₀ k : ℝ) / σ₀sq k :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
    exact div_pos hr (add_pos hr (one_div_pos.mpr hv))
  have hsum_pos : 0 < ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    exact Finset.sum_pos (fun k _ ↦ hterm_pos k) Finset.univ_nonempty
  have hsum_lt : (∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)) <
      (K : ℝ) := by
    calc ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)
        < ∑ _k : Fin K, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hterm_lt k
      _ = (K : ℝ) := by simp
  refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
  rw [one_div, inv_lt_inv₀ (by positivity) (by linarith)]
  linarith

/-- Exact image characterization: `multiDiscountMap n₀ σ₀sq` maps $(0, \infty)$ onto
`bnppAdmissibleDomain K` $= (\frac{1}{K+1}, 1)$. -/
theorem image_multiDiscountMap_Ioi {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ) = bnppAdmissibleDomain K := by
  ext a₀
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact multiDiscountMap_mem_bnppAdmissibleDomain hK hv hn₀ hσ₀
  · intro ha₀
    rw [bnppAdmissibleDomain_def, mem_Ioo] at ha₀
    have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
    let r : Fin K → ℝ := fun k ↦ (n₀ k : ℝ) / σ₀sq k
    have hr_pos : ∀ k, 0 < r k := fun k ↦
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
    let S₁ : ℝ := ∑ k : Fin K, r k
    let S₂ : ℝ := ∑ k : Fin K, (r k)⁻¹
    have hS₁ : 0 < S₁ := Finset.sum_pos (fun k _ ↦ hr_pos k) Finset.univ_nonempty
    have hS₂ : 0 < S₂ := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hr_pos k)) Finset.univ_nonempty
    have ha₀_pos : 0 < a₀ := (by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1)).trans ha₀.1
    have h1_lt : 1 < 1 / a₀ := one_lt_one_div ha₀_pos ha₀.2
    have hinv_lt : 1 / a₀ < (K : ℝ) + 1 := by
      rw [one_div, inv_lt_comm₀ ha₀_pos (by positivity), ← one_div]
      exact ha₀.1
    let v₁ : ℝ := (1 / a₀ - 1) / (2 * S₁)
    let v₂ : ℝ := (2 * S₂) / (((K : ℝ) + 1) - 1 / a₀)
    have hv₁ : 0 < v₁ := div_pos (by linarith) (by positivity)
    have hv₂ : 0 < v₂ := div_pos (by positivity) (by linarith)
    have hm₁ : a₀ < multiDiscountMap n₀ σ₀sq v₁ := by
      have hsum_le : (∑ k : Fin K, r k / (r k + 1 / v₁)) ≤ v₁ * S₁ := by
        calc ∑ k : Fin K, r k / (r k + 1 / v₁)
            ≤ ∑ k : Fin K, v₁ * r k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hden : (1 / v₁) ≤ r k + 1 / v₁ := le_add_of_nonneg_left (hr_pos k).le
              calc r k / (r k + 1 / v₁) ≤ r k / (1 / v₁) :=
                    div_le_div_of_nonneg_left (hr_pos k).le (one_div_pos.mpr hv₁) hden
                _ = v₁ * r k := by rw [one_div, div_inv_eq_mul, mul_comm]
          _ = v₁ * S₁ := by simp only [S₁, Finset.mul_sum]
      have hv₁S : v₁ * S₁ = (1 / a₀ - 1) / 2 := by
        dsimp [v₁]; have hS₁ne : S₁ ≠ 0 := hS₁.ne'; field_simp
      have hden_lt : 1 + ∑ k : Fin K, r k / (r k + 1 / v₁) < 1 / a₀ := by
        dsimp [r] at hsum_le; linarith
      have hden_pos : 0 < 1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) /
          ((n₀ k : ℝ) / σ₀sq k + 1 / v₁) := by
        have hnn : 0 ≤ ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) /
            ((n₀ k : ℝ) / σ₀sq k + 1 / v₁) :=
          Finset.sum_nonneg fun k _ ↦ div_nonneg (hr_pos k).le
            (add_pos (hr_pos k) (one_div_pos.mpr hv₁)).le
        linarith
      rw [multiDiscountMap_def, lt_inv_comm₀ ha₀_pos hden_pos]
      simpa [r, one_div] using hden_lt
    have hm₂ : multiDiscountMap n₀ σ₀sq v₂ < a₀ := by
      have hdiff_le : (K : ℝ) - (∑ k : Fin K, r k / (r k + 1 / v₂)) ≤ S₂ / v₂ := by
        calc (K : ℝ) - ∑ k : Fin K, r k / (r k + 1 / v₂)
            = ∑ k : Fin K, (1 - r k / (r k + 1 / v₂)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
          _ ≤ ∑ k : Fin K, (r k)⁻¹ / v₂ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hden_pos : 0 < r k + 1 / v₂ := add_pos (hr_pos k) (one_div_pos.mpr hv₂)
              have heq : 1 - r k / (r k + 1 / v₂) = (1 / v₂) / (r k + 1 / v₂) := by
                rw [one_sub_div hden_pos.ne', add_sub_cancel_left]
              rw [heq]
              calc (1 / v₂) / (r k + 1 / v₂) ≤ (1 / v₂) / r k :=
                    div_le_div_of_nonneg_left (one_div_pos.mpr hv₂).le (hr_pos k)
                      (le_add_of_nonneg_right (one_div_pos.mpr hv₂).le)
                _ = (r k)⁻¹ / v₂ := by
                    rw [one_div, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
          _ = S₂ / v₂ := by simp only [S₂, Finset.sum_div]
      have hS₂v : S₂ / v₂ = (((K : ℝ) + 1) - 1 / a₀) / 2 := by
        dsimp [v₂]; have hS₂ne : S₂ ≠ 0 := hS₂.ne'; field_simp
      have hden_gt : 1 / a₀ < 1 + ∑ k : Fin K, r k / (r k + 1 / v₂) := by
        dsimp [r] at hdiff_le; linarith
      have hden_pos₂ : 0 < 1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) /
          ((n₀ k : ℝ) / σ₀sq k + 1 / v₂) := by
        have hnn : 0 ≤ ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) /
            ((n₀ k : ℝ) / σ₀sq k + 1 / v₂) :=
          Finset.sum_nonneg fun k _ ↦ div_nonneg (hr_pos k).le
            (add_pos (hr_pos k) (one_div_pos.mpr hv₂)).le
        linarith
      rw [multiDiscountMap_def, inv_lt_comm₀ hden_pos₂ ha₀_pos]
      simpa [r, one_div] using hden_gt
    have hv₁_le_v₂ : v₁ ≤ v₂ := by
      by_contra hlt
      have hle : v₂ ≤ v₁ := le_of_not_ge hlt
      have hfa := (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).antitoneOn hv₂ hv₁ hle
      linarith
    have hcont : ContinuousOn (multiDiscountMap n₀ σ₀sq) (Icc v₁ v₂) := fun v hv ↦
      (hasDerivAt_multiDiscountMap n₀ hσ₀ (hv₁.trans_le hv.1)).continuousAt.continuousWithinAt
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hv₁_le_v₂ hcont ⟨hm₂.le, hm₁.le⟩
    exact ⟨v, hv₁.trans_le hv_mem.1, hv_eq⟩

/-- Bijection between $v \in (0, \infty)$ and $a_0 \in \mathrm{bnppAdmissibleDomain}\ K$
$= (\frac{1}{K+1}, 1)$ under `multiDiscountMap n₀ σ₀sq`. -/
theorem multiDiscountMap_bijOn {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    BijOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) (bnppAdmissibleDomain K) :=
  ⟨fun _ hv ↦ multiDiscountMap_mem_bnppAdmissibleDomain hK hv hn₀ hσ₀,
   (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).injOn,
   fun _ ha₀ ↦ (image_multiDiscountMap_Ioi hK hn₀ hσ₀).symm ▸ ha₀⟩

/-- One-dimensional change-of-variables formula on $v \in (0, \infty)$ under the transformation
$a_0 = f(v) = \text{multiDiscountMap}(v)$. -/
theorem integral_image_multiDiscountMap_eq {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (g : ℝ → ℝ) :
    (∫ a₀ in multiDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ), g a₀) =
      ∫ v in Ioi (0 : ℝ),
        multiDiscountAbsDeriv n₀ σ₀sq v * g (multiDiscountMap n₀ σ₀sq v) := by
  have hinj : InjOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) :=
    (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).injOn
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (multiDiscountMap n₀ σ₀sq)
        (deriv (multiDiscountMap n₀ σ₀sq) v) (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_multiDiscountMap n₀ hσ₀ hv).differentiableAt.hasDerivAt.hasDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  rw [smul_eq_mul, abs_deriv_multiDiscountMap n₀ hσ₀ hv]

end Papers.arxiv_2404_02453
