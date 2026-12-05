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

public import Papers.arxiv_2404_02453.SinglePriors
public import Papers.arxiv_2404_02453.Theorem22
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# K = 1 Reduction, Section 3.1 Borrowing Properties, Pediatric Lupus Application, and Appendix B
(Figure 8)

Formalization of (`arXiv:2404.02453v2`, `paper2_JBS.tex`):
1. Exact $K = 1$ reduction connecting Theorem 2.2 to Theorem 2.1, including `multiDiscountMap`,
   `multiBNPPDiscountTransform`, conditional posterior parameters, BHM joint/marginal posteriors,
   ANPP marginal posterior (`bnppMarginalPosterior`), and `multiInducedPriorV`.
2. Section 3.1 borrowing monotonicity properties of the ANPP for both `multiDatasetDiscount` and
   `multiBNPPDiscountTransform` (plus strict monotonicity in $v$ and $a_0$), instantiated on the
   Figure 1, Figure 2, and Appendix B (Figure 9) simulation configurations.
3. Section 4 log-odds-ratio normal approximation for the PLUTO pediatric lupus clinical trial
   ($n = 92$) borrowing from adult studies BLISS-52 ($n_{01} = 548$) and BLISS-76
   ($n_{02} = 577$), including `logit` / `Real.sigmoid` bridges.
4. Appendix B, Figure 8 three-dataset benchmark instantiation with explicit non-constant sample
   data and unit-integral normalized marginal posteriors.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Exact $K = 1$ Reduction from Theorem 2.2 to Theorem 2.1 -/

/-- When $K = 1$, the global BNPP discounting map $f(v)$ simplifies to
$\frac{1 + n_0 v / \sigma_0^2}{1 + 2 v n_0 / \sigma_0^2} \in (\frac{1}{2}, 1)$. -/
theorem multiDiscountMap_fin_one_eq (n₀ : ℕ) {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      (1 + (n₀ : ℝ) * v / σ₀sq) / (1 + 2 * v * (n₀ : ℝ) / σ₀sq) := by
  have hv' : v ≠ 0 := hv.ne'
  have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
  have hden1 : (n₀ : ℝ) / σ₀sq + 1 / v ≠ 0 :=
    (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hσ₀sq.le)
      (one_div_pos.mpr hv)).ne'
  have hden2 : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)).ne'
  rw [multiDiscountMap_def, Fin.sum_univ_one]
  field_simp
  ring

/-- When $K = 1$, $2 f(v) - 1 = f_{\mathrm{single}}(v)$ links `multiDiscountMap` directly to
`singleDiscountMap`. -/
theorem two_mul_multiDiscountMap_fin_one_sub_one (n₀ : ℕ) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    2 * multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v - 1 =
      singleDiscountMap n₀ σ₀sq v := by
  have hden : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)).ne'
  rw [multiDiscountMap_fin_one_eq n₀ hσ₀sq hv, singleDiscountMap_def]
  field_simp
  ring

/-- When $K = 1$, the effective dataset discounting weight $c_1(v) f(v)$ in Theorem 2.2 reduces
identically to `singleDiscountMap`. -/
theorem multiEffectiveDiscount_fin_one_eq_singleDiscountMap (n₀ : ℕ) {σ₀sq v : ℝ}
    (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    multiEffectiveDiscount (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0 =
      singleDiscountMap n₀ σ₀sq v := by
  rw [multiEffectiveDiscount_def, multiCWeight_def, multiDiscountMap_def, Fin.sum_univ_one,
    singleDiscountMap_def]
  have h1 : (n₀ : ℝ) / σ₀sq + 1 / v ≠ 0 :=
    (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) hσ₀sq.le)
      (one_div_pos.mpr hv)).ne'
  have h2 : σ₀sq ≠ 0 := hσ₀sq.ne'
  have h3 : v ≠ 0 := hv.ne'
  have h4 : 1 + (n₀ : ℝ) * v / σ₀sq ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)).ne'
  field_simp
  ring

/-- When $K = 1$, for every admissible global parameter $a_0 \in (\frac{1}{2}, 1)$,
`multiBNPPDiscountTransform` simplifies to the linear affine bijection $h_1(a_0) = 2 a_0 - 1$
mapping $(\frac{1}{2}, 1)$ onto $(0, 1)$. -/
theorem multiBNPPDiscountTransform_fin_one_eq {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq a₀ : ℝ}
    (hσ₀sq : 0 < σ₀sq) (ha₀ : a₀ ∈ bnppAdmissibleDomain 1) :
    multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) 0 a₀ =
      2 * a₀ - 1 := by
  have himg : a₀ ∈ multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) '' Ioi (0 : ℝ) :=
    (image_multiDiscountMap_Ioi Nat.one_pos (fun _ ↦ hn₀) (fun _ ↦ hσ₀sq)).symm ▸ ha₀
  obtain ⟨v, hv, rfl⟩ := himg
  rw [multiBNPPDiscountTransform_multiDiscountMap Nat.one_pos (fun _ ↦ hn₀) (fun _ ↦ hσ₀sq) hv 0,
    multiEffectiveDiscount_fin_one_eq_singleDiscountMap n₀ hσ₀sq hv,
    two_mul_multiDiscountMap_fin_one_sub_one n₀ hσ₀sq hv]

/-- When $K = 1$, the multiple-dataset BHM conditional posterior variance $\sigma_b^2(v)$ reduces
identically to `singleBHMPostVar`. -/
theorem multiBHMPostVar_fin_one_eq_singleBHMPostVar (n : ℕ) (σsq : ℝ) (n₀ : ℕ)
    {σ₀sq v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    multiBHMPostVar n σsq (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      singleBHMPostVar n σsq n₀ σ₀sq v := by
  rw [multiBHMPostVar_eq_multiNPPPostVar n σsq (fun _ : Fin 1 ↦ n₀) hv (fun _ ↦ hσ₀sq),
    multiNPPPostVar_def, Fin.sum_univ_one,
    multiEffectiveDiscount_fin_one_eq_singleDiscountMap n₀ hσ₀sq hv,
    singleBHMPostVar_def, singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv]

/-- When $K = 1$, the multiple-dataset BHM conditional posterior mean $\mu_b(v)$ reduces
identically to `singleBHMPostMean`. -/
theorem multiBHMPostMean_fin_one_eq_singleBHMPostMean (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    {σ₀sq : ℝ} (y₀Bar : ℝ) {v : ℝ} (hσ₀sq : 0 < σ₀sq) (hv : 0 < v) :
    multiBHMPostMean n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) v =
      singleBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v := by
  rw [multiBHMPostMean_eq_multiNPPPostMean n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ y₀Bar)
      hv (fun _ ↦ hσ₀sq),
    multiNPPPostMean_def, multiNPPPostVar_def,
    singleBHMPostMean_def, singleBHMBLimit_eq n σsq yBar n₀ y₀Bar hσ₀sq hv,
    singleBHMALimit_eq_inv_singleNPPPostVar n σsq n₀ hσ₀sq hv]
  simp only [Fin.sum_univ_one, multiEffectiveDiscount_fin_one_eq_singleDiscountMap n₀ hσ₀sq hv]
  ring

private lemma multiBHMJointKernel_fin_one_eq_single (n : ℕ) (σsq yBar : ℝ) (n₀ : ℕ)
    (σ₀sq y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) (θ₀ : Fin 1 → ℝ) (μ v : ℝ) :
    multiBHMJointKernel n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) π_v θ θ₀ μ v =
      singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ (θ₀ 0) μ v := by
  rw [multiBHMJointKernel_def, singleBHMJointKernel_def]
  have hrpow : v ^ (-((1 : ℕ) + 1 : ℝ) / 2) = 1 / v := by
    rw [Nat.cast_one, show -((1 : ℝ) + 1) / 2 = (-1 : ℝ) from by norm_num, Real.rpow_neg_one,
      one_div]
  rw [hrpow]
  simp only [Fin.sum_univ_one]
  have hexp :
      -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (1 / 2) * ((n₀ : ℝ) * (y₀Bar - θ₀ 0) ^ 2 / σ₀sq) -
          (θ - μ) ^ 2 / (2 * v) - (1 / (2 * v)) * (θ₀ 0 - μ) ^ 2 =
        -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀ 0) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ 0 - μ) ^ 2) / (2 * v) := by
    ring
  rw [hexp]
  ring

private lemma integrable_uncurry_singleBHMJointKernel (n : ℕ) (σsq yBar : ℝ) {n₀ : ℕ}
    (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ)
    {v : ℝ} (hv : 0 < v) :
    Integrable (Function.uncurry fun θ₀ μ : ℝ ↦
      singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  let C : ℝ := |1 / v * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))|
  have hcont : Continuous (Function.uncurry fun θ₀ μ : ℝ ↦
      singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v) := by
    change Continuous fun p : ℝ × ℝ ↦
      singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ p.1 p.2 v
    simp_rw [singleBHMJointKernel_def]
    fun_prop
  have hInt1 : Integrable fun θ₀ : ℝ ↦ rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) :=
    (integrable_exp_neg_mul_sq (div_pos hn₀_pos (by positivity))).comp_sub_right y₀Bar
  have hInt2 : Integrable fun μ : ℝ ↦ rexp (-(1 / (2 * v)) * (μ - θ) ^ 2) :=
    (integrable_exp_neg_mul_sq (one_div_pos.mpr (by positivity))).comp_sub_right θ
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      C * (rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (p.1 - y₀Bar) ^ 2) *
        rexp (-(1 / (2 * v)) * (p.2 - θ) ^ 2))) :=
    (hInt1.mul_prod hInt2).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨θ₀, μ⟩ ↦ ?_)
  dsimp only [Function.uncurry]
  rw [singleBHMJointKernel_def, Real.norm_eq_abs]
  have hexp_eq :
      -(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) - (n₀ : ℝ) * (y₀Bar - θ₀) ^ 2 / (2 * σ₀sq) -
          ((θ - μ) ^ 2 + (θ₀ - μ) ^ 2) / (2 * v) =
        (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq)) +
          (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) +
          (-(1 / (2 * v)) * (μ - θ) ^ 2) +
          (-((θ₀ - μ) ^ 2 / (2 * v))) := by
    ring
  rw [show (1 / v) * rexp _ * π_v v =
      (1 / v * π_v v * rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq))) *
        (rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) *
          rexp (-(1 / (2 * v)) * (μ - θ) ^ 2) * rexp (-((θ₀ - μ) ^ 2 / (2 * v)))) from by
    rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_add]; ring]
  have hB : 0 < rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) *
      rexp (-(1 / (2 * v)) * (μ - θ) ^ 2) * rexp (-((θ₀ - μ) ^ 2 / (2 * v))) := by positivity
  rw [abs_mul, abs_of_pos hB]
  have hle1 : rexp (-((θ₀ - μ) ^ 2 / (2 * v))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (sq_nonneg _) (by positivity)
  calc C * (rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) *
        rexp (-(1 / (2 * v)) * (μ - θ) ^ 2) * rexp (-((θ₀ - μ) ^ 2 / (2 * v))))
      ≤ C * (rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) *
          rexp (-(1 / (2 * v)) * (μ - θ) ^ 2) * 1) := by
        gcongr
    _ = C * (rexp (-((n₀ : ℝ) / (2 * σ₀sq)) * (θ₀ - y₀Bar) ^ 2) *
          rexp (-(1 / (2 * v)) * (μ - θ) ^ 2)) := by ring

/-- When $K = 1$, `multiBHMThetaVKernel` agrees identically with `singleBHMThetaVKernel` for
every $v > 0$. -/
theorem multiBHMThetaVKernel_fin_one_eq_single (n : ℕ) (σsq yBar : ℝ) {n₀ : ℕ} (hn₀ : n₀ ≠ 0)
    {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    multiBHMThetaVKernel n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) π_v θ v =
      singleBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmu : ∀ μ : ℝ,
      multiBHMThetaMuVKernel n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
          (fun _ : Fin 1 ↦ y₀Bar) π_v θ μ v =
        ∫ θ₀ : ℝ, singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v := fun μ ↦ by
    rw [multiBHMThetaMuVKernel_def]
    have hfun : (fun θ₀ : Fin 1 → ℝ ↦
        multiBHMJointKernel n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
          (fun _ : Fin 1 ↦ y₀Bar) π_v θ θ₀ μ v) =
        fun θ₀ : Fin 1 → ℝ ↦
          singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ (e θ₀) μ v :=
      funext fun θ₀ ↦ multiBHMJointKernel_fin_one_eq_single n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v
    rw [hfun]
    exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (f := e) (g := fun θ₀ : ℝ ↦ singleBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v)
  rw [multiBHMThetaVKernel_def]
  simp_rw [hmu]
  rw [← MeasureTheory.integral_integral_swap
    (integrable_uncurry_singleBHMJointKernel n σsq yBar hn₀ hσ₀sq y₀Bar π_v θ hv),
    singleBHMThetaVKernel_def]

/-- When $K = 1$, `multiBHMMarginalPosteriorKernel` agrees identically with
`singleBHMMarginalPosteriorKernel`. -/
theorem multiBHMMarginalPosteriorKernel_fin_one_eq_single (n : ℕ) (σsq yBar : ℝ) {n₀ : ℕ}
    (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq) (y₀Bar : ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    multiBHMMarginalPosteriorKernel n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) π_v θ =
      singleBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ := by
  rw [multiBHMMarginalPosteriorKernel_def, singleBHMMarginalPosteriorKernel_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  exact multiBHMThetaVKernel_fin_one_eq_single n σsq yBar hn₀ hσ₀sq y₀Bar π_v θ hv

/-- When $K = 1$, the normalized multiple-dataset BHM marginal posterior equals
`singleBHMMarginalPosterior`, and both integrate to $1$ over $\theta \in \mathbb{R}$. -/
theorem multiBHMMarginalPosterior_fin_one_eq_single {n : ℕ} (hn : n ≠ 0) {σsq : ℝ}
    (hσsq : 0 < σsq) (yBar : ℝ) {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) (π_v : ℝ → ℝ) (hπ_int : IntegrableOn π_v (Ioi (0 : ℝ)))
    (hπ_nn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ π_v v) (hπ_pos : 0 < ∫ v in Ioi (0 : ℝ), π_v v) :
    (∀ θ : ℝ, multiBHMMarginalPosterior n σsq yBar (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) π_v θ =
      singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ, multiBHMMarginalPosterior n σsq yBar (fun _ : Fin 1 ↦ n₀)
        (fun _ : Fin 1 ↦ σ₀sq) (fun _ : Fin 1 ↦ y₀Bar) π_v θ = 1) ∧
    (∫ θ : ℝ, singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ = 1) := by
  have heq : ∀ θ : ℝ, multiBHMMarginalPosterior n σsq yBar (fun _ : Fin 1 ↦ n₀)
        (fun _ : Fin 1 ↦ σ₀sq) (fun _ : Fin 1 ↦ y₀Bar) π_v θ =
      singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ := fun θ ↦ by
    simp_rw [multiBHMMarginalPosterior_def,
      multiBHMMarginalPosteriorKernel_fin_one_eq_single n σsq yBar hn₀ hσ₀sq y₀Bar π_v,
      singleBHMMarginalPosterior_def]
  have hsingle := integral_singleBHMMarginalPosterior_eq_one hn hσsq yBar n₀ hσ₀sq y₀Bar
    hπ_int hπ_nn hπ_pos
  have hmulti : ∫ θ : ℝ, multiBHMMarginalPosterior n σsq yBar (fun _ : Fin 1 ↦ n₀)
      (fun _ : Fin 1 ↦ σ₀sq) (fun _ : Fin 1 ↦ y₀Bar) π_v θ = 1 := by
    have hfun : multiBHMMarginalPosterior n σsq yBar (fun _ : Fin 1 ↦ n₀)
          (fun _ : Fin 1 ↦ σ₀sq) (fun _ : Fin 1 ↦ y₀Bar) π_v =
        singleBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v := funext heq
    rw [hfun, hsingle]
  exact ⟨heq, hmulti, hsingle⟩

/-- When $K = 1$, integrating out $a_0 \in (\frac{1}{2}, 1)$ in `bnppMarginalPosteriorKernel` via
the linear bijection $u = 2 a_0 - 1 \in (0, 1)$ recovers $\frac{1}{2}$ times
`singleNPPMarginalPosteriorKernel` under the pushed-forward prior
$\pi_{\mathrm{single}}(u) = \pi_{a_0}(\frac{u+1}{2})$. -/
theorem bnppMarginalPosteriorKernel_fin_one_eq_single {n n₀ : ℕ} (hn₀ : n₀ ≠ 0) (y : Fin n → ℝ)
    (σsq : ℝ) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    bnppMarginalPosteriorKernel y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
        (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ =
      (1 / 2 : ℝ) *
        singleNPPMarginalPosteriorKernel y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ := by
  let g : ℝ → ℝ := fun a₀ ↦ 2 * a₀ - 1
  have hbij : BijOn g (bnppAdmissibleDomain 1) (Ioo (0 : ℝ) 1) := by
    refine ⟨fun a₀ ha₀ ↦ ?_, fun a₁ _ a₂ _ h ↦ ?_, fun u hu ↦ ?_⟩
    · rw [bnppAdmissibleDomain_def, Nat.cast_one, mem_Ioo] at ha₀
      exact ⟨by linarith, by linarith⟩
    · dsimp [g] at h; linarith
    · refine ⟨(u + 1) / 2, ?_, by dsimp [g]; ring⟩
      rw [bnppAdmissibleDomain_def, Nat.cast_one, mem_Ioo]
      constructor <;> linarith [hu.1, hu.2]
  have hderiv : ∀ a₀ ∈ bnppAdmissibleDomain 1, HasDerivWithinAt g 2 (bnppAdmissibleDomain 1) a₀ :=
    fun a₀ _ ↦ by
      have h : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 a₀ := by
        simpa using ((hasDerivAt_id a₀).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      exact h.hasDerivWithinAt
  have hsingle_eq : ∀ a₀ ∈ bnppAdmissibleDomain 1,
      bnppJointPosteriorKernel y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
          (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ a₀ =
        |(2 : ℝ)| •
          ((1 / 2 : ℝ) *
            singleNPPJointPosteriorKernel y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ (g a₀)) :=
    fun a₀ ha₀ ↦ by
      have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
      have htr : (fun k : Fin 1 ↦
          multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2) k a₀) =
          fun _ ↦ g a₀ := by
        ext k
        fin_cases k
        exact multiBNPPDiscountTransform_fin_one_eq hn₀ hσ₀sq ha₀
      rw [bnppJointPosteriorKernel_def, htr, multiHistDiscountedLikelihood_fin_one,
        multiNPPNormalizingConst_fin_one, smul_eq_mul, abs_of_pos two_pos,
        singleNPPJointPosteriorKernel_def, singleNPPJointPriorKernel_def]
      have harg : (g a₀ + 1) / 2 = a₀ := by dsimp [g]; ring
      rw [harg]
      ring
  rw [bnppMarginalPosteriorKernel_def, singleNPPMarginalPosteriorKernel_def, ← hbij.image_eq,
    integral_image_eq_integral_abs_deriv_smul (measurableSet_bnppAdmissibleDomain 1) hderiv
      hbij.injOn (fun u ↦ singleNPPJointPosteriorKernel y σsq y₀ σ₀
        (fun x ↦ π_a₀ ((x + 1) / 2)) θ u),
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_bnppAdmissibleDomain 1) fun a₀ ha₀ ↦ ?_
  rw [hsingle_eq a₀ ha₀, smul_eq_mul]
  ring

/-- When $K = 1$, the normalized BNPP marginal posterior coincides identically with
`singleNPPMarginalPosterior` under the affine prior correspondence $u = 2 a_0 - 1$, and both
integrate to $1$ over $\theta \in \mathbb{R}$. -/
theorem bnppMarginalPosterior_fin_one_eq_single {n n₀ : ℕ} (hn : n ≠ 0) (hn₀ : n₀ ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) (y₀ : Fin n₀ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (π_a₀ : ℝ → ℝ) (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain 1))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain 1, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain 1, π_a₀ a₀) :
    (∀ θ : ℝ, bnppMarginalPosterior y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
        (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ =
      singleNPPMarginalPosterior y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ) ∧
    (∫ θ : ℝ, bnppMarginalPosterior y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
        (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ =
      1) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ = 1) := by
  have heq : ∀ θ : ℝ, bnppMarginalPosterior y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
        (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ =
      singleNPPMarginalPosterior y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ := fun θ ↦ by
    simp_rw [bnppMarginalPosterior_def,
      bnppMarginalPosteriorKernel_fin_one_eq_single hn₀ y σsq y₀ hσ₀ π_a₀,
      singleNPPMarginalPosterior_def, integral_const_mul]
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rw [mul_div_mul_left _ _ hhalf]
  have hbnpp : ∫ θ : ℝ, bnppMarginalPosterior y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
      (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ θ = 1 :=
    integral_bnppMarginalPosterior_eq_one hn Nat.one_pos y hσsq (fun _ ↦ hn₀) (fun _ ↦ y₀)
      (fun _ ↦ hσ₀) hπ_int hπ_nn hπ_pos
  have hsingle : ∫ θ : ℝ, singleNPPMarginalPosterior y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) θ =
      1 := by
    have hfun : singleNPPMarginalPosterior y σsq y₀ σ₀ (fun u ↦ π_a₀ ((u + 1) / 2)) =
        bnppMarginalPosterior y σsq (fun _ : Fin 1 ↦ y₀) (fun _ : Fin 1 ↦ σ₀)
          (multiBNPPDiscountTransform (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀ ^ 2)) π_a₀ :=
      funext fun θ ↦ (heq θ).symm
    rw [hfun, hbnpp]
  exact ⟨heq, hbnpp, hsingle⟩

/-- Exact $K = 1$ reduction of Theorem 2.2's induced BHM variance prior `multiInducedPriorV` to
Theorem 2.1's `singleInducedPriorV`, differing only by the positive constant factor
$(n_0 / \sigma_0^2)^{3/2} \exp(-\frac{n_0 \bar{y}_0^2}{2 \sigma_0^2})$. -/
theorem multiInducedPriorV_fin_one_eq {n₀ : ℕ} (hn₀ : n₀ ≠ 0) {σ₀sq : ℝ} (hσ₀sq : 0 < σ₀sq)
    (y₀Bar : ℝ) (π_a₀ : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    multiInducedPriorV (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
        (fun _ : Fin 1 ↦ y₀Bar) π_a₀ v =
      (((n₀ : ℝ) / σ₀sq) ^ (3 / 2 : ℝ) * rexp (-(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq))) *
        singleInducedPriorV n₀ σ₀sq (fun u ↦ π_a₀ ((u + 1) / 2)) v := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)
  have hr_pos : 0 < (n₀ : ℝ) / σ₀sq := div_pos hn₀_pos hσ₀sq
  have harg : (singleDiscountMap n₀ σ₀sq v + 1) / 2 =
      multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v := by
    have h := two_mul_multiDiscountMap_fin_one_sub_one n₀ hσ₀sq hv
    linarith
  have hN : multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0 =
      v / (1 + (n₀ : ℝ) * v / σ₀sq) := by
    rw [multiN_def]; field_simp; ring
  have hA : multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      (1 + 2 * v * (n₀ : ℝ) / σ₀sq) / (v * (1 + (n₀ : ℝ) * v / σ₀sq)) := by
    rw [multiA_def, Fin.sum_univ_one, Nat.cast_one, hN]
    have h1 : 1 + (n₀ : ℝ) * v / σ₀sq ≠ 0 := by positivity
    have h2 : v ≠ 0 := hv.ne'
    have h3 : σ₀sq ≠ 0 := hσ₀sq.ne'
    field_simp; ring
  have hC : multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      ((n₀ : ℝ) / σ₀sq) / (1 + (n₀ : ℝ) * v / σ₀sq) := by
    rw [multiC_def, Fin.sum_univ_one, hN]
    have h1 : 1 + (n₀ : ℝ) * v / σ₀sq ≠ 0 := by positivity
    have h2 : v ≠ 0 := hv.ne'
    have h3 : σ₀sq ≠ 0 := hσ₀sq.ne'
    field_simp
  have hfC : multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v *
      multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      ((n₀ : ℝ) / σ₀sq) * singleDiscountMap n₀ σ₀sq v := by
    rw [multiDiscountMap_fin_one_eq n₀ hσ₀sq hv, hC, singleDiscountMap_def]
    have h1 : 1 + (n₀ : ℝ) * v / σ₀sq ≠ 0 := by positivity
    have h2 : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 := by positivity
    field_simp; ring
  have hD : multiDiscountAbsDeriv (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v =
      ((n₀ : ℝ) / σ₀sq) * singleDiscountJacobianFactor n₀ σ₀sq v := by
    rw [multiDiscountAbsDeriv_def, singleDiscountJacobianFactor_def]
    simp only [Fin.sum_univ_one]
    have hden1 : (n₀ : ℝ) / σ₀sq + 1 / v ≠ 0 := by positivity
    have hden2 : 2 * v * (n₀ : ℝ) / σ₀sq + 1 ≠ 0 := by positivity
    have hv' : v ≠ 0 := hv.ne'
    have hσ₀' : σ₀sq ≠ 0 := hσ₀sq.ne'
    have hs1 : (1 : ℝ) + ((n₀ : ℝ) / σ₀sq) / ((n₀ : ℝ) / σ₀sq + 1 / v) =
        (1 + 2 * v * (n₀ : ℝ) / σ₀sq) / (1 + (n₀ : ℝ) * v / σ₀sq) := by field_simp; ring
    rw [hs1]
    simp only [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp; ring
  have hsqrt_rat :
      √(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v *
          multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) /
        (v ^ (-((1 : ℕ) + 1 : ℝ) / 2) * √(multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) *
          (√(multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v))⁻¹) =
      √((n₀ : ℝ) / σ₀sq) := by
    rw [hfC, hN, hA, Nat.cast_one, show -((1 : ℝ) + 1) / 2 = (-1 : ℝ) from by norm_num,
      Real.rpow_neg_one, Real.sqrt_mul hr_pos.le, singleDiscountMap_def]
    have h1 : 0 < 1 + (n₀ : ℝ) * v / σ₀sq := by positivity
    have h2 : 0 < 1 + 2 * v * (n₀ : ℝ) / σ₀sq := by positivity
    have hden : v⁻¹ * √(v / (1 + (n₀ : ℝ) * v / σ₀sq)) *
        (√((1 + 2 * v * (n₀ : ℝ) / σ₀sq) / (v * (1 + (n₀ : ℝ) * v / σ₀sq))))⁻¹ =
        (√(1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1))) := by
      rw [Real.sqrt_div hv.le, Real.sqrt_div h2.le, Real.sqrt_mul hv.le, Real.sqrt_div zero_le_one,
        Real.sqrt_one]
      have ha : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv
      have hb : √(1 + (n₀ : ℝ) * v / σ₀sq) ≠ 0 := Real.sqrt_ne_zero'.mpr h1
      have hc : √(1 + 2 * v * (n₀ : ℝ) / σ₀sq) ≠ 0 := Real.sqrt_ne_zero'.mpr h2
      rw [show 2 * v * (n₀ : ℝ) / σ₀sq + 1 = 1 + 2 * v * (n₀ : ℝ) / σ₀sq from by ring]
      field_simp
      exact Real.sq_sqrt hv.le
    rw [hden]
    have hs : √(1 / (2 * v * (n₀ : ℝ) / σ₀sq + 1)) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (one_div_pos.mpr (by linarith))
    field_simp
  have hexp_ratio :
      (-(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) /
          (2 * multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) *
          ((1 / v) * (multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0 *
            multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0)) ^ 2) -
        ((multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0 *
            multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) ^ 2 /
          (2 * v ^ 2 * multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) +
          (1 / 2) * (multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0 ^ 2 *
            multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0)) =
      -(n₀ : ℝ) * y₀Bar ^ 2 / (2 * σ₀sq) := by
    rw [multiDiscountMap_fin_one_eq n₀ hσ₀sq hv, hC, hN, hA, multiY_def]
    have h1 : 1 + (n₀ : ℝ) * v / σ₀sq ≠ 0 := by positivity
    have h2 : 1 + 2 * v * (n₀ : ℝ) / σ₀sq ≠ 0 := by positivity
    have h3 : v ≠ 0 := hv.ne'
    have h4 : σ₀sq ≠ 0 := hσ₀sq.ne'
    have h5 : (n₀ : ℝ) ≠ 0 := hn₀_pos.ne'
    field_simp; ring
  have hrpow3 : ((n₀ : ℝ) / σ₀sq) ^ (3 / 2 : ℝ) = √((n₀ : ℝ) / σ₀sq) * ((n₀ : ℝ) / σ₀sq) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 from by norm_num, Real.rpow_add hr_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [multiInducedPriorV_def, singleInducedPriorV_def, harg, multiQ_def, multiR_def,
    Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  rw [hD, hrpow3]
  have hR_ne : (v ^ (-((1 : ℕ) + 1 : ℝ) / 2) *
      √(multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) *
      (√(multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v))⁻¹) ≠ 0 := by
    have h1 := multiN_pos (n₀ := fun _ : Fin 1 ↦ n₀) hv (fun _ ↦ hσ₀sq) (0 : Fin 1)
    have h2 := multiA_pos (n₀ := fun _ : Fin 1 ↦ n₀) hv (fun _ ↦ hσ₀sq)
    have hr := Real.rpow_pos_of_pos hv (-((1 : ℕ) + 1 : ℝ) / 2)
    have ha := Real.sqrt_pos.mpr h1
    have hb := Real.sqrt_pos.mpr h2
    positivity
  calc (rexp (-(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) /
            (2 * multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) *
            ((1 / v) * (multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0 *
              multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0)) ^ 2) *
          √(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v *
            multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) *
          (((n₀ : ℝ) / σ₀sq) * singleDiscountJacobianFactor n₀ σ₀sq v) *
          π_a₀ (multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v)) /
        (v ^ (-((1 : ℕ) + 1 : ℝ) / 2) *
          √(multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) *
          (√(multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v))⁻¹ *
          rexp ((multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0 *
              multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) ^ 2 /
            (2 * v ^ 2 * multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v)) *
          rexp ((1 / 2) * (multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
            (fun _ ↦ y₀Bar) 0 ^ 2 *
            multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0)))
      = (√(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v *
            multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) /
          (v ^ (-((1 : ℕ) + 1 : ℝ) / 2) *
            √(multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) *
            (√(multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v))⁻¹)) *
          ((n₀ : ℝ) / σ₀sq) *
          rexp ((-(multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) /
              (2 * multiC (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) *
              ((1 / v) * (multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0 *
                multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0)) ^ 2) -
            ((multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) (fun _ ↦ y₀Bar) 0 *
                multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0) ^ 2 /
              (2 * v ^ 2 * multiA (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v) +
              (1 / 2) * (multiY (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq)
                (fun _ ↦ y₀Bar) 0 ^ 2 *
                multiN (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v 0))) *
          (singleDiscountJacobianFactor n₀ σ₀sq v *
            π_a₀ (multiDiscountMap (fun _ : Fin 1 ↦ n₀) (fun _ : Fin 1 ↦ σ₀sq) v)) := by
        rw [Real.exp_sub, Real.exp_add]; field_simp [hR_ne]
    _ = _ := by rw [hsqrt_rat, hexp_ratio]

/-! ### Section 3.2: Sample-Size Borrowing Monotonicity and Simulation Instantiations -/

/-- In the BNPP, `multiDatasetDiscount` depends on $(n_{0k}, \sigma_{0k}^2)$ only through the
variance-to-sample-size ratio $r_k = \sigma_{0k}^2 / n_{0k}$ (Section 3.2, line 280). -/
theorem multiDatasetDiscount_eq_ratio {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (v : ℝ) (k : Fin K) (a₀ : ℝ) (hn₀ : n₀ k ≠ 0) (hσ₀ : 0 < σ₀sq k) :
    multiDatasetDiscount n₀ σ₀sq v k a₀ =
      (1 + v / (σ₀sq k / (n₀ k : ℝ)))⁻¹ * a₀ := by
  have hn₀' : (n₀ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hσ₀' : σ₀sq k ≠ 0 := hσ₀.ne'
  rw [multiDatasetDiscount_def, multiCWeight_def]
  congr 2
  field_simp

/-- Two historical datasets with equal $\sigma_{0k}^2 / n_{0k}$ receive identical discounting
weights `multiDatasetDiscount`. -/
theorem multiDatasetDiscount_eq_of_ratio_eq {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (v a₀ : ℝ) {k₁ k₂ : Fin K} (hn₁ : n₀ k₁ ≠ 0) (hn₂ : n₀ k₂ ≠ 0)
    (hσ₁ : 0 < σ₀sq k₁) (hσ₂ : 0 < σ₀sq k₂)
    (hratio : σ₀sq k₁ / (n₀ k₁ : ℝ) = σ₀sq k₂ / (n₀ k₂ : ℝ)) :
    multiDatasetDiscount n₀ σ₀sq v k₁ a₀ = multiDatasetDiscount n₀ σ₀sq v k₂ a₀ := by
  rw [multiDatasetDiscount_eq_ratio v k₁ a₀ hn₁ hσ₁,
    multiDatasetDiscount_eq_ratio v k₂ a₀ hn₂ hσ₂, hratio]

/-- For $v > 0, a_0 > 0$, `multiDatasetDiscount` increases strictly with $\sigma_{0k}^2 / n_{0k}$
(Section 3.2, line 281). -/
theorem multiDatasetDiscount_strictMono_ratio {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    {v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) {k₁ k₂ : Fin K}
    (hn₁ : n₀ k₁ ≠ 0) (hn₂ : n₀ k₂ ≠ 0) (hσ₁ : 0 < σ₀sq k₁) (hσ₂ : 0 < σ₀sq k₂)
    (hlt : σ₀sq k₁ / (n₀ k₁ : ℝ) < σ₀sq k₂ / (n₀ k₂ : ℝ)) :
    multiDatasetDiscount n₀ σ₀sq v k₁ a₀ < multiDatasetDiscount n₀ σ₀sq v k₂ a₀ := by
  rw [multiDatasetDiscount_eq_ratio v k₁ a₀ hn₁ hσ₁,
    multiDatasetDiscount_eq_ratio v k₂ a₀ hn₂ hσ₂]
  have hr₁ : 0 < σ₀sq k₁ / (n₀ k₁ : ℝ) :=
    div_pos hσ₁ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₁))
  have hr₂ : 0 < σ₀sq k₂ / (n₀ k₂ : ℝ) :=
    div_pos hσ₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₂))
  have hdiv : v / (σ₀sq k₂ / (n₀ k₂ : ℝ)) < v / (σ₀sq k₁ / (n₀ k₁ : ℝ)) :=
    div_lt_div_of_pos_left hv hr₁ hlt
  have hadd : 1 + v / (σ₀sq k₂ / (n₀ k₂ : ℝ)) < 1 + v / (σ₀sq k₁ / (n₀ k₁ : ℝ)) := by linarith
  have hpos₂ : 0 < 1 + v / (σ₀sq k₂ / (n₀ k₂ : ℝ)) := by positivity
  exact mul_lt_mul_of_pos_right (inv_strictAnti₀ hpos₂ hadd) ha₀

/-- Given equal variances, a larger historical dataset ($n_{0k_2} > n_{0k_1}$) receives a strictly
smaller `multiDatasetDiscount` weight. -/
theorem multiDatasetDiscount_strictAnti_sampleSize {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    {v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) {k₁ k₂ : Fin K}
    (hn₁ : n₀ k₁ ≠ 0) (hσ₁ : 0 < σ₀sq k₁) (hσ_eq : σ₀sq k₁ = σ₀sq k₂)
    (hn_lt : n₀ k₁ < n₀ k₂) :
    multiDatasetDiscount n₀ σ₀sq v k₂ a₀ < multiDatasetDiscount n₀ σ₀sq v k₁ a₀ := by
  have hn₂ : n₀ k₂ ≠ 0 := (Nat.pos_of_ne_zero hn₁ |>.trans hn_lt).ne'
  have hσ₂ : 0 < σ₀sq k₂ := hσ_eq ▸ hσ₁
  refine multiDatasetDiscount_strictMono_ratio hv ha₀ hn₂ hn₁ hσ₂ hσ₁ ?_
  rw [← hσ_eq]
  exact div_lt_div_of_pos_left hσ₁ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₁))
    (Nat.cast_lt.mpr hn_lt)

/-- Ratio formulation of `multiBNPPDiscountTransform n₀ σ₀sq k a₀` on `bnppAdmissibleDomain K`. -/
theorem multiBNPPDiscountTransform_eq_ratio {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (k : Fin K) (a₀ : ℝ) (hn₀ : n₀ k ≠ 0) (hσ₀ : 0 < σ₀sq k) :
    multiBNPPDiscountTransform n₀ σ₀sq k a₀ =
      (1 + multiDiscountMapInv n₀ σ₀sq a₀ / (σ₀sq k / (n₀ k : ℝ)))⁻¹ * a₀ := by
  rw [multiBNPPDiscountTransform_def, ← multiDatasetDiscount_def]
  exact multiDatasetDiscount_eq_ratio _ k a₀ hn₀ hσ₀

/-- Two datasets with equal $\sigma_{0k}^2 / n_{0k}$ receive identical BNPP weights
$h_{k_1}(a_0) = h_{k_2}(a_0)$ for every $a_0 \in \mathrm{bnppAdmissibleDomain}\ K$
(Section 3.2, line 280). -/
theorem multiBNPPDiscountTransform_eq_of_ratio_eq {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (a₀ : ℝ) {k₁ k₂ : Fin K} (hn₁ : n₀ k₁ ≠ 0) (hn₂ : n₀ k₂ ≠ 0)
    (hσ₁ : 0 < σ₀sq k₁) (hσ₂ : 0 < σ₀sq k₂)
    (hratio : σ₀sq k₁ / (n₀ k₁ : ℝ) = σ₀sq k₂ / (n₀ k₂ : ℝ)) :
    multiBNPPDiscountTransform n₀ σ₀sq k₁ a₀ = multiBNPPDiscountTransform n₀ σ₀sq k₂ a₀ := by
  rw [multiBNPPDiscountTransform_def, ← multiDatasetDiscount_def,
    multiBNPPDiscountTransform_def, ← multiDatasetDiscount_def]
  exact multiDatasetDiscount_eq_of_ratio_eq _ a₀ hn₁ hn₂ hσ₁ hσ₂ hratio

/-- For every admissible $a_0 \in \mathrm{bnppAdmissibleDomain}\ K$, `multiBNPPDiscountTransform` is
strictly increasing in $\sigma_{0k}^2 / n_{0k}$ (Section 3.2, line 281). -/
theorem multiBNPPDiscountTransform_strictMono_ratio {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain K) {k₁ k₂ : Fin K}
    (hlt : σ₀sq k₁ / (n₀ k₁ : ℝ) < σ₀sq k₂ / (n₀ k₂ : ℝ)) :
    multiBNPPDiscountTransform n₀ σ₀sq k₁ a₀ < multiBNPPDiscountTransform n₀ σ₀sq k₂ a₀ := by
  have hv : 0 < multiDiscountMapInv n₀ σ₀sq a₀ := multiDiscountMapInv_pos hK hn₀ hσ₀ ha₀
  have ha₀_pos : 0 < a₀ := (bnppAdmissibleDomain_subset_Ioo K ha₀).1
  rw [multiBNPPDiscountTransform_def, ← multiDatasetDiscount_def,
    multiBNPPDiscountTransform_def, ← multiDatasetDiscount_def]
  exact multiDatasetDiscount_strictMono_ratio hv ha₀_pos (hn₀ k₁) (hn₀ k₂) (hσ₀ k₁) (hσ₀ k₂) hlt

/-- For every admissible $a_0 \in \mathrm{bnppAdmissibleDomain}\ K$, given equal historical
variances, a historical dataset with larger sample size $n_{0 k_2} > n_{0 k_1}$ receives a strictly
smaller BNPP discounting weight $h_{k_2}(a_0) < h_{k_1}(a_0)$ (Section 3.2, lines 281–283). -/
theorem multiBNPPDiscountTransform_strictAnti_sampleSize {K : ℕ} {n₀ : Fin K → ℕ}
    {σ₀sq : Fin K → ℝ} (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain K) {k₁ k₂ : Fin K}
    (hσ_eq : σ₀sq k₁ = σ₀sq k₂) (hn_lt : n₀ k₁ < n₀ k₂) :
    multiBNPPDiscountTransform n₀ σ₀sq k₂ a₀ < multiBNPPDiscountTransform n₀ σ₀sq k₁ a₀ := by
  refine multiBNPPDiscountTransform_strictMono_ratio hK hn₀ hσ₀ ha₀ ?_
  rw [← hσ_eq]
  exact div_lt_div_of_pos_left (hσ₀ k₁) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₁)))
    (Nat.cast_lt.mpr hn_lt)

/-- Strict antitonicity of the effective discounting weight $v \mapsto c_k(v) f(v)$ on
$v \in (0, \infty)$. -/
theorem strictAntiOn_multiEffectiveDiscount {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    StrictAntiOn (fun v ↦ multiEffectiveDiscount n₀ σ₀sq v k) (Ioi (0 : ℝ)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hfv : multiDiscountMap n₀ σ₀sq v₂ < multiDiscountMap n₀ σ₀sq v₁ :=
    strictAntiOn_multiDiscountMap hK hn₀ hσ₀ hv₁ hv₂ hlt
  have hf₂_pos : 0 < multiDiscountMap n₀ σ₀sq v₂ := multiDiscountMap_pos hv₂ hσ₀
  have hcw : multiCWeight n₀ σ₀sq v₂ k < multiCWeight n₀ σ₀sq v₁ k := by
    rw [multiCWeight_def, multiCWeight_def]
    have hn_pos : 0 < (n₀ k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))
    have h1 : 0 < 1 + (n₀ k : ℝ) * v₁ / σ₀sq k :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv₁.le) (hσ₀ k).le)
    have h2 : 1 + (n₀ k : ℝ) * v₁ / σ₀sq k < 1 + (n₀ k : ℝ) * v₂ / σ₀sq k := by
      have hσ := hσ₀ k
      gcongr
    exact inv_strictAnti₀ h1 h2
  have hcw₂_pos : 0 < multiCWeight n₀ σ₀sq v₂ k := multiCWeight_pos hv₂ hσ₀ k
  have hf₁_pos : 0 < multiDiscountMap n₀ σ₀sq v₁ := multiDiscountMap_pos hv₁ hσ₀
  dsimp only
  rw [multiEffectiveDiscount_def, multiEffectiveDiscount_def]
  exact mul_lt_mul'' hcw hfv hcw₂_pos.le hf₂_pos.le

/-- Strict monotonicity of $a_0 \mapsto h_k(a_0)$ on `bnppAdmissibleDomain K`. -/
theorem strictMonoOn_multiBNPPDiscountTransform {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    StrictMonoOn (multiBNPPDiscountTransform n₀ σ₀sq k) (bnppAdmissibleDomain K) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hv₁ : 0 < multiDiscountMapInv n₀ σ₀sq a₁ := multiDiscountMapInv_pos hK hn₀ hσ₀ ha₁
  have hv₂ : 0 < multiDiscountMapInv n₀ σ₀sq a₂ := multiDiscountMapInv_pos hK hn₀ hσ₀ ha₂
  have hv_lt : multiDiscountMapInv n₀ σ₀sq a₂ < multiDiscountMapInv n₀ σ₀sq a₁ :=
    strictAntiOn_multiDiscountMapInv hK hn₀ hσ₀ ha₁ ha₂ hlt
  have heff := strictAntiOn_multiEffectiveDiscount hK hn₀ hσ₀ k hv₂ hv₁ hv_lt
  dsimp only at heff
  rw [multiBNPPDiscountTransform_def, multiBNPPDiscountTransform_def]
  conv_lhs => arg 2; rw [← multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₁]
  conv_rhs => arg 2; rw [← multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₂]
  rw [← multiEffectiveDiscount_def, ← multiEffectiveDiscount_def]
  exact heff

/-- Historical sample sizes $n_0 = (40, 80)$ in Section 3.2 (Figures 3, 4, and 8). -/
def simSection32N0 : Fin 2 → ℕ := ![40, 80]

/-- Historical variances $\sigma_0^2 = (1, 1)$ in Section 3.2 (Figures 3, 4, and 8). -/
def simSection32Sigma0Sq : Fin 2 → ℝ := ![1, 1]

/-- Historical standard deviations $\sigma_0 = (1, 1)$ in Section 3.2. -/
def simSection32Sigma0 : Fin 2 → ℝ := ![1, 1]

/-- Concrete balanced alternating sample vector of length $m$ centered at $\mu$. -/
def altMeanVec (m : ℕ) (μ : ℝ) : Fin m → ℝ :=
  fun i ↦ μ + if i.val % 2 = 0 then 1 else -1

private lemma sum_altMeanVec_two_mul (q : ℕ) (μ : ℝ) :
    ∑ i : Fin (2 * q), altMeanVec (2 * q) μ i = (2 * q : ℝ) * μ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q) + 2 from rfl, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsub : (∑ x : Fin (2 * q), altMeanVec (2 * q + 2) μ x.castSucc.castSucc) =
        ∑ x : Fin (2 * q), altMeanVec (2 * q) μ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [altMeanVec]
    have h1 : altMeanVec (2 * q + 2) μ (Fin.last (2 * q)).castSucc = μ + 1 := by
      simp [altMeanVec, Fin.last]
    have h2 : altMeanVec (2 * q + 2) μ (Fin.last (2 * q + 1)) = μ - 1 := by
      simp [altMeanVec, Fin.last, Nat.add_mod]
      ring
    rw [hsub, ih, h1, h2]
    push_cast
    ring

/-- Exact sample mean $\bar{y} = \mu$ for `altMeanVec (2 * q) μ` whenever $q \ne 0$. -/
lemma sampleMean_altMeanVec_two_mul {q : ℕ} (hq : q ≠ 0) (μ : ℝ) :
    sampleMean (altMeanVec (2 * q) μ) = μ := by
  rw [sampleMean_apply, sum_altMeanVec_two_mul q μ]
  have hne : (Fintype.card (Fin (2 * q)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) hq)
  rw [Fintype.card_fin]
  push_cast
  field_simp

/-- Concrete Section 3.2 borrowing inequality and posterior normalization theorem covering the
six Figure 3, 4, and 8 configurations ($\bar{y} = 0$, $n = 30$, $n_0 = (40, 80)$,
$\sigma^2 = \sigma_{01}^2 = \sigma_{02}^2 = 1$, uniform priors on $a_0$):
1. For all $a_0 \in (\frac{1}{3}, 1)$, dataset 1 ($n_{01} = 40$) receives strictly larger BNPP
   weight than dataset 2 ($n_{02} = 80$).
2. For arbitrary data $(y, y_0)$ (instantiated on concrete non-constant arrays with $\bar{y} = 0$
   and $\bar{y}_0 \in \{(0, 0), (1, 1), (0, 1), (1, 0), (1/2, 1), (-1/2, 1)\}$), the BNPP with
   uniform prior and its induced BHM have identical normalized marginal posteriors integrating to
   $1$, and the iNPP marginal posterior with independent $\mathrm{Beta}(1, 1)$ priors integrates
   to $1$. -/
theorem simSection32_borrowing_and_posterior
    (y : Fin 30 → ℝ) (y₀ : (k : Fin 2) → Fin (simSection32N0 k) → ℝ) :
    (∀ a₀ ∈ bnppAdmissibleDomain 2,
      multiBNPPDiscountTransform simSection32N0 simSection32Sigma0Sq 1 a₀ <
        multiBNPPDiscountTransform simSection32N0 simSection32Sigma0Sq 0 a₀) ∧
    (let π_a₀ : ℝ → ℝ := fun _ ↦ (3 / 2 : ℝ)
     let π_v : ℝ → ℝ :=
       multiInducedPriorV simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2)
         (fun k ↦ sampleMean (y₀ k)) π_a₀
     (∀ θ : ℝ,
       bnppMarginalPosterior y 1 y₀ simSection32Sigma0
           (multiBNPPDiscountTransform simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2))
           π_a₀ θ =
         multiBHMMarginalPosterior 30 1 (sampleMean y) simSection32N0
           (fun k ↦ simSection32Sigma0 k ^ 2) (fun k ↦ sampleMean (y₀ k)) π_v θ) ∧
     (∫ θ : ℝ,
       bnppMarginalPosterior y 1 y₀ simSection32Sigma0
         (multiBNPPDiscountTransform simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2))
         π_a₀ θ = 1) ∧
     (∫ θ : ℝ,
       multiBHMMarginalPosterior 30 1 (sampleMean y) simSection32N0
         (fun k ↦ simSection32Sigma0 k ^ 2) (fun k ↦ sampleMean (y₀ k)) π_v θ = 1) ∧
     (∫ θ : ℝ,
       iNPPMarginalPosterior y 1 y₀ simSection32Sigma0
         (fun _ ↦ ProbabilityTheory.betaPDFReal 1 1) θ = 1)) ∧
    (sampleMean (altMeanVec 30 0) = 0 ∧
      ∀ μ₁ μ₂ : ℝ,
        let y₀_sim : (k : Fin 2) → Fin (simSection32N0 k) → ℝ :=
          fun k ↦ altMeanVec (simSection32N0 k) (![μ₁, μ₂] k)
        sampleMean (y₀_sim 0) = μ₁ ∧ sampleMean (y₀_sim 1) = μ₂) := by
  have hn₀ : ∀ k : Fin 2, simSection32N0 k ≠ 0 := fun k ↦ by fin_cases k <;> decide
  have hσ₀ : ∀ k : Fin 2, 0 < simSection32Sigma0 k := fun k ↦ by
    fin_cases k <;> norm_num [simSection32Sigma0]
  have hσ₀sq : ∀ k : Fin 2, 0 < simSection32Sigma0Sq k := fun k ↦ by
    fin_cases k <;> norm_num [simSection32Sigma0Sq]
  refine ⟨fun a₀ ha₀ ↦ ?_, ?_, ?_⟩
  · exact multiBNPPDiscountTransform_strictAnti_sampleSize (by decide) hn₀ hσ₀sq ha₀
      (by norm_num [simSection32Sigma0Sq]) (by decide)
  · intro π_a₀ π_v
    have hsq : (fun k : Fin 2 ↦ simSection32Sigma0 k ^ 2) = simSection32Sigma0Sq := by
      ext k; fin_cases k <;> norm_num [simSection32Sigma0, simSection32Sigma0Sq]
    have hprior : ∀ v ∈ Ioi (0 : ℝ),
        multiQ simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2)
            (fun k ↦ sampleMean (y₀ k)) v
            (multiDiscountMap simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2) v) *
          multiDiscountAbsDeriv simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2) v *
          π_a₀ (multiDiscountMap simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2) v) =
        multiR simSection32N0 (fun k ↦ simSection32Sigma0 k ^ 2)
          (fun k ↦ sampleMean (y₀ k)) v * π_v v := fun v hv ↦ by
      refine multiInducedPriorV_spec (fun k ↦ sampleMean (y₀ k)) ?_ π_a₀ hv
      intro k; exact congrFun hsq k ▸ hσ₀sq k
    have hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain 2) := by
      rw [bnppAdmissibleDomain_def]
      exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain 2, 0 ≤ π_a₀ a₀ := fun _ _ ↦ by norm_num [π_a₀]
    have hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain 2, π_a₀ a₀ := by
      rw [bnppAdmissibleDomain_def, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le
        (by norm_num)]
      norm_num [π_a₀]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (bnppMarginalPosterior_eq_multiBHMMarginalPosterior (by decide) y one_pos hn₀
        (by decide) y₀ hσ₀ π_a₀ π_v hπ_int hπ_nn hπ_pos hprior).1
    · exact integral_bnppMarginalPosterior_eq_one (by decide) (by decide) y one_pos hn₀ y₀ hσ₀
        hπ_int hπ_nn hπ_pos
    · exact integral_multiBHMMarginalPosterior_eq_one (by decide) y one_pos hn₀ (by decide) y₀
        hσ₀ hπ_int hπ_nn hπ_pos hprior
    · refine integral_iNPPMarginalPosterior_eq_one (by decide) (by decide) y one_pos hn₀ y₀ hσ₀
        (fun _ ↦ integrableOn_betaPDFReal_Ioo one_pos one_pos)
        (fun _ a₀ _ ↦ TauCeti.Probability.betaPDFReal_nonneg one_pos one_pos a₀)
        fun _ ↦ ?_
      rw [integral_betaPDFReal_Ioo_eq_one one_pos one_pos]
      exact one_pos
  · refine ⟨sampleMean_altMeanVec_two_mul (q := 15) (by decide) 0, fun μ₁ μ₂ ↦ ?_⟩
    dsimp only
    exact ⟨sampleMean_altMeanVec_two_mul (q := 20) (by decide) μ₁,
      sampleMean_altMeanVec_two_mul (q := 40) (by decide) μ₂⟩

/-! ### Section 4: Pediatric Lupus Trial Log-Odds-Ratio Normal Approximation -/

/-- Logit transform $\mathrm{logit}(p) = \log(\frac{p}{1 - p})$ of a response probability
$p \in (0, 1)$ (Section 4, line 343). -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

lemma logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := by rfl

/-- Inverse identity `Real.sigmoid (logit p) = p` for $p \in (0, 1)$
(`TauCeti.Analysis.SpecialFunctions.Sigmoid`). -/
@[simp]
theorem sigmoid_logit {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (logit p) = p :=
  Real.sigmoid_log_div_one_sub hp.1 hp.2

/-- Left-inverse identity `logit (Real.sigmoid x) = x` for all $x \in \mathbb{R}$. -/
@[simp]
theorem logit_sigmoid (x : ℝ) : logit (Real.sigmoid x) = x :=
  Real.log_sigmoid_div_one_sub x

/-- Order equivalence `logit p ≤ y ↔ p ≤ Real.sigmoid y` for $p \in (0, 1)$. -/
theorem logit_le_iff {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    logit p ≤ y ↔ p ≤ Real.sigmoid y :=
  Real.log_div_one_sub_le_iff hp.1 hp.2

/-- Measurability of `logit` on $\mathbb{R}$. -/
theorem measurable_logit : Measurable logit := by
  have hfun : logit = fun u : ℝ ↦ 0 + 1 * Real.log (u / (1 - u)) := by
    ext u; rw [logit_def, one_mul, zero_add]
  rw [hfun]
  exact Real.measurable_logit_affine 0 1

/-- Log odds ratio $\hat{\theta} = \log(\frac{\hat{p}_t}{1 - \hat{p}_t}) -
\log(\frac{\hat{p}_c}{1 - \hat{p}_c})$ comparing treatment response probability $p_t$ and control
response probability $p_c$ (Section 4, line 343). -/
noncomputable def logOddsRatio (p_t p_c : ℝ) : ℝ :=
  logit p_t - logit p_c

lemma logOddsRatio_def (p_t p_c : ℝ) : logOddsRatio p_t p_c = logit p_t - logit p_c := by rfl

@[simp]
lemma logOddsRatio_self (p : ℝ) : logOddsRatio p p = 0 := sub_self _

lemma logOddsRatio_skew (p_t p_c : ℝ) : logOddsRatio p_c p_t = -logOddsRatio p_t p_c := by
  rw [logOddsRatio_def, logOddsRatio_def, neg_sub]

/-- Asymptotic variance $\mathrm{Var}(\hat{\theta}) = \frac{1}{n_t p_t} + \frac{1}{n_t(1 - p_t)} +
\frac{1}{n_c p_c} + \frac{1}{n_c(1 - p_c)}$ of the log odds ratio estimator (Section 4,
line 343). -/
noncomputable def logOddsRatioAsympVar (n_t n_c : ℕ) (p_t p_c : ℝ) : ℝ :=
  1 / ((n_t : ℝ) * p_t) + 1 / ((n_t : ℝ) * (1 - p_t)) +
    1 / ((n_c : ℝ) * p_c) + 1 / ((n_c : ℝ) * (1 - p_c))

lemma logOddsRatioAsympVar_def (n_t n_c : ℕ) (p_t p_c : ℝ) :
    logOddsRatioAsympVar n_t n_c p_t p_c =
      1 / ((n_t : ℝ) * p_t) + 1 / ((n_t : ℝ) * (1 - p_t)) +
        1 / ((n_c : ℝ) * p_c) + 1 / ((n_c : ℝ) * (1 - p_c)) := by rfl

/-- Combined-denominator identity $\mathrm{Var}(\hat{\theta}) =
\frac{1}{n_t p_t (1 - p_t)} + \frac{1}{n_c p_c (1 - p_c)}$ for $p_t, p_c \in (0, 1)$ and
$n_t, n_c \ne 0$. -/
theorem logOddsRatioAsympVar_eq_inv_mul {n_t n_c : ℕ} (hnt : n_t ≠ 0) (hnc : n_c ≠ 0)
    {p_t p_c : ℝ} (hpt : p_t ∈ Ioo (0 : ℝ) 1) (hpc : p_c ∈ Ioo (0 : ℝ) 1) :
    logOddsRatioAsympVar n_t n_c p_t p_c =
      1 / ((n_t : ℝ) * p_t * (1 - p_t)) + 1 / ((n_c : ℝ) * p_c * (1 - p_c)) := by
  have hnt' : (n_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnt
  have hnc' : (n_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  have hpt0 : p_t ≠ 0 := hpt.1.ne'
  have hpt1 : 1 - p_t ≠ 0 := (sub_pos.mpr hpt.2).ne'
  have hpc0 : p_c ≠ 0 := hpc.1.ne'
  have hpc1 : 1 - p_c ≠ 0 := (sub_pos.mpr hpc.2).ne'
  rw [logOddsRatioAsympVar_def]
  field_simp
  ring

/-- Strict positivity of $\mathrm{Var}(\hat{\theta})$ for non-empty arms and
$p_t, p_c \in (0, 1)$. -/
theorem logOddsRatioAsympVar_pos {n_t n_c : ℕ} (hnt : n_t ≠ 0) (hnc : n_c ≠ 0)
    {p_t p_c : ℝ} (hpt : p_t ∈ Ioo (0 : ℝ) 1) (hpc : p_c ∈ Ioo (0 : ℝ) 1) :
    0 < logOddsRatioAsympVar n_t n_c p_t p_c := by
  have hnt' : 0 < (n_t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnt)
  have hnc' : 0 < (n_c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnc)
  have hpt0 : 0 < p_t := hpt.1
  have hpt1 : 0 < 1 - p_t := sub_pos.mpr hpt.2
  have hpc0 : 0 < p_c := hpc.1
  have hpc1 : 0 < 1 - p_c := sub_pos.mpr hpc.2
  rw [logOddsRatioAsympVar_def]
  positivity

/-- Sample size $n = 92$ of the PLUTO pediatric lupus trial (Section 4, line 339). -/
def pediatricLupusCurrentSampleSize : ℕ := 92

/-- Sample sizes of the two historical adult SLE trials BLISS-52 ($n_{01} = 548$) and BLISS-76
($n_{02} = 577$) from Section 4 (line 339). -/
def pediatricLupusAdultSampleSizes : Fin 2 → ℕ := ![548, 577]

/-- Under equal historical variances, `multiDatasetDiscount` assigns strictly larger borrowing
weight to BLISS-52 ($n_{01} = 548$) than to BLISS-76 ($n_{02} = 577$). -/
theorem pediatricLupus_bliss52_weight_gt_bliss76 {σ₀sq : ℝ} (hσ₀ : 0 < σ₀sq)
    {v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) :
    multiDatasetDiscount pediatricLupusAdultSampleSizes (fun _ ↦ σ₀sq) v 1 a₀ <
      multiDatasetDiscount pediatricLupusAdultSampleSizes (fun _ ↦ σ₀sq) v 0 a₀ :=
  multiDatasetDiscount_strictAnti_sampleSize hv ha₀ (by decide) hσ₀ rfl (by decide)

/-- Under equal historical variances, the BNPP weight $h_k(a_0)$ (`multiBNPPDiscountTransform`)
assigns strictly greater borrowing weight to BLISS-52 ($n_{01} = 548$) than to BLISS-76
($n_{02} = 577$) for every $a_0 \in \mathrm{bnppAdmissibleDomain}\ 2 = (\frac{1}{3}, 1)$
(Section 4, line 352). -/
theorem pediatricLupus_bliss52_bnpp_weight_gt_bliss76 {σ₀sq : ℝ} (hσ₀ : 0 < σ₀sq) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain 2) :
    multiBNPPDiscountTransform pediatricLupusAdultSampleSizes (fun _ ↦ σ₀sq) 1 a₀ <
      multiBNPPDiscountTransform pediatricLupusAdultSampleSizes (fun _ ↦ σ₀sq) 0 a₀ :=
  multiBNPPDiscountTransform_strictAnti_sampleSize (by decide)
    (fun k ↦ by fin_cases k <;> decide) (fun _ ↦ hσ₀) ha₀ rfl (by decide)

/-- Section 4 normal approximation (line 344): representing the current PLUTO study and the two
historical adult studies (BLISS-52 and BLISS-76) by sample-size-one normal likelihoods with
mean $\hat{\theta}$ and known variance $\mathrm{Var}(\hat{\theta})$, Theorem 2.2 yields exact
equality between the genuine normalized BNPP and BHM marginal posteriors for $\theta$, together
with unit probability normalization ($\int_{\mathbb{R}} = 1$). -/
theorem pediatricLupusNormalApprox_BNPP_BHM_eq
    (θHat : ℝ) {varHat : ℝ} (hvar : 0 < varHat)
    (θHat₀ : Fin 2 → ℝ) {varHat₀ : Fin 2 → ℝ} (hvar₀ : ∀ k, 0 < varHat₀ k)
    (π_a₀ : ℝ → ℝ) (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain 2))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain 2, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain 2, π_a₀ a₀) :
    let y : Fin 1 → ℝ := fun _ ↦ θHat
    let n₀ : Fin 2 → ℕ := fun _ ↦ 1
    let y₀ : (k : Fin 2) → Fin (n₀ k) → ℝ := fun k _ ↦ θHat₀ k
    let σ₀ : Fin 2 → ℝ := fun k ↦ √(varHat₀ k)
    let σ₀sq : Fin 2 → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin 2 → ℝ := fun k ↦ sampleMean (y₀ k)
    let π_v : ℝ → ℝ := multiInducedPriorV n₀ σ₀sq y₀Bar π_a₀
    (∀ θ : ℝ,
      bnppMarginalPosterior y varHat y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        multiBHMMarginalPosterior 1 varHat (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ,
      bnppMarginalPosterior y varHat y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1) ∧
    (∫ θ : ℝ,
      multiBHMMarginalPosterior 1 varHat (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1) := by
  intro y n₀ y₀ σ₀ σ₀sq y₀Bar π_v
  have hσ₀ : ∀ k, 0 < σ₀ k := fun k ↦ Real.sqrt_pos.mpr (hvar₀ k)
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hprior : ∀ v ∈ Ioi (0 : ℝ),
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v :=
    fun v hv ↦ multiInducedPriorV_spec y₀Bar hσ₀sq π_a₀ hv
  exact bnppMarginalPosterior_eq_multiBHMMarginalPosterior (by decide) y hvar (fun _ ↦ by decide)
    (by decide) y₀ hσ₀ π_a₀ π_v hπ_int hπ_nn hπ_pos hprior

/-- End-to-end Section 4 log-odds-ratio normal approximation instantiated directly from arm sample
counts $(n_t, n_c)$, response probabilities $(p_t, p_c) \in (0, 1)$, and the uniform prior on
$a_0 \in \mathrm{bnppAdmissibleDomain}\ 2 = (\frac{1}{3}, 1)$: proves BNPP = BHM marginal
posterior equality as well as $\int_{\mathbb{R}} = 1$ for BNPP, BHM, and iNPP. -/
theorem pediatricLupusNormalApprox_uniform_logOdds
    {n_t n_c : ℕ} (hnt : n_t ≠ 0) (hnc : n_c ≠ 0) {p_t p_c : ℝ}
    (hpt : p_t ∈ Ioo (0 : ℝ) 1) (hpc : p_c ∈ Ioo (0 : ℝ) 1)
    {n₀t n₀c : Fin 2 → ℕ} (hn₀t : ∀ k, n₀t k ≠ 0) (hn₀c : ∀ k, n₀c k ≠ 0)
    {p₀t p₀c : Fin 2 → ℝ} (hp₀t : ∀ k, p₀t k ∈ Ioo (0 : ℝ) 1)
    (hp₀c : ∀ k, p₀c k ∈ Ioo (0 : ℝ) 1) :
    let θHat : ℝ := logOddsRatio p_t p_c
    let varHat : ℝ := logOddsRatioAsympVar n_t n_c p_t p_c
    let θHat₀ : Fin 2 → ℝ := fun k ↦ logOddsRatio (p₀t k) (p₀c k)
    let varHat₀ : Fin 2 → ℝ := fun k ↦ logOddsRatioAsympVar (n₀t k) (n₀c k) (p₀t k) (p₀c k)
    let y : Fin 1 → ℝ := fun _ ↦ θHat
    let n₀ : Fin 2 → ℕ := fun _ ↦ 1
    let y₀ : (k : Fin 2) → Fin (n₀ k) → ℝ := fun k _ ↦ θHat₀ k
    let σ₀ : Fin 2 → ℝ := fun k ↦ √(varHat₀ k)
    let σ₀sq : Fin 2 → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin 2 → ℝ := fun k ↦ sampleMean (y₀ k)
    let π_a₀ : ℝ → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let π_v : ℝ → ℝ := multiInducedPriorV n₀ σ₀sq y₀Bar π_a₀
    (∀ θ : ℝ,
      bnppMarginalPosterior y varHat y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        multiBHMMarginalPosterior 1 varHat (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ,
      bnppMarginalPosterior y varHat y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1) ∧
    (∫ θ : ℝ,
      multiBHMMarginalPosterior 1 varHat (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1) ∧
    (∫ θ : ℝ,
      iNPPMarginalPosterior y varHat y₀ σ₀ (fun _ ↦ ProbabilityTheory.betaPDFReal 1 1) θ = 1) := by
  intro θHat varHat θHat₀ varHat₀ y n₀ y₀ σ₀ σ₀sq y₀Bar π_a₀ π_v
  have hvar : 0 < varHat := logOddsRatioAsympVar_pos hnt hnc hpt hpc
  have hvar₀ : ∀ k, 0 < varHat₀ k := fun k ↦
    logOddsRatioAsympVar_pos (hn₀t k) (hn₀c k) (hp₀t k) (hp₀c k)
  have hσ₀ : ∀ k, 0 < σ₀ k := fun k ↦ Real.sqrt_pos.mpr (hvar₀ k)
  have hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain 2) := by
    rw [bnppAdmissibleDomain_def]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain 2, 0 ≤ π_a₀ a₀ := fun _ _ ↦ by norm_num [π_a₀]
  have hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain 2, π_a₀ a₀ := by
    rw [bnppAdmissibleDomain_def, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le
      (by norm_num)]
    norm_num [π_a₀]
  have hmain := pediatricLupusNormalApprox_BNPP_BHM_eq θHat hvar θHat₀ hvar₀ π_a₀
    hπ_int hπ_nn hπ_pos
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  refine integral_iNPPMarginalPosterior_eq_one (by decide) (by decide) y hvar
    (fun _ ↦ by decide) y₀ hσ₀
    (fun _ ↦ integrableOn_betaPDFReal_Ioo one_pos one_pos)
    (fun _ a₀ _ ↦ TauCeti.Probability.betaPDFReal_nonneg one_pos one_pos a₀)
    fun _ ↦ ?_
  rw [integral_betaPDFReal_Ioo_eq_one one_pos one_pos]
  exact one_pos

/-! ### Appendix B, Figure 6 (`\label{test_multiple}`): Three-Dataset Benchmark -/

/-- Historical sample sizes $n_0 = (20, 30, 50)$ for the three historical datasets in Figure 6
(`\label{test_multiple}`, line 698). -/
def fig6N0 : Fin 3 → ℕ := ![20, 30, 50]

/-- Historical variances $\sigma_0^2 = (1/2, 1, 3/2)$ for the three historical datasets in Figure 6
(`\label{test_multiple}`, line 698). -/
noncomputable def fig6Sigma0Sq : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]

/-- Historical standard deviations $\sigma_0 = (\sqrt{1/2}, 1, \sqrt{3/2})$ for Figure 6. -/
noncomputable def fig6Sigma0 : Fin 3 → ℝ := fun k ↦ √(fig6Sigma0Sq k)

/-- Historical sample means $\bar{y}_0 = (1, 2, 3)$ for the three historical datasets in Figure 6
(`\label{test_multiple}`, line 698). -/
def fig6Y0Bar : Fin 3 → ℝ := ![1, 2, 3]

/-- Concrete non-constant current sample vector of length $n = 30$ with $\bar{y} = 3/2$ for
Figure 6 (`\label{test_multiple}`). -/
noncomputable def fig6Y : Fin 30 → ℝ := altMeanVec 30 (3 / 2)

/-- Concrete non-constant historical sample vectors of lengths $n_0 = (20, 30, 50)$ with sample
means $\bar{y}_0 = (1, 2, 3)$ for Figure 6 (`\label{test_multiple}`). -/
def fig6Y0 : (k : Fin 3) → Fin (fig6N0 k) → ℝ :=
  fun k ↦ altMeanVec (fig6N0 k) (fig6Y0Bar k)

lemma fig6N0_ne_zero (k : Fin 3) : fig6N0 k ≠ 0 := by
  fin_cases k <;> decide

lemma fig6Sigma0Sq_pos (k : Fin 3) : 0 < fig6Sigma0Sq k := by
  fin_cases k <;> norm_num [fig6Sigma0Sq]

lemma fig6Sigma0_pos (k : Fin 3) : 0 < fig6Sigma0 k :=
  Real.sqrt_pos.mpr (fig6Sigma0Sq_pos k)

@[simp]
lemma fig6Sigma0_sq (k : Fin 3) : fig6Sigma0 k ^ 2 = fig6Sigma0Sq k :=
  Real.sq_sqrt (fig6Sigma0Sq_pos k).le

lemma fig6Y_sampleMean : sampleMean fig6Y = 3 / 2 :=
  sampleMean_altMeanVec_two_mul (q := 15) (by decide) (3 / 2)

lemma fig6Y0_sampleMean (k : Fin 3) : sampleMean (fig6Y0 k) = fig6Y0Bar k := by
  fin_cases k
  · exact sampleMean_altMeanVec_two_mul (q := 10) (by decide) (fig6Y0Bar 0)
  · exact sampleMean_altMeanVec_two_mul (q := 15) (by decide) (fig6Y0Bar 1)
  · exact sampleMean_altMeanVec_two_mul (q := 25) (by decide) (fig6Y0Bar 2)

/-- Joint non-vacuity and strict positivity of the Figure 6 (`\label{test_multiple}`) induced BHM
variance prior on $v \in (0, \infty)$ under the $\mathrm{Beta}(2, 2)$ prior on $a_0$. -/
theorem fig6InducedPriorV_pos {v : ℝ} (hv : 0 < v) :
    0 < multiInducedPriorV fig6N0 fig6Sigma0Sq fig6Y0Bar
      (ProbabilityTheory.betaPDFReal 2 2) v := by
  have hf_mem := multiDiscountMap_mem_bnppAdmissibleDomain (by decide) hv fig6N0_ne_zero
    fig6Sigma0Sq_pos
  have hf_Ioo := bnppAdmissibleDomain_subset_Ioo 3 hf_mem
  have hbeta : 0 < ProbabilityTheory.betaPDFReal 2 2
      (multiDiscountMap fig6N0 fig6Sigma0Sq v) :=
    ProbabilityTheory.betaPDFReal_pos hf_Ioo.1 hf_Ioo.2 (by norm_num) (by norm_num)
  exact multiInducedPriorV_pos fig6Y0Bar (by decide) fig6N0_ne_zero fig6Sigma0Sq_pos hv hbeta

/-- Instantiation of Theorem 2.2 on the Figure 6 (`\label{test_multiple}`) three-dataset benchmark
($n = 30$, $n_0 = (20, 30, 50)$, $\sigma^2 = 1/2$, $\sigma_0^2 = (1/2, 1, 3/2)$, and
$a_0 \sim \mathrm{Beta}(2, 2)$), proving genuine marginal posterior equality and unit normalization
$\int_{\mathbb{R}} = 1$. -/
theorem fig6_multiBNPP_BHM_marginalPosterior_eq
    (y : Fin 30 → ℝ) (y₀ : (k : Fin 3) → Fin (fig6N0 k) → ℝ) :
    let σ₀sq : Fin 3 → ℝ := fun k ↦ fig6Sigma0 k ^ 2
    let y₀Bar : Fin 3 → ℝ := fun k ↦ sampleMean (y₀ k)
    let π_a₀ : ℝ → ℝ := ProbabilityTheory.betaPDFReal 2 2
    let π_v : ℝ → ℝ := multiInducedPriorV fig6N0 σ₀sq y₀Bar π_a₀
    (∀ θ : ℝ,
      bnppMarginalPosterior y (1 / 2) y₀ fig6Sigma0 (multiBNPPDiscountTransform fig6N0 σ₀sq)
          π_a₀ θ =
        multiBHMMarginalPosterior 30 (1 / 2) (sampleMean y) fig6N0 σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ,
      bnppMarginalPosterior y (1 / 2) y₀ fig6Sigma0 (multiBNPPDiscountTransform fig6N0 σ₀sq)
        π_a₀ θ = 1) ∧
    (∫ θ : ℝ,
      multiBHMMarginalPosterior 30 (1 / 2) (sampleMean y) fig6N0 σ₀sq y₀Bar π_v θ = 1) := by
  intro σ₀sq y₀Bar π_a₀ π_v
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (fig6Sigma0_pos k)
  have hprior : ∀ v ∈ Ioi (0 : ℝ),
      multiQ fig6N0 σ₀sq y₀Bar v (multiDiscountMap fig6N0 σ₀sq v) *
        multiDiscountAbsDeriv fig6N0 σ₀sq v * π_a₀ (multiDiscountMap fig6N0 σ₀sq v) =
      multiR fig6N0 σ₀sq y₀Bar v * π_v v :=
    fun v hv ↦ multiInducedPriorV_spec y₀Bar hσ₀sq π_a₀ hv
  have hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain 3) :=
    (integrableOn_betaPDFReal_Ioo (by norm_num : (0 : ℝ) < 2) (by norm_num)).mono_set
      (bnppAdmissibleDomain_subset_Ioo 3)
  have hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain 3, 0 ≤ π_a₀ a₀ := fun a₀ _ ↦
    TauCeti.Probability.betaPDFReal_nonneg (by norm_num) (by norm_num) a₀
  have hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain 3, π_a₀ a₀ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_bnppAdmissibleDomain 3) hπ_nn) hπ_int]
    have hsub : bnppAdmissibleDomain 3 ⊆ Function.support π_a₀ ∩ bnppAdmissibleDomain 3 := by
      intro a₀ ha₀
      refine ⟨?_, ha₀⟩
      have hmem := bnppAdmissibleDomain_subset_Ioo 3 ha₀
      exact (ProbabilityTheory.betaPDFReal_pos hmem.1 hmem.2 (by norm_num) (by norm_num)).ne'
    have hvol : 0 < volume (bnppAdmissibleDomain 3) := by
      rw [bnppAdmissibleDomain_def, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  refine ⟨?_, ?_, ?_⟩
  · exact (bnppMarginalPosterior_eq_multiBHMMarginalPosterior (by decide) y (by norm_num)
      fig6N0_ne_zero (by decide) y₀ fig6Sigma0_pos π_a₀ π_v hπ_int hπ_nn hπ_pos hprior).1
  · exact integral_bnppMarginalPosterior_eq_one (by decide) (by decide) y (by norm_num)
      fig6N0_ne_zero y₀ fig6Sigma0_pos hπ_int hπ_nn hπ_pos
  · exact integral_multiBHMMarginalPosterior_eq_one (by decide) y (by norm_num)
      fig6N0_ne_zero (by decide) y₀ fig6Sigma0_pos hπ_int hπ_nn hπ_pos hprior

/-- Concrete witness theorem verifying all Figure 6 (`\label{test_multiple}`) summary parameters
($n = 30, n_0 = (20, 30, 50), \bar{y} = 3/2, \bar{y}_0 = (1, 2, 3), \sigma^2 = 1/2,
\sigma_0^2 = (1/2, 1, 3/2), a_0 \sim \mathrm{Beta}(2, 2)$) alongside unit-integral normalized
marginal posterior equivalence and positive prior density. -/
theorem fig6_concrete_benchmark_eq :
    let σ₀sq : Fin 3 → ℝ := fun k ↦ fig6Sigma0 k ^ 2
    let π_a₀ : ℝ → ℝ := ProbabilityTheory.betaPDFReal 2 2
    let π_v : ℝ → ℝ := multiInducedPriorV fig6N0 σ₀sq fig6Y0Bar π_a₀
    sampleMean fig6Y = 3 / 2 ∧
    (∀ k : Fin 3, sampleMean (fig6Y0 k) = fig6Y0Bar k) ∧
    0 < sumSqSub fig6Y (3 / 2) ∧
    (∀ θ : ℝ,
      bnppMarginalPosterior fig6Y (1 / 2) fig6Y0 fig6Sigma0
          (multiBNPPDiscountTransform fig6N0 σ₀sq) π_a₀ θ =
        multiBHMMarginalPosterior 30 (1 / 2) (3 / 2) fig6N0 σ₀sq fig6Y0Bar π_v θ) ∧
    (∫ θ : ℝ,
      bnppMarginalPosterior fig6Y (1 / 2) fig6Y0 fig6Sigma0
        (multiBNPPDiscountTransform fig6N0 σ₀sq) π_a₀ θ = 1) := by
  intro σ₀sq π_a₀ π_v
  have hmain := fig6_multiBNPP_BHM_marginalPosterior_eq fig6Y fig6Y0
  have hyBar : sampleMean fig6Y = 3 / 2 := fig6Y_sampleMean
  have hy0Bar : (fun k : Fin 3 ↦ sampleMean (fig6Y0 k)) = fig6Y0Bar :=
    funext fig6Y0_sampleMean
  dsimp only at hmain
  rw [hyBar, hy0Bar] at hmain
  have hssq : 0 < sumSqSub fig6Y (3 / 2) := by
    rw [sumSqSub_def]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    dsimp [fig6Y, altMeanVec]
    split_ifs <;> norm_num
  exact ⟨hyBar, fig6Y0_sampleMean, hssq, hmain.1, hmain.2.1⟩

end Papers.arxiv_2404_02453
