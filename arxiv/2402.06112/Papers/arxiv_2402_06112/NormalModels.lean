module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedBetaPrime
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_06112.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.Variance

/-!
# Normal Distribution Hypothesis Tests, SP/Intrinsic Priors, and Unconditional Theorem 3.3.1
(Theorem 3.1)

Formalization of the Normal scale and Normal mean hypothesis tests, Superior Posterior (SP) and
intrinsic priors, unconditional asymptotic comparison with the Sellke--Bayarri--Berger bound under
$H_0$, and Ghosh--Samanta equivalence for `arXiv:2402.06112`.

## Main declarations

- **Sample statistics helpers**: `sampleSumSqDev_fin_two`, `prod_gaussianPDFReal_eq_inv_sqrt_pow`,
  `prod_gaussianPDFReal_eq` (stated directly on canonical `ProbabilityTheory.sampleMean` and
  `ProbabilityTheory.sampleSumSqDev`).
- **Normal scale test**: `normalScaleLik`, `normalScaleLik_eq`, `normalScaleMarginal₀`,
  `normalScaleMarginal₁`, `normalScaleMarginal₀_eq`, `normalScaleMarginal₁_eq`,
  `normalScale_bf01_eq`, `normalScale_bf01_indep_eq`, `normalScale_bf01_dependent_erratum`,
  `normalScale_mts_bf01_eq`, `normalScale_mts_max`, `normalScale_mts_sSup_bf01`,
  `normalScale_mts_bf01_erratum`, `normalScale_bf10_unbounded`, `normalScale_bf10_sInf`,
  `normalScale_ibfLowerBound_eq`, `normalScale_eibf_integral`, `normalScale_eibf_true_integral`,
  `normalScale_eibf_max_iff`, `normalScale_mts_bimodal_maximizers`, `normalScale_sp_normalization`,
  `normalScaleJointSP`, `normalScaleJointSP_eq_posteriorDensity`,
  `integral_normalScaleJointSP_eq_one`, `normalScaleJointSP_marginal_h`,
  `normalScaleJointSP_marginal_μ`, `normalScaleJointSP_cauchy_scale_erratum`,
  `normalScaleIntrinsicPrior`, `normalScaleIntrinsicPrior_eq_integral`,
  `normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal`,
  `integral_normalScaleIntrinsicPrior_eq_one`, `normalScale_sbeta2_density_erratum`.
- **Normal mean test (known variance) & Ghosh--Samanta**: `normalMeanLik`, `normalMeanMarginal₀`,
  `normalMeanMarginal₁`, `normalMeanSingleM₀`, `normalMeanSingleM₁`, `normalMeanSingleM₁_eq_one`,
  `normalMeanSingle_bf01_eq`, `normalMeanMarginal₁_eq`, `normalMean_bf10_eq`,
  `normalMean_eibf_convolution`, `normalMeanEIBF10`, `normalMeanEIBF10_eq`,
  `normalMean_sSup_single_bf01`, `normalMeanIbfUpperBound`, `normalMeanIbfLowerBound`,
  `normalMeanIbfUpperBound_eq`, `normalMeanIbfLowerBound_eq`, `normalMean_theorem3_1`,
  `normalMeanGS10`, `normalMeanGS10_eq_ibfUpperBound`, `normalMean_gs_m1_erratum`,
  `normalMean_gs_bf10_erratum`.
- **Normal mean test (unknown variance)**: `normalMeanUnkVarMarginal₀`,
  `normalMeanUnkVarMarginal₁`, `normalMeanUnkVarMarginal₀_eq`, `normalMeanUnkVarMarginal₁_eq`,
  `normalMeanUnkVar_mts_bf01_eq`, `normalMeanUnkVar_mts_sSup_bf01`,
  `normalMeanUnkVar_mts_sSup_formula`, `normalMeanUnkVarIbfUpperBound`,
  `normalMeanUnkVarIbfLowerBound`, `normalMeanUnkVarIbfUpperBound_eq`,
  `normalMeanUnkVarIbfLowerBound_eq`.

## Source correspondence

From `Paper_2024.tex` (`arXiv:2402.06112`):
- Chapter 5, §5.1 (lines 633--748): Normal scale marginals, Bayes factors, MTS maximization, EIBF,
  SP joint/marginal priors, and Scale Beta2 (`generalizedBetaPrimePDFReal`) intrinsic prior.
- Chapter 5, §5.2.1--§5.2.2 (lines 771--810) and Chapter 3, Theorem 3.3.1 (prose: Theorem 3.1,
  lines 369--386): Normal mean with known variance, EIBF convolution, theoretical IBF bounds, and
  unconditional Theorem 3.3.1 (Theorem 3.1) under $H_0$.
- Chapter 5, §5.2.3 (lines 812--884): Normal mean with unknown variance, marginals via
  $\eta = \sigma^{-2}$, minimal training sample supremum, and boxed theoretical IBF bounds.
- Chapter 9, §9.1 (lines 2047--2063): Ghosh--Samanta Normal mean equivalence.

## Source discrepancies

Five statement discrepancies in `arXiv:2402.06112` are accompanied by counterexamples and repaired
theorems (see `README.md#formalization-notes`):
1. §5.1 (line 644, dependent Jeffreys $r = 1/2$): exponent $(n - r)/2$ vs. true $(n + 1 - 2r)/2$
   (`normalScale_bf01_dependent_erratum`, `normalScale_bf01_eq`).
2. §5.1.1 (lines 657, 664, 671, 680): missing factor $1/2$ in the $n = 2$ Bayes factor
   $B^N_{01}(y_1, y_2)$ (`normalScale_mts_bf01_erratum`, `normalScale_mts_bf01_eq`,
   `normalScale_mts_sSup_bf01`, `normalScale_eibf_true_integral`).
3. §5.1.1 & §5.1.3 (lines 662, 664, 667, 697): $\sup B^N_{10}$ is unbounded above; the critical
   point $|D| = \sqrt{2 / h_0}$ attains $\inf B^N_{10}$ (`normalScale_bf10_unbounded`,
   `normalScale_bf10_sInf`).
4. §5.1.3 (lines 737--742): marginal Cauchy scale for $\mu$ is $1/\sqrt{2h_0}$, not $\sqrt{2h_0}$
   (`normalScaleJointSP_cauchy_scale_erratum`, `normalScaleJointSP_marginal_μ`).
5. §5.1.3 (line 748): the Scale Beta2 density omits the normalizing factor $1 / b$
   (`normalScale_sbeta2_density_erratum`,
   `normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal`).
6. §9.1 (lines 2051, 2057, 2059): $m_1(\mathbf{y}) = 1$ holds only at $n = 1$, shifting the boxed
   $B^{GS}_{10}$ formula for $n \ge 2$, while $B^{GS}_{10} = \overline{B}^I_{10}$ (line 2063)
   remains valid (`normalMean_gs_m1_erratum`, `normalMean_gs_bf10_erratum`,
   `normalMeanGS10_eq_ibfUpperBound`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_06112

/-! ### Private Helpers -/

private lemma sSup_image_eq_of_le_of_mem {α : Type*} {f : α → ℝ} {S : Set α} {M : ℝ}
    (hM : ∀ x ∈ S, f x ≤ M) {x₀ : α} (hx₀ : x₀ ∈ S) (hat : f x₀ = M) : sSup (f '' S) = M :=
  le_antisymm (csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx))
    (hat ▸ le_csSup ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩ ⟨x₀, hx₀, rfl⟩)

private lemma integral_exp_neg_mul_sq_sub {a : ℝ} (m : ℝ) :
    ∫ x : ℝ, exp (-a * (x - m) ^ 2) = √(π / a) := by
  rw [integral_sub_right_eq_self (fun x ↦ exp (-a * x ^ 2)) m, integral_gaussian]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), exp (-(a * t)) = a⁻¹ := by
  simpa [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one ha

private lemma integral_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, |x| * exp (-a * x ^ 2) = a⁻¹ := by
  have h1 := integral_comp_abs (f := fun t : ℝ ↦ t * exp (-a * t ^ 2))
  simp only [sq_abs] at h1
  rw [h1, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi
      (g := fun x ↦ ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • exp (-(a * x ^ (2 : ℝ)))) (fun x _ ↦ by
        simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
        ring_nf),
    integral_comp_rpow_Ioi_of_pos (g := fun y ↦ exp (-(a * y))) zero_lt_two,
    integral_exp_neg_mul_Ioi ha]

private lemma integral_rpow_neg_add_one_mul_exp_Ioi {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * exp (-β / σ ^ 2) = (1 / 2) * Real.Gamma a / β ^ a := by
  have h1 : (∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * exp (-β / σ ^ 2)) =
      (1 / 2 : ℝ) * ∫ σ in Ioi (0 : ℝ), (|(-2 : ℝ)| * σ ^ ((-2 : ℝ) - 1)) •
        ((σ ^ (-2 : ℝ)) ^ (a - 1) * exp (-(β * σ ^ (-2 : ℝ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    have hmul : σ ^ ((-2 : ℝ) - 1) * σ ^ (-2 * (a - 1)) = σ ^ (-(2 * a + 1)) := by
      rw [← Real.rpow_add hσ]; congr 1; ring
    simp only [smul_eq_mul, show |(-2 : ℝ)| = 2 by norm_num, (Real.rpow_mul hσ.le _ _).symm]
    rw [show σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ by rw [Real.rpow_neg hσ.le, Real.rpow_two],
      show -(β * (σ ^ 2)⁻¹) = -β / σ ^ 2 by ring, ← hmul]; ring
  rw [h1, integral_comp_rpow_Ioi (g := fun y ↦ y ^ (a - 1) * exp (-(β * y))) (p := (-2 : ℝ))
    (by norm_num), Real.integral_rpow_mul_exp_neg_mul_Ioi ha hβ, Real.div_rpow zero_le_one hβ.le,
    one_rpow]; ring

private lemma inv_pow_mul_self_of_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    x⁻¹ ^ n * x = x⁻¹ ^ (n - 1) := by
  cases n with | zero => omega | succ _ => simp [pow_succ, mul_assoc, inv_mul_cancel₀ hx]

private lemma inv_pow_mul_inv_eq_rpow (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (σ⁻¹) ^ n * σ⁻¹ = σ ^ (-(2 * ((n : ℝ) / 2) + 1)) := by
  rw [← pow_succ, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hσ.le]; congr 1; push_cast; ring

private lemma nnreal_sq_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
  fun h0 ↦ hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))

/-! ### 0. Shared Sample Statistics Helpers -/

private lemma sum_sq_sub_fin_eq {n : ℕ} (y : Fin n → ℝ) (μ : ℝ) :
    ∑ i, (y i - μ) ^ 2 = sampleSumSqDev y + (n : ℝ) * (sampleMean y - μ) ^ 2 := by
  simpa only [Fintype.card_fin] using sum_sq_sub_const_eq_sampleSumSqDev_add y μ

/-- For a pair of observations `y : Fin 2 → ℝ`, $S^2 = (y_0 - y_1)^2 / 2$. -/
theorem sampleSumSqDev_fin_two (y : Fin 2 → ℝ) : sampleSumSqDev y = (y 0 - y 1) ^ 2 / 2 := by
  rw [sampleSumSqDev_apply, sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num; ring

/-- Product of `n` Gaussian densities in inverse-square-root power form. -/
theorem prod_gaussianPDFReal_eq_inv_sqrt_pow {n : ℕ} (μ : ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    ∏ i : Fin n, gaussianPDFReal μ v (y i) =
      (√(2 * π * (v : ℝ)))⁻¹ ^ n * exp (-(∑ i, (y i - μ) ^ 2) / (2 * (v : ℝ))) := by
  simp_rw [gaussianPDFReal_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Product of `n` Gaussian densities in real-power form for nonzero variance `v`. -/
theorem prod_gaussianPDFReal_eq {n : ℕ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    ∏ i : Fin n, gaussianPDFReal μ v (y i) =
      (2 * π * (v : ℝ)) ^ (-(n : ℝ) / 2) * exp (-(∑ i, (y i - μ) ^ 2) / (2 * (v : ℝ))) := by
  have hpos : 0 < 2 * π * (v : ℝ) :=
    mul_pos (by positivity) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [prod_gaussianPDFReal_eq_inv_sqrt_pow, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, show -(1 / 2 : ℝ) * n = -(n : ℝ) / 2 by ring]

/-! ### 1. Chapter 5, §5.1: The Normal Scale Hypothesis Test -/

/-- The i.i.d. Normal likelihood parameterized by mean `μ` and precision `h = 1 / σ²`. -/
def normalScaleLik {n : ℕ} (y : Fin n → ℝ) (μ h : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal μ (Real.toNNReal h⁻¹) (y i)

/-- Closed-form likelihood for the Normal scale model at `h > 0`. -/
theorem normalScaleLik_eq {n : ℕ} (y : Fin n → ℝ) (μ : ℝ) {h : ℝ} (hh : 0 < h) :
    normalScaleLik y μ h = (h / (2 * π)) ^ ((n : ℝ) / 2) *
      exp (-(h / 2) * (sampleSumSqDev y + (n : ℝ) * (sampleMean y - μ) ^ 2)) := by
  have hv_ne : Real.toNNReal h⁻¹ ≠ 0 := fun h0 ↦ (inv_pos.mpr hh).ne' <| by
    simpa [Real.coe_toNNReal h⁻¹ (inv_nonneg.mpr hh.le)] using congrArg NNReal.toReal h0
  rw [normalScaleLik, prod_gaussianPDFReal_eq hv_ne, Real.coe_toNNReal h⁻¹ (inv_nonneg.mpr hh.le),
    sum_sq_sub_fin_eq y μ, show 2 * π * h⁻¹ = (h / (2 * π))⁻¹ by field_simp,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    show -(-(n : ℝ) / 2) = (n : ℝ) / 2 by ring]; congr 2; field_simp

/-- Null marginal $m_0(\mathbf{y})$ under $H_0 : h = h_0$ with flat prior $c_0$. -/
def normalScaleMarginal₀ {n : ℕ} (c₀ h₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  marginal volume (fun y μ ↦ normalScaleLik y μ h₀) (fun _ ↦ c₀) y

/-- Alternative marginal $m_1(\mathbf{y})$ under prior $c_1 h^{-r}$ on $(0, \infty)$. -/
def normalScaleMarginal₁ {n : ℕ} (c₁ r : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ), ∫ μ : ℝ, normalScaleLik y μ h * (c₁ * h ^ (-r))

/-- Exact null marginal $m_0(\mathbf{y})$ for the Normal scale model ($n \ge 1, h_0 > 0$). -/
theorem normalScaleMarginal₀_eq {n : ℕ} (hn : 1 ≤ n) (c₀ : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (y : Fin n → ℝ) :
    normalScaleMarginal₀ c₀ h₀ y = c₀ * (n : ℝ) ^ (-(1 : ℝ) / 2) *
      (2 * π) ^ (-((n : ℝ) - 1) / 2) * h₀ ^ (((n : ℝ) - 1) / 2) *
        exp (-h₀ * sampleSumSqDev y / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi : 0 < 2 * π := by positivity
  rw [normalScaleMarginal₀, marginal_def]
  simp_rw [show ∀ μ : ℝ, normalScaleLik y μ h₀ * c₀ =
      (c₀ * (h₀ / (2 * π)) ^ ((n : ℝ) / 2) * exp (-h₀ * sampleSumSqDev y / 2)) *
        exp (-(h₀ * (n : ℝ) / 2) * (μ - sampleMean y) ^ 2) from fun μ ↦ by
      rw [normalScaleLik_eq y μ hh₀,
        show -(h₀ / 2) * (sampleSumSqDev y + (n : ℝ) * (sampleMean y - μ) ^ 2) =
          -h₀ * sampleSumSqDev y / 2 + -(h₀ * (n : ℝ) / 2) * (μ - sampleMean y) ^ 2 by ring,
        Real.exp_add]; ring, integral_const_mul, integral_exp_neg_mul_sq_sub]
  rw [show π / (h₀ * (n : ℝ) / 2) = (2 * π) * (n : ℝ)⁻¹ * h₀⁻¹ by field_simp,
    Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (inv_nonneg.mpr hh₀.le),
    Real.mul_rpow h2pi.le (inv_nonneg.mpr hn_pos.le), Real.inv_rpow hn_pos.le,
    Real.inv_rpow hh₀.le, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hh₀.le,
    Real.div_rpow hh₀.le h2pi.le,
    show h₀ ^ (((n : ℝ) - 1) / 2) = h₀ ^ ((n : ℝ) / 2) * h₀ ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_add hh₀]; congr 1; ring,
    show (2 * π) ^ (-((n : ℝ) - 1) / 2) = ((2 * π) ^ ((n : ℝ) / 2))⁻¹ * (2 * π) ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_neg h2pi.le, ← Real.rpow_add h2pi]; congr 1; ring,
    show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]; ring

/-- Exact alternative marginal $m_1(\mathbf{y})$ under prior $c_1 h^{-r}$. -/
theorem normalScaleMarginal₁_eq {n : ℕ} (hn : 1 ≤ n) (c₁ r : ℝ) {y : Fin n → ℝ}
    (hS : 0 < sampleSumSqDev y) (ha : 0 < ((n : ℝ) + 1 - 2 * r) / 2) :
    normalScaleMarginal₁ c₁ r y = c₁ * (n : ℝ) ^ (-(1 : ℝ) / 2) *
      (2 * π) ^ (-((n : ℝ) - 1) / 2) * (2 / sampleSumSqDev y) ^ (((n : ℝ) + 1 - 2 * r) / 2) *
      Real.Gamma (((n : ℝ) + 1 - 2 * r) / 2) := by
  rw [normalScaleMarginal₁, setIntegral_congr_fun measurableSet_Ioi
      (g := fun h : ℝ ↦ (c₁ * (n : ℝ) ^ (-(1 : ℝ) / 2) * (2 * π) ^ (-((n : ℝ) - 1) / 2)) *
        (h ^ ((((n : ℝ) + 1 - 2 * r) / 2) - 1) * exp (-(sampleSumSqDev y / 2 * h)))) (fun h hh ↦ by
      dsimp only
      have h0 := normalScaleMarginal₀_eq hn (c₁ * h ^ (-r)) hh y
      rw [normalScaleMarginal₀, marginal_def] at h0
      rw [h0, show -h * sampleSumSqDev y / 2 = -(sampleSumSqDev y / 2 * h) by ring,
        show h ^ ((((n : ℝ) + 1 - 2 * r) / 2) - 1) = h ^ (-r) * h ^ (((n : ℝ) - 1) / 2) by
          rw [← Real.rpow_add hh]; congr 1; ring]; ring),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity),
    show 1 / (sampleSumSqDev y / 2) = 2 / sampleSumSqDev y by field_simp]; ring

/-- Exact Bayes factor $B^N_{01}(\mathbf{y})$ for the Normal scale model with prior $c_1 h^{-r}$. -/
theorem normalScale_bf01_eq {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ r h₀ : ℝ} (hc₁ : c₁ ≠ 0) (hh₀ : 0 < h₀)
    {y : Fin n → ℝ} (hS : 0 < sampleSumSqDev y) (ha : 0 < ((n : ℝ) + 1 - 2 * r) / 2) :
    bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ r) y =
      (h₀ ^ (((n : ℝ) - 1) / 2) * exp (-h₀ * sampleSumSqDev y / 2)) /
        ((2 / sampleSumSqDev y) ^ (((n : ℝ) + 1 - 2 * r) / 2) *
          Real.Gamma (((n : ℝ) + 1 - 2 * r) / 2)) * (c₀ / c₁) := by
  rw [bayesFactor_def, normalScaleMarginal₀_eq hn c₀ hh₀ y, normalScaleMarginal₁_eq hn c₁ r hS ha]
  field_simp [hc₁, (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n) _).ne',
    (Real.rpow_pos_of_pos (by positivity : 0 < 2 * π) _).ne',
    (Real.rpow_pos_of_pos (div_pos zero_lt_two hS) _).ne', (Real.Gamma_pos_of_pos ha).ne']

/-- Under the independent Jeffreys prior ($r = 1$, $n \ge 2$), exact Bayes factor $B^N_{01}$. -/
theorem normalScale_bf01_indep_eq {n : ℕ} (hn : 2 ≤ n) {c₀ c₁ h₀ : ℝ} (hc₁ : c₁ ≠ 0)
    (hh₀ : 0 < h₀) {y : Fin n → ℝ} (hS : 0 < sampleSumSqDev y) :
    bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ 1) y =
      (h₀ ^ (((n : ℝ) - 1) / 2) * exp (-h₀ * sampleSumSqDev y / 2)) /
        ((2 / sampleSumSqDev y) ^ (((n : ℝ) - 1) / 2) *
          Real.Gamma (((n : ℝ) - 1) / 2)) * (c₀ / c₁) := by
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [show ((n : ℝ) + 1 - 2 * (1 : ℝ)) / 2 = ((n : ℝ) - 1) / 2 by ring] using
    normalScale_bf01_eq (by omega) (c₀ := c₀) (r := 1) hc₁ hh₀ hS (by linarith)

/-- Under the dependent Jeffreys prior ($r = 1/2$), the exact exponent $(n + 1 - 2r)/2 = n/2$
differs from $(n - 1/2)/2$, and the unshifted formula fails on genuine $n = 2$ samples with
$S^2 > 0$. -/
theorem normalScale_bf01_dependent_erratum (n : ℕ) :
    (((n : ℝ) + 1 - 2 * (1 / 2 : ℝ)) / 2 = (n : ℝ) / 2 ∧
      (n : ℝ) / 2 ≠ ((n : ℝ) - (1 / 2 : ℝ)) / 2) ∧
    ∃ y : Fin 2 → ℝ, 0 < sampleSumSqDev y ∧
      bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 (1 / 2)) y ≠
        ((1 : ℝ) ^ (((2 : ℝ) - 1) / 2) * exp (-(1 : ℝ) * sampleSumSqDev y / 2)) /
          ((2 / sampleSumSqDev y) ^ (((2 : ℝ) - 1 / 2) / 2) *
            Real.Gamma (((2 : ℝ) - 1 / 2) / 2)) * (1 / 1) := by
  refine ⟨⟨by ring, by linarith⟩, ?_⟩; by_contra h; push Not at h
  have hc : ∀ y : Fin 2 → ℝ, 0 < sampleSumSqDev y →
      (2 / sampleSumSqDev y) ^ ((3 : ℝ) / 4) * Real.Gamma (3 / 4) = 2 / sampleSumSqDev y :=
    fun y hS ↦ by
    have hy := h y hS
    rw [normalScale_bf01_eq (by omega) one_ne_zero zero_lt_one hS (by norm_num)] at hy
    set S := sampleSumSqDev y
    norm_num [Real.Gamma_one] at hy
    exact mul_left_cancel₀ (Real.exp_pos _).ne' <| (div_eq_div_iff (div_pos zero_lt_two hS).ne'
      (mul_ne_zero (Real.rpow_pos_of_pos (div_pos zero_lt_two hS) _).ne'
        (Real.Gamma_pos_of_pos (by norm_num)).ne')).mp hy
  have h1 := hc ![0, 2] (by rw [sampleSumSqDev_fin_two]; norm_num)
  have h2 := hc ![0, 4] (by rw [sampleSumSqDev_fin_two]; norm_num)
  rw [sampleSumSqDev_fin_two] at h1 h2; norm_num at h1; norm_num [h1] at h2
  have h4 := congrArg (· ^ (4 : ℕ)) h2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h4; norm_num at h4

/-- Exact minimal training sample ($n = 2, r = 1$) Bayes factor $B^N_{01}(y_1, y_2)$. -/
theorem normalScale_mts_bf01_eq {c₀ c₁ h₀ : ℝ} (hc₁ : c₁ ≠ 0) (hh₀ : 0 < h₀)
    {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ 1) y =
      (c₀ / c₁) * (|y 0 - y 1| * √h₀ / (2 * √π)) * exp (-h₀ * (y 0 - y 1) ^ 2 / 4) := by
  have hS : 0 < sampleSumSqDev y := by
    rw [sampleSumSqDev_fin_two]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) zero_lt_two
  rw [normalScale_bf01_indep_eq le_rfl hc₁ hh₀ hS, sampleSumSqDev_fin_two,
    show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, show 2 / ((y 0 - y 1) ^ 2 / 2) = (2 / |y 0 - y 1|) ^ 2 by
      rw [div_pow, sq_abs]; field_simp, Real.sqrt_sq (by positivity),
    show -h₀ * ((y 0 - y 1) ^ 2 / 2) / 2 = -h₀ * (y 0 - y 1) ^ 2 / 4 by ring]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', abs_ne_zero.mpr (sub_ne_zero.mpr hy), hc₁]

/-- Global maximum of $D \mapsto |D| \exp(-h_0 D^2 / 4)$, attained at $|D| = \sqrt{2 / h_0}$. -/
theorem normalScale_mts_max {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (∀ D : ℝ, |D| * exp (-h₀ * D ^ 2 / 4) ≤ √(2 / (h₀ * exp 1))) ∧
      (∀ D : ℝ, |D| = √(2 / h₀) → |D| * exp (-h₀ * D ^ 2 / 4) = √(2 / (h₀ * exp 1))) := by
  refine ⟨fun D ↦ ?_, fun D hD ↦ ?_⟩
  · rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), mul_pow, sq_abs,
      Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    set u := h₀ * D ^ 2 / 2
    rw [show (2 : ℕ) * (-h₀ * D ^ 2 / 4) = -u by simp only [u, Nat.cast_ofNat]; ring,
      Real.exp_neg, show D ^ 2 = 2 * u / h₀ by simp only [u]; field_simp]
    have hle : u ≤ exp u / exp 1 := by rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (u - 1)]
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 / (h₀ * exp u))
    rw [show u * (2 / (h₀ * exp u)) = 2 * u / h₀ * (exp u)⁻¹ by ring,
      show exp u / exp 1 * (2 / (h₀ * exp u)) = 2 / (h₀ * exp 1) by
        field_simp [(Real.exp_pos u).ne', (Real.exp_pos 1).ne', hh₀.ne']] at hmul
    exact hmul
  · rw [hD, show D ^ 2 = 2 / h₀ by rw [← sq_abs, hD, Real.sq_sqrt (by positivity)],
      show -h₀ * (2 / h₀) / 4 = -(1 / 2) by field_simp [hh₀.ne']; ring, Real.exp_neg,
      Real.sqrt_div zero_le_two, Real.sqrt_div zero_le_two, Real.sqrt_mul hh₀.le,
      Real.sqrt_eq_rpow (exp 1), ← Real.exp_mul, one_mul]; ring

private lemma normalScale_mts_const {h₀ : ℝ} (hh₀ : 0 < h₀) :
    √(2 / (h₀ * exp 1)) * √h₀ / (2 * √π) = (√(2 * π * exp 1))⁻¹ := by
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul hh₀.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr hh₀).ne', (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
  exact Real.sq_sqrt zero_le_two

private lemma normalScale_mts_bf01_le {c₀ c₁ h₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hh₀ : 0 < h₀) {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ 1) y ≤
      (c₀ / c₁) / √(2 * π * exp 1) := by
  rw [normalScale_mts_bf01_eq hc₁.ne' hh₀ hy, div_eq_mul_inv (c₀ / c₁), ← normalScale_mts_const hh₀,
    show (c₀ / c₁) * (|y 0 - y 1| * √h₀ / (2 * √π)) * exp (-h₀ * (y 0 - y 1) ^ 2 / 4) =
      (c₀ / c₁) * (√h₀ / (2 * √π)) * (|y 0 - y 1| * exp (-h₀ * (y 0 - y 1) ^ 2 / 4)) by ring,
    show (c₀ / c₁) * (√(2 / (h₀ * exp 1)) * √h₀ / (2 * √π)) =
      (c₀ / c₁) * (√h₀ / (2 * √π)) * √(2 / (h₀ * exp 1)) by ring]
  exact mul_le_mul_of_nonneg_left ((normalScale_mts_max hh₀).1 _) (by positivity)

/-- Exact supremum of $B^N_{01}$ over valid two-point training samples ($y_0 \neq y_1$, $r = 1$). -/
theorem normalScale_mts_sSup_bf01 {c₀ c₁ h₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hh₀ : 0 < h₀) :
    sSup (bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ 1) ''
      {y : Fin 2 → ℝ | y 0 ≠ y 1}) = (c₀ / c₁) / √(2 * π * exp 1) := by
  let y0 : Fin 2 → ℝ := ![√(2 / h₀), 0]
  have hy0 : y0 0 ≠ y0 1 := by simpa [y0] using (Real.sqrt_pos.mpr (div_pos zero_lt_two hh₀)).ne'
  refine sSup_image_eq_of_le_of_mem (fun _ hy ↦ normalScale_mts_bf01_le hc₀ hc₁ hh₀ hy) hy0 ?_
  rw [normalScale_mts_bf01_eq hc₁.ne' hh₀ hy0, div_eq_mul_inv (c₀ / c₁),
    ← normalScale_mts_const hh₀,
    show (c₀ / c₁) * (|y0 0 - y0 1| * √h₀ / (2 * √π)) * exp (-h₀ * (y0 0 - y0 1) ^ 2 / 4) =
      (c₀ / c₁) * (√h₀ / (2 * √π)) * (|y0 0 - y0 1| * exp (-h₀ * (y0 0 - y0 1) ^ 2 / 4)) by ring,
    (normalScale_mts_max hh₀).2 (y0 0 - y0 1)
      (by simpa [y0] using abs_of_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hh₀)))]; ring

/-- At $h_0 = c_0 = c_1 = 1$ and $y = (\sqrt{2}, 0)$, the minimal-training-sample Bayes factor
$B^N_{01}(y) = (2\pi e)^{-1/2}$ is half of $\sqrt{h_0/\pi}\, |D| \exp(-h_0 D^2 / 4)$. -/
theorem normalScale_mts_bf01_erratum :
    let y : Fin 2 → ℝ := ![√2, 0]
    bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y = (√(2 * π * exp 1))⁻¹ ∧
      bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y ≠
        √(1 / π) * exp (-((y 0 - y 1) ^ 2) / 4) * |y 0 - y 1| := by
  intro y
  have hy : y 0 ≠ y 1 := by simp [y]
  have hbf : bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y =
      (√(2 * π * exp 1))⁻¹ := by
    rw [normalScale_mts_bf01_eq one_ne_zero zero_lt_one hy, ← normalScale_mts_const zero_lt_one,
      show (1 / 1 : ℝ) * (|y 0 - y 1| * √1 / (2 * √π)) * exp (-(1 : ℝ) * (y 0 - y 1) ^ 2 / 4) =
        (|y 0 - y 1| * exp (-(1 : ℝ) * (y 0 - y 1) ^ 2 / 4)) * √1 / (2 * √π) by ring,
      (normalScale_mts_max zero_lt_one).2 (y 0 - y 1)
        (by simp [y, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)])]
  refine ⟨hbf, fun heq ↦ ?_⟩
  have h2 : √(1 / π) * exp (-((y 0 - y 1) ^ 2) / 4) * |y 0 - y 1| =
      2 * bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y := by
    rw [normalScale_mts_bf01_eq one_ne_zero zero_lt_one hy, Real.sqrt_div zero_le_one,
      Real.sqrt_one, show -(1 : ℝ) * (y 0 - y 1) ^ 2 / 4 = -((y 0 - y 1) ^ 2) / 4 by ring]; ring
  linarith [hbf ▸ h2 ▸ heq, inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * exp 1))]

/-- The minimal-training-sample Bayes factor $B^N_{10}(y_1, y_2)$ is unbounded above on
$\{y \in \mathbb{R}^2 \mid y_0 \neq y_1\}$ as $y_0 - y_1 \to 0$. -/
theorem normalScale_bf10_unbounded {c₀ c₁ h₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hh₀ : 0 < h₀) :
    ¬ BddAbove (bayesFactor (normalScaleMarginal₁ c₁ 1) (normalScaleMarginal₀ c₀ h₀) ''
      {y : Fin 2 → ℝ | y 0 ≠ y 1}) := by
  rintro ⟨M, hM⟩
  set δ := (c₁ / c₀) * (2 * √π / √h₀) / (max M 0 + 1)
  have hδ : 0 < δ := by positivity
  have hy : (![δ, 0] : Fin 2 → ℝ) 0 ≠ (![δ, 0] : Fin 2 → ℝ) 1 := by simp [hδ.ne']
  have hle := hM ⟨![δ, 0], hy, rfl⟩
  rw [bayesFactor_eq_inv, normalScale_mts_bf01_eq hc₁.ne' hh₀ hy,
    show (![δ, 0] : Fin 2 → ℝ) 0 - (![δ, 0] : Fin 2 → ℝ) 1 = δ by simp, abs_of_pos hδ,
    show ((c₀ / c₁) * (δ * √h₀ / (2 * √π)) * exp (-h₀ * δ ^ 2 / 4))⁻¹ =
      (max M 0 + 1) * exp (h₀ * δ ^ 2 / 4) by
      rw [show -h₀ * δ ^ 2 / 4 = -(h₀ * δ ^ 2 / 4) by ring, mul_inv, mul_inv, Real.exp_neg, inv_inv]
      simp only [δ]; field_simp [hc₀.ne', hc₁.ne', (Real.sqrt_pos.mpr hh₀).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', (by positivity : 0 < max M 0 + 1).ne']] at hle
  have h1 : max M 0 + 1 ≤ (max M 0 + 1) * exp (h₀ * δ ^ 2 / 4) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  linarith [le_max_left M 0, h1, hle]

/-- The critical value $|D| = \sqrt{2 / h_0}$ attains the **infimum** of $B^N_{10}(y_1, y_2)$. -/
theorem normalScale_bf10_sInf {c₀ c₁ h₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hh₀ : 0 < h₀) :
    sInf (bayesFactor (normalScaleMarginal₁ c₁ 1) (normalScaleMarginal₀ c₀ h₀) ''
      {y : Fin 2 → ℝ | y 0 ≠ y 1}) = (c₁ / c₀) * √(2 * π * exp 1) := by
  rw [sInf_bayesFactor_eq_inv_sSup ⟨![1, 0], by simp⟩ (fun y hy ↦ by
      rw [normalScale_mts_bf01_eq hc₁.ne' hh₀ hy]
      have : 0 < |y 0 - y 1| := abs_pos.mpr (sub_ne_zero.mpr hy); positivity)
      ⟨_, by rintro _ ⟨_, hy, rfl⟩; exact normalScale_mts_bf01_le hc₀ hc₁ hh₀ hy⟩,
    normalScale_mts_sSup_bf01 hc₀ hc₁ hh₀]
  field_simp [hc₀.ne', hc₁.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * exp 1)).ne']

/-- Theoretical IBF lower bound $\underline{B}^I_{01}(\mathbf{y})$ for the Normal scale model
under the independent Jeffreys prior ($r = 1$), showing cancellation of $c_0 / c_1$. -/
theorem normalScale_ibfLowerBound_eq {n : ℕ} (hn : 2 ≤ n) {c₀ c₁ h₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hh₀ : 0 < h₀) {y : Fin n → ℝ} (hS : 0 < sampleSumSqDev y) :
    bayesFactor (normalScaleMarginal₀ c₀ h₀) (normalScaleMarginal₁ c₁ 1) y *
        sInf (bayesFactor (normalScaleMarginal₁ c₁ 1) (normalScaleMarginal₀ c₀ h₀) ''
          {d : Fin 2 → ℝ | d 0 ≠ d 1}) =
      (h₀ ^ (((n : ℝ) - 1) / 2) * exp (-h₀ * sampleSumSqDev y / 2)) /
        ((2 / sampleSumSqDev y) ^ (((n : ℝ) - 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) *
        √(2 * π * exp 1) := by
  rw [normalScale_bf01_indep_eq hn hc₁.ne' hh₀ hS, normalScale_bf10_sInf hc₀ hc₁ hh₀]
  field_simp [hc₀.ne', hc₁.ne']

/-- Exact expectation of $(|D|/\sqrt{\pi}) \exp(-D^2/4)$ under $D \sim N(0, 2/h)$ for $h > 0$. -/
theorem normalScale_eibf_integral {h : ℝ} (hh : 0 < h) :
    ∫ D : ℝ, (|D| / √π) * exp (-D ^ 2 / 4) *
        gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D =
      2 * √h / (π * (h + 1)) := by
  simp_rw [show ∀ D : ℝ, (|D| / √π) * exp (-D ^ 2 / 4) *
      gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D =
      (√h / (2 * π)) * (|D| * exp (-((h + 1) / 4) * D ^ 2)) from fun D ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_mk, sub_zero]
    rw [show √(2 * π * (2 / h)) = 2 * √π / √h by
        rw [show 2 * π * (2 / h) = 2 ^ 2 * (π / h) by ring, Real.sqrt_mul (sq_nonneg 2),
          Real.sqrt_sq zero_le_two, Real.sqrt_div Real.pi_pos.le]; ring,
      show -D ^ 2 / (2 * (2 / h)) = -h * D ^ 2 / 4 by field_simp [hh.ne']; ring,
      show exp (-((h + 1) / 4) * D ^ 2) = exp (-D ^ 2 / 4) * exp (-h * D ^ 2 / 4) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hh).ne']
    rw [Real.sq_sqrt Real.pi_pos.le],
    integral_const_mul, integral_abs_mul_exp_neg_mul_sq (by positivity : 0 < (h + 1) / 4)]
  field_simp [(by positivity : (0 : ℝ) < h + 1).ne', Real.pi_pos.ne']; ring

/-- Exact Expected IBF correction integral for the true minimal-training-sample Bayes factor
$B^N_{01}(y_1, y_2) = (|D| / (2\sqrt{\pi})) \exp(-D^2 / 4)$ under $D \sim N(0, 2/h)$ at $h_0 = 1$,
equaling $\sqrt{h} / (\pi (h + 1))$ with maximum $1 / (2\pi)$ at $h = 1$. -/
theorem normalScale_eibf_true_integral {h : ℝ} (hh : 0 < h) :
    ∫ D : ℝ, (|D| / (2 * √π)) * exp (-D ^ 2 / 4) *
        gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D =
      √h / (π * (h + 1)) := by
  simp_rw [show ∀ D : ℝ, (|D| / (2 * √π)) * exp (-D ^ 2 / 4) *
      gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D =
      (1 / 2 : ℝ) * ((|D| / √π) * exp (-D ^ 2 / 4) *
        gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D) from
          fun _ ↦ by ring]
  rw [integral_const_mul, normalScale_eibf_integral hh]; ring

/-- $2\sqrt{h} / (\pi (h + 1)) \le 1 / \pi$ on $(0, \infty)$, with unique maximum at $h = 1$. -/
theorem normalScale_eibf_max_iff {h : ℝ} (hh : 0 < h) :
    2 * √h / (π * (h + 1)) ≤ 1 / π ∧ (2 * √h / (π * (h + 1)) = 1 / π ↔ h = 1) := by
  have hden : 0 < π * (h + 1) := by positivity
  refine ⟨(div_le_div_iff₀ hden Real.pi_pos).mpr
      (by nlinarith [Real.pi_pos, sq_nonneg (√h - 1), Real.sq_sqrt hh.le]), ⟨fun heq ↦ ?_, ?_⟩⟩
  · rw [div_eq_div_iff hden.ne' Real.pi_pos.ne'] at heq
    have h0 : (√h - 1) ^ 2 = 0 := by nlinarith [Real.pi_pos, Real.sq_sqrt hh.le]
    have hsq := congrArg (· ^ 2) (by linarith [sq_eq_zero_iff.mp h0] : √h = 1)
    rwa [Real.sq_sqrt hh.le, one_pow] at hsq
  · rintro rfl; field_simp [Real.pi_pos.ne']; norm_num

/-- Normalization integral for the Normal scale Superior Posterior (SP) prior. -/
theorem normalScale_sp_normalization (ybar : ℝ) {D : ℝ} (hD : D ≠ 0) :
    ∫ h in Ioi (0 : ℝ), ∫ μ : ℝ, exp (-(h / 2) * (D ^ 2 / 2 + 2 * (μ - ybar) ^ 2)) =
      2 * π / |D| := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun h : ℝ ↦ √π * (h ^ ((1 / 2 : ℝ) - 1) * exp (-(D ^ 2 / 4 * h)))) (fun h hh ↦ by
      simp_rw [show ∀ μ : ℝ, exp (-(h / 2) * (D ^ 2 / 2 + 2 * (μ - ybar) ^ 2)) =
          exp (-(D ^ 2 / 4 * h)) * exp (-h * (μ - ybar) ^ 2) from fun μ ↦ by
            rw [← Real.exp_add]; congr 1; ring, integral_const_mul, integral_exp_neg_mul_sq_sub]
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow h,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hh.le]; ring),
    integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity : 0 < D ^ 2 / 4),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    show 1 / (D ^ 2 / 4) = (2 / |D|) ^ 2 by rw [div_pow, sq_abs]; field_simp; norm_num,
    Real.sqrt_sq (by positivity),
    show √π * (2 / |D| * √π) = 2 * (√π * √π) / |D| by ring, Real.mul_self_sqrt Real.pi_pos.le]

/-- Joint Superior Posterior (SP) density $\pi^{SP}(\mu, h \mid D)$ for the Normal scale model. -/
def normalScaleJointSP (ybar D μ h : ℝ) : ℝ :=
  (|D| / (2 * π)) * exp (-(h / 2) * (D ^ 2 / 2 + 2 * (μ - ybar) ^ 2))

/-- Exact posterior-density bridge for the Normal scale joint SP prior: on any two-point minimal
training sample `y : Fin 2 → ℝ` with `y 0 ≠ y 1`, the posterior density under the independent
Jeffreys prior $h^{-1}$ equals `normalScaleJointSP (sampleMean y) (y 0 - y 1) μ h`. -/
theorem normalScaleJointSP_eq_posteriorDensity {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) (μ : ℝ)
    {h : ℝ} (hh : 0 < h) :
    normalScaleLik y μ h * h⁻¹ / normalScaleMarginal₁ 1 1 y =
      normalScaleJointSP (sampleMean y) (y 0 - y 1) μ h := by
  have hS : 0 < sampleSumSqDev y := by
    rw [sampleSumSqDev_fin_two]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) zero_lt_two
  have hm1 : normalScaleMarginal₁ 1 1 y = |y 0 - y 1|⁻¹ := by
    rw [normalScaleMarginal₁_eq (by omega) 1 1 hS (by norm_num), sampleSumSqDev_fin_two]
    norm_num [Real.Gamma_one_half_eq]
    rw [show (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (√2)⁻¹ by
        rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow],
      show (2 * π) ^ (-(1 / 2 : ℝ)) = (√(2 * π))⁻¹ by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow],
      show (2 / ((y 0 - y 1) ^ 2 / 2)) ^ ((1 : ℝ) / 2) = 2 / |y 0 - y 1| by
        rw [← Real.sqrt_eq_rpow, show 2 / ((y 0 - y 1) ^ 2 / 2) = (2 / |y 0 - y 1|) ^ 2 by
          rw [div_pow, sq_abs]; field_simp, Real.sqrt_sq (by positivity)],
      Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      abs_ne_zero.mpr (sub_ne_zero.mpr hy)]
    exact (Real.sq_sqrt zero_le_two).symm
  rw [normalScaleLik_eq y μ hh, hm1, sampleSumSqDev_fin_two, normalScaleJointSP,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.cast_ofNat,
    show (sampleMean y - μ) ^ 2 = (μ - sampleMean y) ^ 2 by ring]
  field_simp [hh.ne', Real.pi_pos.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hy)]

/-- Bimodal non-uniqueness of the Normal scale minimal-training-sample maximizer: both
$(\sqrt{2}, 0)$ and $(-\sqrt{2}, 0)$ attain $\sup B^N_{01}$ at $h_0 = 1$, yet induce distinct
joint SP priors. -/
theorem normalScale_mts_bimodal_maximizers :
    let y₁ : Fin 2 → ℝ := ![√2, 0]
    let y₂ : Fin 2 → ℝ := ![-√2, 0]
    bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y₁ =
        sSup (bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) ''
          {y : Fin 2 → ℝ | y 0 ≠ y 1}) ∧
      bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y₂ =
        sSup (bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) ''
          {y : Fin 2 → ℝ | y 0 ≠ y 1}) ∧
      normalScaleJointSP (sampleMean y₁) (y₁ 0 - y₁ 1) 1 1 ≠
        normalScaleJointSP (sampleMean y₂) (y₂ 0 - y₂ 1) 1 1 := by
  intro y₁ y₂
  have hy₁ : y₁ 0 ≠ y₁ 1 := by simp [y₁]
  have hy₂ : y₂ 0 ≠ y₂ 1 := by simp [y₂]
  have hs := normalScale_mts_sSup_bf01 zero_lt_one zero_lt_one zero_lt_one
  have hb₁ : bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y₁ =
      (1 / 1) / √(2 * π * exp 1) := by
    rw [one_div_one, one_div]; exact normalScale_mts_bf01_erratum.1
  have hb₂ : bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y₂ =
      bayesFactor (normalScaleMarginal₀ 1 1) (normalScaleMarginal₁ 1 1) y₁ := by
    rw [normalScale_mts_bf01_eq one_ne_zero zero_lt_one hy₁,
      normalScale_mts_bf01_eq one_ne_zero zero_lt_one hy₂]
    simp [y₁, y₂]
  refine ⟨hb₁.trans hs.symm, (hb₂.trans hb₁).trans hs.symm, fun heq ↦ ?_⟩
  have hm₁ : sampleMean y₁ = √2 / 2 := by
    simp [sampleMean_apply, Fin.sum_univ_two, y₁]
  have hm₂ : sampleMean y₂ = -√2 / 2 := by
    simp [sampleMean_apply, Fin.sum_univ_two, y₂]
  rw [normalScaleJointSP, normalScaleJointSP, hm₁, hm₂] at heq
  simp only [y₁, y₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero, abs_neg, neg_sq] at heq
  have hpref : |√2| / (2 * π) ≠ 0 := by positivity
  have hexp := Real.exp_injective (mul_left_cancel₀ hpref heq)
  have h2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  nlinarith

/-- The joint SP prior integrates to `1` over $\mathbb{R} \times (0, \infty)$ for $D \neq 0$. -/
theorem integral_normalScaleJointSP_eq_one (ybar : ℝ) {D : ℝ} (hD : D ≠ 0) :
    ∫ h in Ioi (0 : ℝ), ∫ μ : ℝ, normalScaleJointSP ybar D μ h = 1 := by
  simp_rw [normalScaleJointSP, integral_const_mul, normalScale_sp_normalization ybar hD]
  field_simp [abs_ne_zero.mpr hD, Real.pi_pos.ne']

/-- Marginal SP prior for $h$ at $\hat{D} = \sqrt{2 / h_0}$ is $\mathrm{Gamma}(1/2, 1/(2h_0))$. -/
theorem normalScaleJointSP_marginal_h (ybar : ℝ) {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : 0 < h) :
    ∫ μ : ℝ, normalScaleJointSP ybar (√(2 / h₀)) μ h = gammaPDFReal (1 / 2) (1 / (2 * h₀)) h := by
  simp_rw [show ∀ μ : ℝ, normalScaleJointSP ybar (√(2 / h₀)) μ h =
      (|√(2 / h₀)| / (2 * π) * exp (-h / (2 * h₀))) * exp (-h * (μ - ybar) ^ 2) from fun μ ↦ by
        rw [normalScaleJointSP, mul_assoc, ← Real.exp_add]; congr 2
        rw [Real.sq_sqrt (by positivity)]; field_simp [hh₀.ne']; ring,
    integral_const_mul, integral_exp_neg_mul_sq_sub]
  rw [abs_of_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hh₀)), gammaPDFReal, ite_eq_left hh.le,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, show -(1 / (2 * h₀) * h) = -h / (2 * h₀) by ring,
    Real.sqrt_div zero_le_two, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.sqrt_pos.mpr hh₀).ne', (Real.sqrt_pos.mpr hh).ne']
  rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]

/-- Marginal SP prior for $\mu$ at $\hat{D} = \sqrt{2 / h_0}$ is
$\mathrm{Cauchy}(\bar{y}, 1/\sqrt{2h_0})$. -/
theorem normalScaleJointSP_marginal_μ (ybar μ : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∫ h in Ioi (0 : ℝ), normalScaleJointSP ybar (√(2 / h₀)) μ h =
      cauchyPDFReal ybar (NNReal.mk (√(2 * h₀))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _))) μ := by
  simp_rw [show ∀ h : ℝ, normalScaleJointSP ybar (√(2 / h₀)) μ h =
      (√(2 / h₀) / (2 * π)) * exp (-(((2 * h₀)⁻¹ + (μ - ybar) ^ 2) * h)) from fun h ↦ by
        rw [normalScaleJointSP, abs_of_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two hh₀))]
        congr 2; rw [Real.sq_sqrt (by positivity)]; field_simp [hh₀.ne']]
  rw [integral_const_mul, integral_exp_neg_mul_Ioi (by positivity), cauchyPDFReal_def]
  simp only [NNReal.coe_mk, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * h₀)]
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, add_comm (2 * h₀)⁻¹]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hh₀).ne', Real.pi_pos.ne']
  rw [Real.sq_sqrt zero_le_two]

/-- At $h_0 = 1$, the true marginal Cauchy scale $1/\sqrt{2h_0}$ differs from $\sqrt{2h_0}$ and
the two Cauchy densities disagree at $\mu = \bar{y}$. -/
theorem normalScaleJointSP_cauchy_scale_erratum :
    (√(2 * (1 : ℝ)))⁻¹ ≠ √(2 * (1 : ℝ)) ∧
      cauchyPDFReal 0 (NNReal.mk (√(2 * (1 : ℝ)))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _))) 0 ≠
        cauchyPDFReal 0 (NNReal.mk (√(2 * (1 : ℝ))) (Real.sqrt_nonneg _)) 0 := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have := congrArg (· * √2) (by simpa using heq : (√2)⁻¹ = √2)
    rw [inv_mul_cancel₀ h2, Real.mul_self_sqrt zero_le_two] at this; norm_num at this
  · simp only [cauchyPDFReal_def, mul_one, NNReal.coe_mk, sub_zero, zero_pow two_ne_zero, zero_add,
      inv_pow, Real.sq_sqrt zero_le_two, inv_inv] at heq
    have := congrArg (· * (π * √2)) heq
    field_simp [h2, Real.pi_pos.ne'] at this; nlinarith [Real.sq_sqrt zero_le_two]

/-- The intrinsic prior density $\pi^I(h)$ for the Normal scale hypothesis test. -/
def normalScaleIntrinsicPrior (h₀ h : ℝ) : ℝ :=
  (1 / (π * h₀)) * (h / h₀) ^ (-(1 : ℝ) / 2) / (h / h₀ + 1)

/-- Defining-integral derivation of the Normal scale intrinsic prior: for all $h_0, h > 0$,
$h^{-1} \mathbb{E}_{D \sim N(0, 2/h)}[B^N_{01}(D, 0)] = \pi^I(h)$. -/
theorem normalScaleIntrinsicPrior_eq_integral {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : 0 < h) :
    h⁻¹ * ∫ D : ℝ,
        bayesFactor (normalScaleMarginal₀ 1 h₀) (normalScaleMarginal₁ 1 1) ![D, 0] *
        gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D =
      normalScaleIntrinsicPrior h₀ h := by
  have hae : (fun D : ℝ ↦
      bayesFactor (normalScaleMarginal₀ 1 h₀) (normalScaleMarginal₁ 1 1) ![D, 0] *
        gaussianPDFReal 0 (NNReal.mk (2 / h) (div_nonneg zero_le_two hh.le)) D) =ᵐ[volume]
      fun D : ℝ ↦ ((√h₀ * √h) / (4 * π)) * (|D| * exp (-((h₀ + h) / 4) * D ^ 2)) := by
    have h0 : ∀ᵐ D : ℝ ∂volume, D ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [h0] with D hD
    have hy : (![D, 0] : Fin 2 → ℝ) 0 ≠ (![D, 0] : Fin 2 → ℝ) 1 := by simpa using hD
    rw [normalScale_mts_bf01_eq one_ne_zero hh₀ hy, gaussianPDFReal_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, div_one, one_mul, NNReal.coe_mk]
    rw [show √(2 * π * (2 / h)) = 2 * √π / √h by
        rw [show 2 * π * (2 / h) = 2 ^ 2 * (π / h) by ring, Real.sqrt_mul (sq_nonneg 2),
          Real.sqrt_sq zero_le_two, Real.sqrt_div Real.pi_pos.le]; ring,
      show -D ^ 2 / (2 * (2 / h)) = -h * D ^ 2 / 4 by field_simp [hh.ne']; ring,
      show exp (-((h₀ + h) / 4) * D ^ 2) = exp (-h₀ * D ^ 2 / 4) * exp (-h * D ^ 2 / 4) by
        rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hh).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_abs_mul_exp_neg_mul_sq (by positivity : 0 < (h₀ + h) / 4),
    normalScaleIntrinsicPrior, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hh.le]
  field_simp [hh₀.ne', hh.ne', Real.pi_pos.ne', (by positivity : 0 < h₀ + h).ne',
    (Real.sqrt_pos.mpr hh₀).ne', (Real.sqrt_pos.mpr hh).ne']
  rw [Real.sq_sqrt hh.le]; ring

/-- The intrinsic prior $\pi^I(h)$ coincides with $\mathrm{GB2}(1/2, 1/2, 1, h_0)$ on
$(0, \infty)$. -/
theorem normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal {h₀ h : ℝ}
    (hh₀ : 0 < h₀) (hh : 0 < h) :
    normalScaleIntrinsicPrior h₀ h = generalizedBetaPrimePDFReal (1 / 2) (1 / 2) 1 h₀ h := by
  rw [normalScaleIntrinsicPrior,
    generalizedBetaPrimePDFReal_of_pos (by norm_num) (by norm_num) zero_lt_one hh₀ hh,
    show beta (1 / 2) (1 / 2) = π by
      rw [beta, Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one,
        div_one, Real.mul_self_sqrt Real.pi_pos.le],
    show (1 / 2 : ℝ) * 1 - 1 = -(1 : ℝ) / 2 by norm_num,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    mul_comm h₀ π, add_comm 1 (h / h₀)]

/-- The intrinsic prior $\pi^I(h)$ integrates to `1` on $(0, \infty)$. -/
theorem integral_normalScaleIntrinsicPrior_eq_one {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∫ h in Ioi (0 : ℝ), normalScaleIntrinsicPrior h₀ h = 1 := by
  have hlint : ∫⁻ h, generalizedBetaPrimePDF (1 / 2) (1 / 2) 1 h₀ h = 1 := by
    simpa [generalizedBetaPrimeMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ]
      using (isProbabilityMeasure_generalizedBetaPrimeMeasure (by norm_num) (by norm_num)
        zero_lt_one hh₀).measure_univ
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ hh ↦ normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal hh₀ hh),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hh ↦ generalizedBetaPrimePDFReal_of_nonpos (not_lt.mp hh) _ _ _ _),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (generalizedBetaPrimePDFReal_nonneg _ _ _ _))
      (measurable_generalizedBetaPrimePDFReal _ _ _ _).aestronglyMeasurable]
  simp_rw [← generalizedBetaPrimePDF_eq_ofReal]; rw [hlint, ENNReal.toReal_one]

/-- At $p = q = 1/2$, scale $b = 2$, and $y = 2$, the normalized $\mathrm{GB2}(1/2, 1/2, 1, 2)$
density equals $(4\pi)^{-1}$, differing by the missing normalizing factor $1 / b$ from the
unnormalized formula $(\Gamma(1) / \Gamma(1/2)^2)(y/b)^{-1/2}(y/b + 1)^{-1} = (2\pi)^{-1}$. -/
theorem normalScale_sbeta2_density_erratum :
    generalizedBetaPrimePDFReal (1 / 2) (1 / 2) 1 2 2 = (4 * π)⁻¹ ∧
      (Real.Gamma (1 / 2 + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2))) *
        ((2 : ℝ) / 2) ^ ((1 / 2 : ℝ) - 1) / ((2 : ℝ) / 2 + 1) ^ ((1 / 2 : ℝ) + 1 / 2) =
        (2 * π)⁻¹ ∧
      generalizedBetaPrimePDFReal (1 / 2) (1 / 2) 1 2 2 ≠
        (Real.Gamma (1 / 2 + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2))) *
          ((2 : ℝ) / 2) ^ ((1 / 2 : ℝ) - 1) / ((2 : ℝ) / 2 + 1) ^ ((1 / 2 : ℝ) + 1 / 2) := by
  have h1 : generalizedBetaPrimePDFReal (1 / 2) (1 / 2) 1 2 2 = (4 * π)⁻¹ := by
    rw [← normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal zero_lt_two zero_lt_two,
      normalScaleIntrinsicPrior]
    norm_num; ring
  have h2 : (Real.Gamma (1 / 2 + 1 / 2) / (Real.Gamma (1 / 2) * Real.Gamma (1 / 2))) *
      ((2 : ℝ) / 2) ^ ((1 / 2 : ℝ) - 1) / ((2 : ℝ) / 2 + 1) ^ ((1 / 2 : ℝ) + 1 / 2) =
      (2 * π)⁻¹ := by
    norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]; ring
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have := inv_injective heq
  linarith [Real.pi_pos]

/-! ### 2. Chapter 5, §5.2.1--§5.2.2 (Normal Mean, Known Variance), Theorem 3.3.1 (Theorem 3.1),
and §9.1 -/

/-- The i.i.d. Normal likelihood with mean `μ` and standard deviation `σ₀`. -/
def normalMeanLik {n : ℕ} (σ₀ : ℝ) (y : Fin n → ℝ) (μ : ℝ) : ℝ :=
  ∏ i, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) (y i)

/-- Null marginal $m_0(\mathbf{y}) = f(\mathbf{y} \mid \mu_0, \sigma_0^2)$. -/
def normalMeanMarginal₀ {n : ℕ} (μ₀ σ₀ : ℝ) (y : Fin n → ℝ) : ℝ := normalMeanLik σ₀ y μ₀

/-- Alternative marginal $m_1(\mathbf{y}) = \int f(\mathbf{y} \mid \mu, \sigma_0^2)\,d\mu$. -/
def normalMeanMarginal₁ {n : ℕ} (σ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  marginal volume (normalMeanLik σ₀) (fun _ ↦ 1) y

/-- Single-observation null density $m_0(y) = N(y \mid \mu_0, \sigma_0^2)$. -/
def normalMeanSingleM₀ (μ₀ σ₀ y : ℝ) : ℝ := gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y

/-- Single-observation alternative marginal $m_1(y) = \int N(y \mid \mu, \sigma_0^2)\,d\mu$. -/
def normalMeanSingleM₁ (σ₀ y : ℝ) : ℝ :=
  marginal volume (fun y μ ↦ gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y) (fun _ ↦ 1) y

/-- The single-observation alternative marginal equals `1` for every `σ₀ ≠ 0`. -/
theorem normalMeanSingleM₁_eq_one {σ₀ : ℝ} (hσ : σ₀ ≠ 0) (y : ℝ) : normalMeanSingleM₁ σ₀ y = 1 := by
  rw [normalMeanSingleM₁, marginal_def]
  simp_rw [show ∀ μ : ℝ, gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y * 1 =
    gaussianPDFReal y (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) μ from fun μ ↦ by
      simp only [gaussianPDFReal_def, mul_one]; congr 2; ring]
  exact integral_gaussianPDFReal_eq_one y (nnreal_sq_ne_zero hσ)

/-- Single-observation Bayes factor $B^N_{01}(y) = N(y \mid \mu_0, \sigma_0^2)$. -/
theorem normalMeanSingle_bf01_eq (μ₀ : ℝ) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) (y : ℝ) :
    bayesFactor (normalMeanSingleM₀ μ₀ σ₀) (normalMeanSingleM₁ σ₀) y =
      gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y := by
  rw [bayesFactor_def, normalMeanSingleM₁_eq_one hσ y, div_one, normalMeanSingleM₀]

/-- Full-sample alternative marginal $m_1(\mathbf{y})$ for $n \ge 1, \sigma_0 > 0$. -/
theorem normalMeanMarginal₁_eq {n : ℕ} (hn : 1 ≤ n) {σ₀ : ℝ} (hσ : 0 < σ₀) (y : Fin n → ℝ) :
    normalMeanMarginal₁ σ₀ y = (2 * π * σ₀ ^ 2) ^ (-(n : ℝ) / 2) *
      exp (-sampleSumSqDev y / (2 * σ₀ ^ 2)) * √(2 * π * σ₀ ^ 2 / (n : ℝ)) := by
  rw [normalMeanMarginal₁, marginal_def]
  simp_rw [show ∀ μ : ℝ, normalMeanLik σ₀ y μ * 1 =
      ((2 * π * σ₀ ^ 2) ^ (-(n : ℝ) / 2) * exp (-sampleSumSqDev y / (2 * σ₀ ^ 2))) *
        exp (-((n : ℝ) / (2 * σ₀ ^ 2)) * (μ - sampleMean y) ^ 2) from fun μ ↦ by
      rw [mul_one, normalMeanLik, prod_gaussianPDFReal_eq (nnreal_sq_ne_zero hσ.ne'),
        sum_sq_sub_fin_eq y μ]; simp only [NNReal.coe_mk]
      rw [show -(sampleSumSqDev y + (n : ℝ) * (sampleMean y - μ) ^ 2) / (2 * σ₀ ^ 2) =
          -sampleSumSqDev y / (2 * σ₀ ^ 2) +
            -((n : ℝ) / (2 * σ₀ ^ 2)) * (μ - sampleMean y) ^ 2 by ring,
        Real.exp_add]; ring, integral_const_mul, integral_exp_neg_mul_sq_sub]
  congr 2; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hσ.ne']

/-- Full-sample Bayes factor $B^N_{10}(\mathbf{y})$. -/
theorem normalMean_bf10_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (y : Fin n → ℝ) :
    bayesFactor (normalMeanMarginal₁ σ₀) (normalMeanMarginal₀ μ₀ σ₀) y =
      (√(2 * π) * σ₀ / √(n : ℝ)) * exp ((n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [bayesFactor_def, normalMeanMarginal₁_eq hn hσ y, normalMeanMarginal₀, normalMeanLik,
    prod_gaussianPDFReal_eq (nnreal_sq_ne_zero hσ.ne'), sum_sq_sub_fin_eq y μ₀]
  simp only [NNReal.coe_mk]
  rw [show -(sampleSumSqDev y + (n : ℝ) * (sampleMean y - μ₀) ^ 2) / (2 * σ₀ ^ 2) =
      -sampleSumSqDev y / (2 * σ₀ ^ 2) +
        -((n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) by ring,
    Real.exp_add, Real.exp_neg, Real.sqrt_div (by positivity : 0 ≤ 2 * π * σ₀ ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le]
  field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 2 * π * σ₀ ^ 2) _).ne',
    (Real.exp_pos _).ne']

/-- Gaussian convolution identity for the Normal mean Expected IBF:
$\int N(y \mid \mu_0, \sigma_0^2) N(y \mid \mu, \sigma_0^2)\,dy =
N(\mu \mid \mu_0, 2\sigma_0^2)$. -/
theorem normalMean_eibf_convolution (μ₀ μ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ∫ y : ℝ, gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y *
        gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y =
      gaussianPDFReal μ₀ (NNReal.mk (2 * σ₀ ^ 2) (by positivity)) μ := by
  have hcongr : ∀ y : ℝ, gaussianPDFReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y *
      gaussianPDFReal μ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) y =
      ((2 * π * σ₀ ^ 2)⁻¹ * exp (-(μ - μ₀) ^ 2 / (4 * σ₀ ^ 2))) *
        exp (-(1 / σ₀ ^ 2) * (y - (μ₀ + μ) / 2) ^ 2) := fun y ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_mk]
    have hinv : (√(2 * π * σ₀ ^ 2))⁻¹ * (√(2 * π * σ₀ ^ 2))⁻¹ = (2 * π * σ₀ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : exp (-(y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) * exp (-(y - μ) ^ 2 / (2 * σ₀ ^ 2)) =
        exp (-(μ - μ₀) ^ 2 / (4 * σ₀ ^ 2)) * exp (-(1 / σ₀ ^ 2) * (y - (μ₀ + μ) / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
    calc (√(2 * π * σ₀ ^ 2))⁻¹ * exp (-(y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) *
          ((√(2 * π * σ₀ ^ 2))⁻¹ * exp (-(y - μ) ^ 2 / (2 * σ₀ ^ 2)))
        = ((√(2 * π * σ₀ ^ 2))⁻¹ * (√(2 * π * σ₀ ^ 2))⁻¹) *
            (exp (-(y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) * exp (-(y - μ) ^ 2 / (2 * σ₀ ^ 2))) := by ring
      _ = (2 * π * σ₀ ^ 2)⁻¹ * (exp (-(μ - μ₀) ^ 2 / (4 * σ₀ ^ 2)) *
            exp (-(1 / σ₀ ^ 2) * (y - (μ₀ + μ) / 2) ^ 2)) := by rw [hinv, hexp]
      _ = _ := by ring
  simp_rw [hcongr]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, show π / (1 / σ₀ ^ 2) = π * σ₀ ^ 2 by field_simp [hσ.ne'],
    show 2 * π * (2 * σ₀ ^ 2) = 2 ^ 2 * (π * σ₀ ^ 2) by ring,
    show 2 * (2 * σ₀ ^ 2) = 4 * σ₀ ^ 2 by ring, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq zero_le_two]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < π * σ₀ ^ 2)).ne']
  rw [Real.sq_sqrt (by positivity)]

/-- Expected Intrinsic Bayes Factor $B^{EI}_{10}(\mathbf{y})$ for the Normal mean test. -/
def normalMeanEIBF10 {n : ℕ} (μ₀ σ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (normalMeanMarginal₁ σ₀) (normalMeanMarginal₀ μ₀ σ₀) y *
    gaussianPDFReal μ₀ (NNReal.mk (2 * σ₀ ^ 2) (by positivity)) (sampleMean y)

/-- Exact Expected Intrinsic Bayes Factor
$B^{EI}_{10} = (2n)^{-1/2}\exp((n - 1/2)(\bar{y} - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanEIBF10_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (y : Fin n → ℝ) :
    normalMeanEIBF10 μ₀ σ₀ y = (√(2 * (n : ℝ)))⁻¹ *
      exp (((n : ℝ) - 1 / 2) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [normalMeanEIBF10, normalMean_bf10_eq hn μ₀ hσ y, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, show 2 * π * (2 * σ₀ ^ 2) = 2 * (2 * π) * σ₀ ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * (2 * π)), Real.sqrt_mul zero_le_two,
    Real.sqrt_sq hσ.le,
    show exp (((n : ℝ) - 1 / 2) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) =
      exp ((n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) *
        exp (-(sampleMean y - μ₀) ^ 2 / (2 * (2 * σ₀ ^ 2))) by
      rw [← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', hσ.ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).ne',
    (Real.sqrt_pos.mpr zero_lt_two).ne']

private lemma normalMeanSingle_bf01_le (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (y : ℝ) :
    bayesFactor (normalMeanSingleM₀ μ₀ σ₀) (normalMeanSingleM₁ σ₀) y ≤ (√(2 * π) * σ₀)⁻¹ := by
  rw [normalMeanSingle_bf01_eq μ₀ hσ.ne' y, gaussianPDFReal_def]
  simp only [NNReal.coe_mk, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le]
  simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    (by positivity : 0 ≤ (√(2 * π) * σ₀)⁻¹)

/-- Exact training-sample supremum
$\sup_{y \in \mathbb{R}} B^N_{01}(y) = (\sqrt{2\pi}\sigma_0)^{-1}$. -/
theorem normalMean_sSup_single_bf01 (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    sSup (bayesFactor (normalMeanSingleM₀ μ₀ σ₀) (normalMeanSingleM₁ σ₀) '' Set.univ) =
      (√(2 * π) * σ₀)⁻¹ :=
  sSup_image_eq_of_le_of_mem (fun y _ ↦ normalMeanSingle_bf01_le μ₀ hσ y) (x₀ := μ₀) trivial <| by
    rw [normalMeanSingle_bf01_eq μ₀ hσ.ne' μ₀, gaussianPDFReal_def]
    simp [Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le]

/-- Theoretical IBF upper bound $\overline{B}^I_{10}(\mathbf{y})$ for the Normal mean test with
known variance. -/
def normalMeanIbfUpperBound {n : ℕ} (μ₀ σ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (normalMeanMarginal₁ σ₀) (normalMeanMarginal₀ μ₀ σ₀) y *
    sSup (bayesFactor (normalMeanSingleM₀ μ₀ σ₀) (normalMeanSingleM₁ σ₀) '' Set.univ)

/-- Theoretical IBF lower bound $\underline{B}^I_{01}(\mathbf{y})$ for the Normal mean test with
known variance. -/
def normalMeanIbfLowerBound {n : ℕ} (μ₀ σ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (normalMeanMarginal₀ μ₀ σ₀) (normalMeanMarginal₁ σ₀) y *
    sInf (bayesFactor (normalMeanSingleM₁ σ₀) (normalMeanSingleM₀ μ₀ σ₀) '' Set.univ)

/-- Closed-form theoretical IBF upper bound
$\overline{B}^I_{10} = n^{-1/2}\exp(n(\bar{y} - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (y : Fin n → ℝ) :
    normalMeanIbfUpperBound μ₀ σ₀ y =
      (√(n : ℝ))⁻¹ * exp ((n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [normalMeanIbfUpperBound, normalMean_bf10_eq hn μ₀ hσ y, normalMean_sSup_single_bf01 μ₀ hσ]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne', hσ.ne',
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).ne']

/-- Closed-form theoretical IBF lower bound
$\underline{B}^I_{01} = \sqrt{n}\exp(-n(\bar{y} - \mu_0)^2 / (2\sigma_0^2))$. -/
theorem normalMeanIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀)
    (y : Fin n → ℝ) :
    normalMeanIbfLowerBound μ₀ σ₀ y =
      √(n : ℝ) * exp (-((n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2))) := by
  rw [normalMeanIbfLowerBound, sInf_bayesFactor_eq_inv_sSup ⟨0, trivial⟩ (fun d _ ↦ by
        rw [normalMeanSingle_bf01_eq μ₀ hσ.ne' d]
        exact gaussianPDFReal_pos μ₀ _ d (nnreal_sq_ne_zero hσ.ne'))
      ⟨_, by rintro _ ⟨d, _, rfl⟩; exact normalMeanSingle_bf01_le μ₀ hσ d⟩,
    bayesFactor_eq_inv, ← mul_inv, ← normalMeanIbfUpperBound,
    normalMeanIbfUpperBound_eq hn μ₀ hσ y, mul_inv, inv_inv, Real.exp_neg]

/-- Unconditional asymptotic superiority for the Normal mean test under $H_0$: for i.i.d.
$Y_1, \dots, Y_n \sim N(\mu_0, \sigma_0^2)$ and any nonnegative $p_n$,
$B^L_{01}(p_n(Y)) / \underline{B}^I_{01}(Y) \to 0$ in probability as $n \to \infty$. -/
theorem normalMean_theorem3_1 {μ₀ σ₀ : ℝ} (hσ : 0 < σ₀)
    (p : (n : ℕ) → (Fin n → ℝ) → ℝ) (hp : ∀ n y, 0 ≤ p n y) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ gaussianReal μ₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)))).real
        {y | ε ≤ sellkeLowerBound (p n y) / normalMeanIbfLowerBound μ₀ σ₀ y})
      atTop (𝓝 0) := by
  let v : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
  let ν : Measure ℝ := gaussianReal μ₀ v
  let P : (n : ℕ) → Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ ν)
  rw [Metric.tendsto_atTop]; intro δ hδ
  set M : ℝ := 2 / δ; have hM : 0 < M := div_pos zero_lt_two hδ
  refine ⟨max 1 (Nat.ceil ((ε⁻¹ * exp (M / 2)) ^ 2) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcoord : ∀ i : Fin n, MemLp (fun y : Fin n → ℝ ↦ y i) 2 (P n) := fun i ↦
    (memLp_id_gaussianReal 2 (μ := μ₀) (v := v)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have hbar_eq : (sampleMean : (Fin n → ℝ) → ℝ) = fun y ↦ (n : ℝ)⁻¹ * ∑ i, y i := by
    ext y; rw [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  have hbar_lp : MemLp (sampleMean : (Fin n → ℝ) → ℝ) 2 (P n) := by
    rw [hbar_eq]; exact (memLp_finsetSum Finset.univ (fun i _ ↦ hcoord i)).const_mul (n : ℝ)⁻¹
  have hbar_int : ∫ y, sampleMean y ∂(P n) = μ₀ := by
    have hcoord_int : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ∂(P n) = μ₀ := fun i ↦ by
      have hmap := (integral_map (μ := P n) (φ := Function.eval i) (f := id)
        (measurable_pi_apply i).aemeasurable measurable_id.aestronglyMeasurable).symm
      rw [(measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq] at hmap
      simpa [ν, integral_id_gaussianReal] using hmap
    rw [hbar_eq, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ ↦ (hcoord i).integrable one_le_two)]
    simp_rw [hcoord_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hn_pos.ne' μ₀
  have hvar : Var[(sampleMean : (Fin n → ℝ) → ℝ); P n] = σ₀ ^ 2 / (n : ℝ) := by
    have hvpi := variance_sum_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ x ↦ x)
      (fun _ ↦ memLp_id_gaussianReal 2 (μ := μ₀) (v := v))
    rw [show (∑ i : Fin n, fun y : Fin n → ℝ ↦ y i) = fun y ↦ ∑ i, y i by ext y; simp] at hvpi
    rw [hbar_eq, variance_const_mul, hvpi]
    simp only [ν, v, variance_fun_id_gaussianReal, NNReal.coe_mk, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  set f : (Fin n → ℝ) → ℝ := fun y ↦ (n : ℝ) * (sampleMean y - μ₀) ^ 2 / σ₀ ^ 2
  have hsqrt_gt : exp (M / 2) < ε * √(n : ℝ) := (inv_mul_lt_iff₀ hε).mp <| by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε⁻¹ * exp (M / 2))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt (Nat.le_ceil _) <| by
      have := le_trans (le_max_right 1 _) hn; exact_mod_cast (by omega : Nat.ceil _ < n))
  have hsub : {y : Fin n → ℝ | ε ≤ sellkeLowerBound (p n y) / normalMeanIbfLowerBound μ₀ σ₀ y} ⊆
      {y : Fin n → ℝ | M ≤ f y} := fun y hy ↦ by
    simp only [mem_ofPred_eq] at hy ⊢; have hlb := normalMeanIbfLowerBound_eq hn1 μ₀ hσ y
    have h0 : ε ≤ (normalMeanIbfLowerBound μ₀ σ₀ y)⁻¹ := le_trans hy <| by
      rw [div_eq_mul_inv]; simpa using mul_le_mul_of_nonneg_right
        (sellkeLowerBound_le_one (hp n y)) (inv_nonneg.mpr (hlb ▸ by positivity))
    rw [hlb, mul_inv, Real.exp_neg, inv_inv, ← div_eq_inv_mul,
      show (n : ℝ) * (sampleMean y - μ₀) ^ 2 / (2 * σ₀ ^ 2) = f y / 2 by simp only [f]; ring] at h0
    linarith [Real.exp_lt_exp.mp (lt_of_lt_of_le hsqrt_gt ((le_div_iff₀ (by positivity)).mp h0))]
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ by positivity)
    (((hbar_lp.sub (memLp_const μ₀)).integrable_sq.const_mul (n : ℝ)).div_const (σ₀ ^ 2)) M
  have hint_eq : ∫ y, ((n : ℝ) * ((sampleMean y - μ₀) ^ 2) / σ₀ ^ 2) ∂(P n) = 1 := by
    rw [integral_div, integral_const_mul, ← hbar_int,
      ← variance_eq_integral hbar_lp.aestronglyMeasurable.aemeasurable, hvar]
    field_simp [hn_pos.ne', hσ.ne']
  simp only [Pi.sub_apply] at hm
  rw [hint_eq] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans ((le_div_iff₀' hM).mpr hm)) <| by
    rw [show 1 / M = δ / 2 by simp [M]]; exact half_lt_self hδ

/-- Ghosh--Samanta Bayes factor $B^{GS}_{10}(\mathbf{y}) = B^N_{01}(0) B^N_{10}(\mathbf{y})$. -/
def normalMeanGS10 {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  bayesFactor (normalMeanSingleM₀ 0 1) (normalMeanSingleM₁ 1) 0 *
    bayesFactor (normalMeanMarginal₁ 1) (normalMeanMarginal₀ 0 1) y

/-- Equivalence of the Ghosh--Samanta Bayes factor and the theoretical IBF upper bound for the
standard Normal mean test: $B^{GS}_{10}(\mathbf{y}) = \overline{B}^I_{10}(\mathbf{y})$. -/
theorem normalMeanGS10_eq_ibfUpperBound {n : ℕ} (y : Fin n → ℝ) :
    normalMeanGS10 y = normalMeanIbfUpperBound 0 1 y := by
  rw [normalMeanGS10, normalMeanIbfUpperBound, normalMean_sSup_single_bf01 0 zero_lt_one,
    normalMeanSingle_bf01_eq 0 one_ne_zero 0, gaussianPDFReal_def]; simp [mul_comm]

/-- At $n = 2$, the alternative marginal at $(0, 0)$ equals $(2\sqrt{\pi})^{-1} \neq 1$, showing
that $m_1(\mathbf{y}) = 1$ holds only for $n = 1$. -/
theorem normalMean_gs_m1_erratum :
    normalMeanMarginal₁ 1 (![0, 0] : Fin 2 → ℝ) = (2 * √π)⁻¹ ∧
      normalMeanMarginal₁ 1 (![0, 0] : Fin 2 → ℝ) ≠ 1 := by
  have hval : normalMeanMarginal₁ 1 (![0, 0] : Fin 2 → ℝ) = (2 * √π)⁻¹ := by
    rw [normalMeanMarginal₁_eq (n := 2) (by omega) zero_lt_one,
      show sampleSumSqDev (![0, 0] : Fin 2 → ℝ) = 0 by rw [sampleSumSqDev_fin_two]; norm_num]
    norm_num [show 2 * π / 2 = π by ring]; rw [Real.rpow_neg_one]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; exact Real.sq_sqrt Real.pi_pos.le
  refine ⟨hval, fun heq ↦ ?_⟩
  have hpi1 : (1 : ℝ) < √π :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have := congrArg (· * (2 * √π)) (hval ▸ heq)
  rw [inv_mul_cancel₀ (by positivity), one_mul] at this; linarith

/-- At $n = 2$ and $y = (0, 0)$, the true Ghosh--Samanta Bayes factor $B^{GS}_{10}(0, 0)$ equals
$1 / \sqrt{2}$, differing from $(\sqrt{2\pi})^{n - 1} \exp(\sum y_i^2 / 2) = \sqrt{2\pi}$. -/
theorem normalMean_gs_bf10_erratum :
    normalMeanGS10 (![0, 0] : Fin 2 → ℝ) = (√2)⁻¹ ∧
      normalMeanGS10 (![0, 0] : Fin 2 → ℝ) ≠ √(2 * π) := by
  have hval : normalMeanGS10 (![0, 0] : Fin 2 → ℝ) = (√2)⁻¹ := by
    rw [normalMeanGS10_eq_ibfUpperBound, normalMeanIbfUpperBound_eq (by omega) 0 zero_lt_one]
    simp
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  have hmul := congrArg (· * √2) heq
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', ← Real.sqrt_mul (by positivity),
    show 2 * π * 2 = 4 * π by ring] at hmul
  have hsq := congrArg (· ^ 2) hmul
  rw [one_pow, Real.sq_sqrt (by positivity)] at hsq
  linarith [Real.two_le_pi]

/-! ### 3. Chapter 5, §5.2.3: Normal Mean Hypothesis Test with Unknown Variance -/

/-- Null marginal $m_0(\mathbf{y}) = \int_0^\infty f(\mathbf{y} \mid \mu_0, \sigma^2)\sigma^{-1}
\,d\sigma$ for the Normal mean test with unknown variance. -/
def normalMeanUnkVarMarginal₀ {n : ℕ} (μ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi (0 : ℝ), normalMeanLik σ y μ₀ * σ⁻¹

/-- Alternative marginal $m_1(\mathbf{y}) = \int_0^\infty \int_{-\infty}^\infty
f(\mathbf{y} \mid \mu, \sigma^2)\sigma^{-2}\,d\mu\,d\sigma$ for the Normal mean test with unknown
variance. -/
def normalMeanUnkVarMarginal₁ {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∫ σ in Ioi (0 : ℝ), ∫ μ : ℝ, normalMeanLik σ y μ * (σ ^ 2)⁻¹

/-- Closed-form null marginal $m_0(\mathbf{y})$ via the substitution $\eta = \sigma^{-2}$. -/
theorem normalMeanUnkVarMarginal₀_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {y : Fin n → ℝ}
    (hsum : 0 < ∑ i, (y i - μ₀) ^ 2) :
    normalMeanUnkVarMarginal₀ μ₀ y = (1 / 2) * (√(2 * π))⁻¹ ^ n * Real.Gamma ((n : ℝ) / 2) /
      ((∑ i, (y i - μ₀) ^ 2) / 2) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [normalMeanUnkVarMarginal₀, setIntegral_congr_fun measurableSet_Ioi
      (g := fun σ : ℝ ↦ (√(2 * π))⁻¹ ^ n *
        (σ ^ (-(2 * ((n : ℝ) / 2) + 1)) * exp (-((∑ i, (y i - μ₀) ^ 2) / 2) / σ ^ 2)))
      (fun σ hσ ↦ by
        dsimp only
        have hσ' : 0 < σ := hσ
        rw [normalMeanLik, prod_gaussianPDFReal_eq_inv_sqrt_pow]
        simp only [NNReal.coe_mk, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ'.le,
          mul_inv, mul_pow]
        rw [← inv_pow_mul_inv_eq_rpow n hσ', show -(∑ i, (y i - μ₀) ^ 2) / (2 * σ ^ 2) =
          -((∑ i, (y i - μ₀) ^ 2) / 2) / σ ^ 2 by ring]; ring),
    integral_const_mul, integral_rpow_neg_add_one_mul_exp_Ioi (by positivity) (by positivity)]
  ring

/-- Closed-form alternative marginal $m_1(\mathbf{y})$ via Gaussian integration in $\mu$ and
$\eta = \sigma^{-2}$. -/
theorem normalMeanUnkVarMarginal₁_eq {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ}
    (hS : 0 < sampleSumSqDev y) :
    normalMeanUnkVarMarginal₁ y = (1 / (2 * √(n : ℝ))) * (√(2 * π))⁻¹ ^ (n - 1) *
      Real.Gamma ((n : ℝ) / 2) / (sampleSumSqDev y / 2) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [normalMeanUnkVarMarginal₁, setIntegral_congr_fun measurableSet_Ioi
      (g := fun σ : ℝ ↦ ((√(n : ℝ))⁻¹ * (√(2 * π))⁻¹ ^ (n - 1)) *
        (σ ^ (-(2 * ((n : ℝ) / 2) + 1)) * exp (-(sampleSumSqDev y / 2) / σ ^ 2)))
      (fun σ hσ ↦ by
        dsimp only
        have hσ' : 0 < σ := hσ
        have hpow : (2 * π * σ ^ 2) ^ (-(n : ℝ) / 2) = (√(2 * π))⁻¹ ^ n * (σ⁻¹) ^ n := by
          rw [show -(n : ℝ) / 2 = (1 / 2 : ℝ) * (-(n : ℝ)) by ring,
            Real.rpow_mul (by positivity : 0 ≤ 2 * π * σ ^ 2), ← Real.sqrt_eq_rpow,
            Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ'.le,
            Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv,
            ← inv_pow, ← inv_pow]
        have hsq : √(2 * π * σ ^ 2 / (n : ℝ)) = √(2 * π) * σ / √(n : ℝ) := by
          rw [Real.sqrt_div (by positivity : 0 ≤ 2 * π * σ ^ 2),
            Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ'.le]
        rw [show (∫ μ : ℝ, normalMeanLik σ y μ * (σ ^ 2)⁻¹) =
              (σ ^ 2)⁻¹ * normalMeanMarginal₁ σ y by
            rw [normalMeanMarginal₁, marginal_def, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
          normalMeanMarginal₁_eq hn hσ' y, hpow, hsq,
          show -sampleSumSqDev y / (2 * σ ^ 2) = -(sampleSumSqDev y / 2) / σ ^ 2 by ring,
          ← inv_pow_mul_self_of_pos hn (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne',
          ← inv_pow_mul_inv_eq_rpow n hσ']
        field_simp [hσ'.ne', (Real.sqrt_pos.mpr hn_pos).ne']),
    integral_const_mul, integral_rpow_neg_add_one_mul_exp_Ioi (by positivity) (by positivity)]
  ring

/-- Minimal training sample ($n = 2$) marginals and Bayes factor $B^N_{01}(y_1, y_2)$ for the
Normal mean test with unknown variance. -/
theorem normalMeanUnkVar_mts_bf01_eq (μ₀ : ℝ) {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    normalMeanUnkVarMarginal₀ μ₀ y = (2 * π * ((y 0 - μ₀) ^ 2 + (y 1 - μ₀) ^ 2))⁻¹ ∧
      normalMeanUnkVarMarginal₁ y = (√π * (y 0 - y 1) ^ 2)⁻¹ ∧
      bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ y =
        (y 0 - y 1) ^ 2 / (2 * √π * ((y 0 - μ₀) ^ 2 + (y 1 - μ₀) ^ 2)) := by
  have hS : 0 < sampleSumSqDev y := by
    rw [sampleSumSqDev_fin_two]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) zero_lt_two
  have hsum : 0 < ∑ i, (y i - μ₀) ^ 2 := by
    rw [sum_sq_sub_fin_eq y μ₀]; positivity
  have heq : ∑ i, (y i - μ₀) ^ 2 = (y 0 - μ₀) ^ 2 + (y 1 - μ₀) ^ 2 := Fin.sum_univ_two _
  have hm0 : normalMeanUnkVarMarginal₀ μ₀ y = (2 * π * ((y 0 - μ₀) ^ 2 + (y 1 - μ₀) ^ 2))⁻¹ := by
    rw [normalMeanUnkVarMarginal₀_eq (by omega) μ₀ hsum, heq]; norm_num [Real.Gamma_one]
    field_simp [Real.pi_pos.ne', (heq ▸ hsum).ne']
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]; ring
  have hm1 : normalMeanUnkVarMarginal₁ y = (√π * (y 0 - y 1) ^ 2)⁻¹ := by
    rw [normalMeanUnkVarMarginal₁_eq (by omega) hS, sampleSumSqDev_fin_two]
    norm_num [Real.Gamma_one]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', pow_ne_zero 2 (sub_ne_zero.mpr hy),
      (Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith [Real.sq_sqrt zero_le_two]
  refine ⟨hm0, hm1, ?_⟩
  rw [bayesFactor_def, hm0, hm1]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', Real.pi_pos.ne',
    (heq ▸ hsum).ne', pow_ne_zero 2 (sub_ne_zero.mpr hy)]; rw [Real.sq_sqrt Real.pi_pos.le]

private lemma normalMeanUnkVar_mts_ratio_le (μ₀ a b : ℝ) (hab : 0 < (a - μ₀) ^ 2 + (b - μ₀) ^ 2) :
    (a - b) ^ 2 / (2 * √π * ((a - μ₀) ^ 2 + (b - μ₀) ^ 2)) ≤ (√π)⁻¹ := by
  rw [div_le_iff₀ (by positivity)]
  have hc : (√π)⁻¹ * (2 * √π * ((a - μ₀) ^ 2 + (b - μ₀) ^ 2)) =
      2 * ((a - μ₀) ^ 2 + (b - μ₀) ^ 2) := by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  nlinarith [sq_nonneg ((a - μ₀) + (b - μ₀))]

private lemma normalMeanUnkVar_mts_bf01_bounds (μ₀ : ℝ) {y : Fin 2 → ℝ} (hy : y 0 ≠ y 1) :
    0 < bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ y ∧
      bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ y ≤ (√π)⁻¹ := by
  rw [(normalMeanUnkVar_mts_bf01_eq μ₀ hy).2.2]
  have hD : 0 < (y 0 - y 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
  have hden : 0 < (y 0 - μ₀) ^ 2 + (y 1 - μ₀) ^ 2 := by
    nlinarith [sq_nonneg (y 0 - μ₀ + (y 1 - μ₀))]
  exact ⟨div_pos hD (by positivity), normalMeanUnkVar_mts_ratio_le μ₀ (y 0) (y 1) hden⟩

/-- Exact minimal-training-sample supremum $\sup_{y_0 \neq y_1} B^N_{01}(y_0, y_1) =
(\sqrt{\pi})^{-1}$. -/
theorem normalMeanUnkVar_mts_sSup_bf01 (μ₀ : ℝ) :
    sSup (bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ ''
      {y : Fin 2 → ℝ | y 0 ≠ y 1}) = (√π)⁻¹ := by
  have hy0 : (![μ₀ + 1, μ₀ - 1] : Fin 2 → ℝ) 0 ≠ (![μ₀ + 1, μ₀ - 1] : Fin 2 → ℝ) 1 := by
    simp; linarith
  refine sSup_image_eq_of_le_of_mem (fun _ hy ↦ (normalMeanUnkVar_mts_bf01_bounds μ₀ hy).2) hy0 ?_
  rw [(normalMeanUnkVar_mts_bf01_eq μ₀ hy0).2.2]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring

/-- Closed-form supremum of $(y_1 - y_2)^2 / (2\sqrt{\pi}((y_1 - \mu_0)^2 + (y_2 - \mu_0)^2))$
over $(y_1, y_2) \neq (\mu_0, \mu_0)$. -/
theorem normalMeanUnkVar_mts_sSup_formula (μ₀ : ℝ) :
    sSup ((fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 / (2 * √π * ((p.1 - μ₀) ^ 2 + (p.2 - μ₀) ^ 2))) ''
      {p : ℝ × ℝ | p ≠ (μ₀, μ₀)}) = (√π)⁻¹ :=
  sSup_image_eq_of_le_of_mem (fun ⟨a, b⟩ hab ↦ normalMeanUnkVar_mts_ratio_le μ₀ a b <| by
      by_contra h0
      exact hab (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (b - μ₀)])))
        (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a - μ₀)])))))
    (x₀ := (μ₀ + 1, μ₀ - 1)) (fun h ↦ by linarith [congrArg Prod.fst h])
    (by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring)

/-- Theoretical IBF upper bound $\overline{B}^I_{10}(\mathbf{y})$ for the Normal mean test with
unknown variance. -/
def normalMeanUnkVarIbfUpperBound {n : ℕ} (μ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor normalMeanUnkVarMarginal₁ (normalMeanUnkVarMarginal₀ μ₀) y *
    sSup (bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ ''
      {d : Fin 2 → ℝ | d 0 ≠ d 1})

/-- Theoretical IBF lower bound $\underline{B}^I_{01}(\mathbf{y})$ for the Normal mean test with
unknown variance. -/
def normalMeanUnkVarIbfLowerBound {n : ℕ} (μ₀ : ℝ) (y : Fin n → ℝ) : ℝ :=
  bayesFactor (normalMeanUnkVarMarginal₀ μ₀) normalMeanUnkVarMarginal₁ y *
    sInf (bayesFactor normalMeanUnkVarMarginal₁ (normalMeanUnkVarMarginal₀ μ₀) ''
      {d : Fin 2 → ℝ | d 0 ≠ d 1})

/-- Closed-form theoretical IBF upper bound
$\overline{B}^I_{10} = \sqrt{2/n}(\sum(y_i - \mu_0)^2 / S^2)^{n/2}$. -/
theorem normalMeanUnkVarIbfUpperBound_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {y : Fin n → ℝ}
    (hS : 0 < sampleSumSqDev y) :
    normalMeanUnkVarIbfUpperBound μ₀ y =
      √(2 / (n : ℝ)) * ((∑ i, (y i - μ₀) ^ 2) / sampleSumSqDev y) ^ ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : 0 < ∑ i, (y i - μ₀) ^ 2 := by rw [sum_sq_sub_fin_eq y μ₀]; positivity
  have hne : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne'
  rw [normalMeanUnkVarIbfUpperBound, normalMeanUnkVar_mts_sSup_bf01 μ₀, bayesFactor_def,
    normalMeanUnkVarMarginal₁_eq hn hS, normalMeanUnkVarMarginal₀_eq hn μ₀ hsum]
  calc _ = ((1 / (2 * √(n : ℝ))) / (1 / 2) * ((√(2 * π))⁻¹ ^ (n - 1) / (√(2 * π))⁻¹ ^ n) *
          (√π)⁻¹) *
        (((∑ i, (y i - μ₀) ^ 2) / 2) ^ ((n : ℝ) / 2) / (sampleSumSqDev y / 2) ^ ((n : ℝ) / 2)) := by
        field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne',
          (Real.rpow_pos_of_pos (by positivity : 0 < sampleSumSqDev y / 2) _).ne',
          pow_ne_zero n (inv_ne_zero hne)]
    _ = _ := by
        rw [show (√(2 * π))⁻¹ ^ (n - 1) / (√(2 * π))⁻¹ ^ n = √(2 * π) by
            rw [← inv_pow_mul_self_of_pos hn hne,
              mul_div_cancel_left₀ _ (pow_ne_zero n (inv_ne_zero hne))],
          show (1 / (2 * √(n : ℝ))) / (1 / 2) * √(2 * π) * (√π)⁻¹ = √(2 / (n : ℝ)) by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne'],
          ← Real.div_rpow (by positivity) (by positivity),
          show ((∑ i, (y i - μ₀) ^ 2) / 2) / (sampleSumSqDev y / 2) =
            (∑ i, (y i - μ₀) ^ 2) / sampleSumSqDev y
            by ring]

/-- Closed-form theoretical IBF lower bound
$\underline{B}^I_{01} = \sqrt{n/2}(S^2 / \sum(y_i - \mu_0)^2)^{n/2}$. -/
theorem normalMeanUnkVarIbfLowerBound_eq {n : ℕ} (hn : 1 ≤ n) (μ₀ : ℝ) {y : Fin n → ℝ}
    (hS : 0 < sampleSumSqDev y) :
    normalMeanUnkVarIbfLowerBound μ₀ y =
      √((n : ℝ) / 2) * (sampleSumSqDev y / ∑ i, (y i - μ₀) ^ 2) ^ ((n : ℝ) / 2) := by
  have hsum : 0 < ∑ i, (y i - μ₀) ^ 2 := by rw [sum_sq_sub_fin_eq y μ₀]; positivity
  rw [normalMeanUnkVarIbfLowerBound, sInf_bayesFactor_eq_inv_sSup ⟨![1, 0], by simp⟩
      (fun _ hd ↦ (normalMeanUnkVar_mts_bf01_bounds μ₀ hd).1)
      ⟨(√π)⁻¹, by rintro _ ⟨_, hd, rfl⟩; exact (normalMeanUnkVar_mts_bf01_bounds μ₀ hd).2⟩,
    bayesFactor_eq_inv, ← mul_inv, ← normalMeanUnkVarIbfUpperBound,
    normalMeanUnkVarIbfUpperBound_eq hn μ₀ hS, mul_inv, ← Real.sqrt_inv, inv_div,
    ← Real.inv_rpow (by positivity), inv_div]

end Papers.arxiv_2402_06112
