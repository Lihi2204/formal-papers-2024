module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaoru Yoneda, Tsuyoshi Yoneda, "A
   sufficient condition for local limit theorem", arXiv:2412.15648,
   https://arxiv.org/abs/2412.15648. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_15648.LocalLimit

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Errata Counterexamples for the Unscaled and Unnormalized Claims

Constructs an explicit counterexample using the standard Gaussian density
`stdGaussianPDF = ProbabilityTheory.gaussianPDFReal 0 1` verifying all standing hypotheses of
Sections 1 and 2 of Yoneda–Yoneda, *A sufficient condition for local limit theorem*
(`arXiv:2412.15648`), and refuting three literal claims in `main.tex`:

1. `not_tendsto_key_lemma_unscaled`: Lemma 1 (`\label{key lemma}`, lines 394–398) omits the
   scale parameter `σ` from the limit characteristic function `e^{-σ γ y^2 / 2}` (writing
   `e^{-γ y^2 / 2}` instead), which fails for `σ = 2`, `γ = 1`.
2. `not_tendsto_main_thm_unnormalized` and `not_tendsto_main_thm_unnormalized_two`: Theorem 1
   (lines 382–390) writes `√(2π / γ) exp(-x^2 / (2γ))` instead of the normalized Gaussian limit
   `(√(2π σ γ))⁻¹ exp(-x^2 / (2 σ γ))`, failing already for `σ = 1, γ = 1` and `σ = 2, γ = 1`
   at `x = 0`.
3. `not_remark_step_bound_at_zero` and `not_remark_step_bound_pos`: the intermediate bound on
   line 488 omits the exponent `σ y^2`, failing near `y = 0` (`y = 0` and `y = 1 / 4`).

All proofs use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_15648.stdGaussianPDF`: standard normal density `gaussianPDFReal 0 1`.
* `Papers.arxiv_2412_15648.stdGaussianPDF_small_freq_bound` and
  `Papers.arxiv_2412_15648.stdGaussianPDF_high_freq_bound`: verify the small- and high-frequency
  hypotheses with `σ = 2`, `σ_- = 3 / 2`, `γ = 1`, `γ_- = 3 / 10`, `T = 1`, `C = 7 / 10`.
* `Papers.arxiv_2412_15648.scaledIterConv_stdGaussianPDF`: exact evaluation
  `scaledIterConv stdGaussianPDF σ N = gaussianPDFReal 0 (σ : ℝ≥0)` for all `σ ≥ 1`, `N ≥ 1`.
* `Papers.arxiv_2412_15648.not_tendsto_key_lemma_unscaled`,
  `Papers.arxiv_2412_15648.not_tendsto_main_thm_unnormalized`,
  `Papers.arxiv_2412_15648.not_tendsto_main_thm_unnormalized_two`,
  `Papers.arxiv_2412_15648.not_remark_step_bound_at_zero`, and
  `Papers.arxiv_2412_15648.not_remark_step_bound_pos`: formal counterexamples.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2412_15648

section StandardGaussianWitness

/-- The standard Gaussian probability density function `ProbabilityTheory.gaussianPDFReal 0 1`. -/
noncomputable def stdGaussianPDF : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1

/-- Definitional characterization of `stdGaussianPDF`. -/
theorem stdGaussianPDF_def : stdGaussianPDF = ProbabilityTheory.gaussianPDFReal 0 1 := by
  rw [stdGaussianPDF]

/-- Pointwise evaluation of `stdGaussianPDF`. -/
@[simp]
theorem stdGaussianPDF_apply (x : ℝ) :
    stdGaussianPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [stdGaussianPDF_def]

/-- `stdGaussianPDF` is everywhere nonnegative. -/
theorem stdGaussianPDF_nonneg : ∀ x : ℝ, 0 ≤ stdGaussianPDF x := by
  intro x
  rw [stdGaussianPDF_apply]
  exact ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

/-- `stdGaussianPDF` is Lebesgue integrable on `ℝ`. -/
theorem integrable_stdGaussianPDF : Integrable stdGaussianPDF := by
  rw [stdGaussianPDF_def]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

/-- `stdGaussianPDF` integrates to `1` over `ℝ`. -/
theorem integral_stdGaussianPDF : ∫ x : ℝ, stdGaussianPDF x = 1 := by
  simp_rw [stdGaussianPDF_apply]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- `stdGaussianPDF` has mean zero. -/
theorem integral_mul_stdGaussianPDF : ∫ x : ℝ, x * stdGaussianPDF x = 0 := by
  have h1 : ∫ x : ℝ, (x : ℝ) ∂gaussianReal 0 1 = 0 := ProbabilityTheory.integral_id_gaussianReal
  have h2 : ∫ x : ℝ, (x : ℝ) ∂gaussianReal 0 1 =
      ∫ x : ℝ, gaussianPDFReal 0 1 x • x :=
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have heq : (fun x : ℝ ↦ x * stdGaussianPDF x) =
      fun x : ℝ ↦ gaussianPDFReal 0 1 x • x := by
    ext x
    rw [stdGaussianPDF_apply, smul_eq_mul, mul_comm]
  rw [heq, ← h2, h1]

/-- The second-moment integrand `x^2 * stdGaussianPDF x` is integrable on `ℝ`. -/
theorem integrable_sq_mul_stdGaussianPDF :
    Integrable (fun x : ℝ ↦ x ^ 2 * stdGaussianPDF x) := by
  have hmem : MemLp id 2 (gaussianReal 0 1) := ProbabilityTheory.memLp_id_gaussianReal 2
  have hint : Integrable (fun x : ℝ ↦ (id x) ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
  have hiff := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) (one_ne_zero : (1 : ℝ≥0) ≠ 0) (g := fun x : ℝ ↦ x ^ 2)).mp hint
  simpa [stdGaussianPDF_apply, smul_eq_mul, mul_comm] using hiff

/-- `stdGaussianPDF` has unit second moment `γ = 1`. -/
theorem integral_sq_mul_stdGaussianPDF : ∫ x : ℝ, x ^ 2 * stdGaussianPDF x = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = (1 : ℝ≥0) := ProbabilityTheory.variance_id_gaussianReal
  have hmean : (gaussianReal 0 1)[id] = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hveq : Var[id; gaussianReal 0 1] =
      ∫ x : ℝ, (id x - (gaussianReal 0 1)[id]) ^ 2 ∂gaussianReal 0 1 :=
    ProbabilityTheory.variance_eq_integral aemeasurable_id
  have hsmul : ∫ x : ℝ, (x : ℝ) ^ 2 ∂gaussianReal 0 1 =
      ∫ x : ℝ, gaussianPDFReal 0 1 x • (x ^ 2) :=
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have heq : (fun x : ℝ ↦ x ^ 2 * stdGaussianPDF x) =
      fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x ^ 2) := by
    ext x
    rw [stdGaussianPDF_apply, smul_eq_mul, mul_comm]
  rw [heq, ← hsmul]
  simpa [hmean] using hveq.symm.trans hvar

/-- Characteristic function of the standard Gaussian density `stdGaussianPDF`. -/
theorem charFun_stdGaussianPDF (t : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) t =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hwd : (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) =
      gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      ProbabilityTheory.gaussianPDF_def]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [stdGaussianPDF_apply]
  rw [hwd, ProbabilityTheory.charFun_gaussianReal]
  simp

private theorem norm_charFun_stdGaussianPDF (t : ℝ) :
    ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ =
      Real.exp (-t ^ 2 / 2) := by
  rw [charFun_stdGaussianPDF (-t)]
  have harg : -((((-t : ℝ) : ℂ) ^ 2) / 2) = (((-t ^ 2 / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal]

/-- Small-frequency bound for `stdGaussianPDF` with `γ_- = 3 / 10` and `T = 1`. -/
theorem stdGaussianPDF_small_freq_bound :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ ^ 2 ≤
        1 - (3 / 10 : ℝ) * t ^ 2 := by
  intro t ht
  rw [norm_charFun_stdGaussianPDF, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (-t ^ 2 / 2) = -(t ^ 2) := by
    push_cast
    ring
  rw [h2, Real.exp_neg]
  have hadd : 1 + t ^ 2 ≤ Real.exp (t ^ 2) := by
    linarith [Real.add_one_le_exp (t ^ 2)]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hinv : (Real.exp (t ^ 2))⁻¹ ≤ (1 + t ^ 2)⁻¹ :=
    inv_anti₀ hpos hadd
  refine hinv.trans ?_
  rw [inv_le_iff_one_le_mul₀ hpos]
  have hu0 : 0 < t ^ 2 := sq_pos_of_pos ht.1
  have hu1 : t ^ 2 < 1 := by
    nlinarith [ht.1, ht.2]
  nlinarith

/-- High-frequency decay bound for `stdGaussianPDF` with `σ = 2`, `σ_- = 3 / 2`, `T = 1`,
and `C = 7 / 10`. -/
theorem stdGaussianPDF_high_freq_bound :
    ∀ t > (1 : ℝ),
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ ≤
        (7 / 10 : ℝ) / t ^ (1 / (3 / 2 : ℝ)) := by
  intro t ht
  rw [norm_charFun_stdGaussianPDF, show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg]
  have htexp : (1 / (3 / 2 : ℝ)) ≤ 1 := by norm_num
  have hrpow_le : t ^ (1 / (3 / 2 : ℝ)) ≤ t := by
    calc
      t ^ (1 / (3 / 2 : ℝ)) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le htexp
      _ = t := Real.rpow_one t
  have hexp_sum : 1 + t ^ 2 / 2 + t ^ 4 / 8 ≤ Real.exp (t ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := t ^ 2 / 2) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith [show (t ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 by ring]
  have hpoly : 10 / 7 * t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 8 := by
    have hs : 0 ≤ t - 1 := sub_nonneg.mpr ht.le
    set s := t - 1
    have ht_eq : t = 1 + s := by ring
    rw [ht_eq]
    nlinarith [sq_nonneg s, pow_nonneg hs 3, pow_nonneg hs 4]
  have hbound : 10 / 7 * t ^ (1 / (3 / 2 : ℝ)) ≤ Real.exp (t ^ 2 / 2) :=
    ((mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans hpoly).trans hexp_sum
  have hrpos : 0 < t ^ (1 / (3 / 2 : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans ht) _
  have hinv := inv_anti₀ (by positivity) hbound
  refine hinv.trans_eq ?_
  field_simp

/-- High-frequency decay bound for `stdGaussianPDF` with `σ = 1`, `σ_- = 5 / 6`, `T = 1`,
and `C = 7 / 10`. -/
theorem stdGaussianPDF_high_freq_bound_sigma_one :
    ∀ t > (1 : ℝ),
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ ≤
        (7 / 10 : ℝ) / t ^ (1 / (5 / 6 : ℝ)) := by
  intro t ht
  rw [norm_charFun_stdGaussianPDF, show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring, Real.exp_neg]
  have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
  have hrpow_nonneg : 0 ≤ t ^ (6 / 5 : ℝ) := Real.rpow_nonneg ht0 _
  have hpow5 : (t ^ (6 / 5 : ℝ)) ^ (5 : ℕ) = (t ^ 2) ^ (3 : ℕ) := by
    calc
      (t ^ (6 / 5 : ℝ)) ^ (5 : ℕ) = (t ^ (6 / 5 : ℝ)) ^ (5 : ℝ) := by norm_cast
      _ = t ^ ((6 / 5 : ℝ) * 5) := by rw [← Real.rpow_mul ht0]
      _ = t ^ ((2 : ℝ) * 3) := by norm_num
      _ = (t ^ (2 : ℝ)) ^ (3 : ℝ) := by rw [Real.rpow_mul ht0]
      _ = (t ^ 2) ^ (3 : ℕ) := by norm_cast
  have hw : 0 ≤ t ^ 2 - 1 := by nlinarith
  have hpow_le : (t ^ (6 / 5 : ℝ)) ^ (5 : ℕ) ≤ (3 / 5 * t ^ 2 + 2 / 5) ^ (5 : ℕ) := by
    rw [hpow5]
    set w := t ^ 2 - 1
    have hu : t ^ 2 = 1 + w := by ring
    rw [hu]
    nlinarith [sq_nonneg w, pow_nonneg hw 3, pow_nonneg hw 4, pow_nonneg hw 5]
  have hrpow_le : t ^ (1 / (5 / 6 : ℝ)) ≤ 3 / 5 * t ^ 2 + 2 / 5 := by
    rw [show (1 : ℝ) / (5 / 6 : ℝ) = 6 / 5 by norm_num]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow_le
  have hexp_sum : 1 + t ^ 2 / 2 + t ^ 4 / 8 ≤ Real.exp (t ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := t ^ 2 / 2) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith [show (t ^ 2 / 2) ^ 2 / 2 = t ^ 4 / 8 by ring]
  have hpoly : 10 / 7 * (3 / 5 * t ^ 2 + 2 / 5) ≤ 1 + t ^ 2 / 2 + t ^ 4 / 8 := by
    nlinarith [sq_nonneg (t ^ 2 - 10 / 7)]
  have hbound : 10 / 7 * t ^ (1 / (5 / 6 : ℝ)) ≤ Real.exp (t ^ 2 / 2) :=
    ((mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans hpoly).trans hexp_sum
  have hrpos : 0 < t ^ (1 / (5 / 6 : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans ht) _
  have hinv := inv_anti₀ (by positivity) hbound
  refine hinv.trans_eq ?_
  field_simp

end StandardGaussianWitness

section ExactScaledIterConv

/-- Exact characteristic function of `scaledIterConv stdGaussianPDF σ N` for `1 ≤ σ` and
`1 ≤ N`. -/
theorem charFun_scaledIterConv_stdGaussianPDF {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) (y : ℝ) :
    charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv stdGaussianPDF σ N x)) y =
      Complex.exp (-((σ : ℝ) * y ^ 2 / 2)) := by
  rw [charFun_scaledIterConv integrable_stdGaussianPDF stdGaussianPDF_nonneg hσ hN y,
    charFun_stdGaussianPDF, ← Complex.exp_nat_mul]
  congr 1
  have hsq_real : stepScale σ N ^ 2 = (σ : ℝ) / (N : ℝ) := stepScale_sq
  have hsq : (stepScale σ N : ℂ) ^ 2 = (σ : ℂ) / (N : ℂ) := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq_real
    simpa using hc
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  calc
    (N : ℂ) * -(((stepScale σ N : ℂ) * (y : ℂ)) ^ 2 / 2)
        = -(N : ℂ) * (((stepScale σ N : ℂ) ^ 2 * (y : ℂ) ^ 2) / 2) := by ring
    _ = -(N : ℂ) * ((((σ : ℂ) / (N : ℂ)) * (y : ℂ) ^ 2) / 2) := by rw [hsq]
    _ = -((σ : ℂ) * (y : ℂ) ^ 2 / 2) := by
        field_simp [hN0]

/-- Rescaling `stdGaussianPDF` by `stepScale σ N` yields the centered Gaussian density of
variance `σ / N`. -/
theorem scaleDensity_stdGaussianPDF {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) :
    scaleDensity stdGaussianPDF (stepScale σ N) =
      ProbabilityTheory.gaussianPDFReal 0 ((σ : ℝ≥0) / (N : ℝ≥0)) := by
  have hpos := stepScale_pos hσ hN
  ext x
  rw [scaleDensity_apply, stdGaussianPDF_apply,
    ProbabilityTheory.gaussianPDFReal_inv_mul hpos.ne' x, abs_of_pos hpos, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul, mul_zero]
  have hv_eq : (NNReal.mk (stepScale σ N ^ 2) (sq_nonneg _) * 1 : ℝ≥0) =
      (σ : ℝ≥0) / (N : ℝ≥0) := by
    ext
    simp [stepScale_sq]
  rw [hv_eq]

private theorem continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Continuous (ProbabilityTheory.gaussianPDFReal μ v) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  fun_prop

private theorem bddAbove_range_norm_gaussianPDFReal (v : ℝ≥0) :
    BddAbove (Set.range fun x : ℝ ↦ ‖ProbabilityTheory.gaussianPDFReal 0 v x‖) := by
  refine ⟨(√(2 * Real.pi * v))⁻¹, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 v x),
    ProbabilityTheory.gaussianPDFReal_def]
  have hneg : -(x - 0) ^ 2 / (2 * (v : ℝ)) ≤ 0 := by
    have hv : 0 ≤ (v : ℝ) := v.coe_nonneg
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc
    (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
        ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hneg) (by positivity)
    _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ := mul_one _

/-- Convolution of two positive-variance centered Gaussian densities equals the centered Gaussian
density with summed variance everywhere on `ℝ`. -/
theorem gaussianPDFReal_conv_gaussianPDFReal {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂ =
      ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) := by
  have hv₁₂ : v₁ + v₂ ≠ 0 := add_ne_zero.mpr (Or.inl hv₁)
  have h1_int := ProbabilityTheory.integrable_gaussianPDFReal 0 v₁
  have h2_int := ProbabilityTheory.integrable_gaussianPDFReal 0 v₂
  have hconv_meas : volume.withDensity (fun x ↦ ENNReal.ofReal
      ((ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) x)) := by
    have hconv_wd := MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
      (ProbabilityTheory.measurable_gaussianPDFReal 0 v₁)
      (ProbabilityTheory.measurable_gaussianPDFReal 0 v₂)
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 v₁)
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 v₂)
      (h1_int.ae_convolution_exists _ h2_int)
    rw [← hconv_wd]
    have hg1 : gaussianReal 0 v₁ =
        volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v₁ x) := by
      rw [gaussianReal_of_var_ne_zero 0 hv₁, gaussianPDF_def]
    have hg2 : gaussianReal 0 v₂ =
        volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v₂ x) := by
      rw [gaussianReal_of_var_ne_zero 0 hv₂, gaussianPDF_def]
    have hg12 : gaussianReal 0 (v₁ + v₂) =
        volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (v₁ + v₂) x) := by
      rw [gaussianReal_of_var_ne_zero 0 hv₁₂, gaussianPDF_def]
    rw [← hg1, ← hg2, ← hg12, ProbabilityTheory.gaussianReal_conv_gaussianReal, zero_add]
  have hLHS_sm : AEStronglyMeasurable
      (ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) volume :=
    h1_int.aestronglyMeasurable.convolution _ h2_int.aestronglyMeasurable
  have hrn1 : (volume.withDensity fun x ↦ ENNReal.ofReal
      ((ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) x)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal
        ((ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
          ProbabilityTheory.gaussianPDFReal 0 v₂) x) :=
    Measure.rnDeriv_withDensity₀ volume hLHS_sm.aemeasurable.ennreal_ofReal
  have hrn2 : (volume.withDensity fun x ↦ ENNReal.ofReal
      (ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) x)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) x) :=
    Measure.rnDeriv_withDensity volume
      (ProbabilityTheory.measurable_gaussianPDFReal 0 _).ennreal_ofReal
  have hofReal_ae : (fun x ↦ ENNReal.ofReal
      ((ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) x) := by
    rw [hconv_meas] at hrn1
    exact hrn1.symm.trans hrn2
  have hae : (ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) =ᵐ[volume]
      ProbabilityTheory.gaussianPDFReal 0 (v₁ + v₂) := by
    filter_upwards [hofReal_ae] with x hx
    have h1nn := convolution_mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 v₁)
      (ProbabilityTheory.gaussianPDFReal_nonneg 0 v₂) x
    have h2nn := ProbabilityTheory.gaussianPDFReal_nonneg 0 (v₁ + v₂) x
    have := congrArg ENNReal.toReal hx
    simpa [ENNReal.toReal_ofReal h1nn, ENNReal.toReal_ofReal h2nn] using this
  have hcont_lhs : Continuous
      (ProbabilityTheory.gaussianPDFReal 0 v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ]
        ProbabilityTheory.gaussianPDFReal 0 v₂) :=
    BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      (bddAbove_range_norm_gaussianPDFReal v₂) h1_int (continuous_gaussianPDFReal 0 v₂)
  exact (Continuous.ae_eq_iff_eq (μ := volume) hcont_lhs
    (continuous_gaussianPDFReal 0 (v₁ + v₂))).mp hae

private theorem iterConv_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ {k : ℕ}, 1 ≤ k →
      iterConv (ProbabilityTheory.gaussianPDFReal 0 v) k =
        ProbabilityTheory.gaussianPDFReal 0 ((k : ℝ≥0) * v)
  | 0, hk => by omega
  | 1, _ => by simp [iterConv_one]
  | k + 2, _ => by
    rw [iterConv_succ_of_pos _ (by omega), iterConv_gaussianPDFReal hv (k := k + 1) (by omega),
      gaussianPDFReal_conv_gaussianPDFReal (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hv) hv]
    congr 1
    push_cast
    ring

/-- For every `σ ≥ 1` and `N ≥ 1`, `scaledIterConv stdGaussianPDF σ N` equals the centered
Gaussian density of variance `σ` everywhere. -/
theorem scaledIterConv_stdGaussianPDF {σ N : ℕ} (hσ : 1 ≤ σ) (hN : 1 ≤ N) :
    scaledIterConv stdGaussianPDF σ N =
      ProbabilityTheory.gaussianPDFReal 0 (σ : ℝ≥0) := by
  have hv : (σ : ℝ≥0) / (N : ℝ≥0) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [scaledIterConv_def, scaleDensity_stdGaussianPDF hσ hN, iterConv_gaussianPDFReal hv hN]
  have hv_eq : (N : ℝ≥0) * ((σ : ℝ≥0) / (N : ℝ≥0)) = (σ : ℝ≥0) := by
    have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  rw [hv_eq]

end ExactScaledIterConv

section Counterexamples

/-- Refutation of Lemma 1 for `stdGaussianPDF` with `σ = 2` and `γ = 1`
when the scale factor `σ` is omitted from the target characteristic function `e^{-γ y^2 / 2}`. -/
theorem not_tendsto_key_lemma_unscaled :
    ¬ Tendsto
      (fun N : ℕ ↦ ∫ y : ℝ,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv stdGaussianPDF 2 N x))
            (-y) -
          Complex.exp (-(1 : ℝ) * y ^ 2 / 2)‖)
      atTop (𝓝 0) := by
  let c : ℝ := Real.sqrt (2 * Real.pi) - Real.sqrt Real.pi
  have hc_pos : 0 < c := by
    dsimp [c]
    exact sub_pos.mpr (Real.sqrt_lt_sqrt Real.pi_nonneg (by linarith [Real.pi_gt_three]))
  have hint_const : ∀ N : ℕ, 1 ≤ N →
      (∫ y : ℝ,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv stdGaussianPDF 2 N x))
            (-y) -
          Complex.exp (-(1 : ℝ) * y ^ 2 / 2)‖) = c := by
    intro N hN
    have heq : (fun y : ℝ ↦
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv stdGaussianPDF 2 N x))
            (-y) -
          Complex.exp (-(1 : ℝ) * y ^ 2 / 2)‖) =
        fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2) - Real.exp (-(1 : ℝ) * y ^ 2) := by
      ext y
      have hsub : charFun (volume.withDensity fun x ↦
            ENNReal.ofReal (scaledIterConv stdGaussianPDF 2 N x)) (-y) -
          Complex.exp (-(1 : ℝ) * y ^ 2 / 2) =
          (((Real.exp (-(1 : ℝ) * y ^ 2) - Real.exp (-(1 / 2 : ℝ) * y ^ 2) : ℝ) : ℂ)) := by
        rw [charFun_scaledIterConv_stdGaussianPDF (by omega) hN (-y), Complex.ofReal_sub,
          Complex.ofReal_exp, Complex.ofReal_exp]
        congr 2 <;> push_cast <;> ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hle : Real.exp (-(1 : ℝ) * y ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [heq, integral_sub (integrable_exp_neg_mul_sq (by norm_num))
      (integrable_exp_neg_mul_sq (by norm_num)),
      integral_gaussian (1 / 2 : ℝ), integral_gaussian (1 : ℝ)]
    have hdiv1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    have hdiv2 : Real.pi / (1 : ℝ) = Real.pi := by ring
    rw [hdiv1, hdiv2]
  intro htend
  have hev : (fun N : ℕ ↦
      ∫ y : ℝ,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (scaledIterConv stdGaussianPDF 2 N x))
            (-y) -
          Complex.exp (-(1 : ℝ) * y ^ 2 / 2)‖) =ᶠ[atTop] fun _ : ℕ ↦ c :=
    Filter.eventually_atTop.mpr ⟨1, hint_const⟩
  have hc_tend : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 0) := htend.congr' hev
  have hc0 : c = 0 := tendsto_const_nhds_iff.mp hc_tend
  linarith

/-- Refutation of Theorem 1 for `stdGaussianPDF` with `σ = 1` and `γ = 1` at `x = 0` when the
unnormalized factor `√(2π / γ)` is written instead of `(√(2π σ γ))⁻¹`. -/
theorem not_tendsto_main_thm_unnormalized :
    ¬ Tendsto (fun N : ℕ ↦ scaledIterConv stdGaussianPDF 1 N 0) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)))) := by
  have hev : (fun N : ℕ ↦ scaledIterConv stdGaussianPDF 1 N 0) =ᶠ[atTop]
      fun _ : ℕ ↦ (Real.sqrt (2 * Real.pi))⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    dsimp only
    rw [scaledIterConv_stdGaussianPDF (by omega) hN, ProbabilityTheory.gaussianPDFReal_def]
    simp
  intro htend
  have hc_tend := htend.congr' hev
  have heq : (Real.sqrt (2 * Real.pi))⁻¹ =
      Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)) :=
    tendsto_const_nhds_iff.mp hc_tend
  have hpi : 1 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hpi
  have hrhs : Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)) =
      Real.sqrt (2 * Real.pi) := by
    simp
  linarith

/-- Refutation of Theorem 1 for `stdGaussianPDF` with `σ = 2` and `γ = 1` at `x = 0` when both
`σ` and the reciprocal normalization are omitted. -/
theorem not_tendsto_main_thm_unnormalized_two :
    ¬ Tendsto (fun N : ℕ ↦ scaledIterConv stdGaussianPDF 2 N 0) atTop
      (𝓝 (Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)))) := by
  have hev : (fun N : ℕ ↦ scaledIterConv stdGaussianPDF 2 N 0) =ᶠ[atTop]
      fun _ : ℕ ↦ (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    dsimp only
    rw [scaledIterConv_stdGaussianPDF (by omega) hN, ProbabilityTheory.gaussianPDFReal_def]
    simp
  intro htend
  have hc_tend := htend.congr' hev
  have heq : (Real.sqrt (2 * Real.pi * 2))⁻¹ =
      Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)) :=
    tendsto_const_nhds_iff.mp hc_tend
  have hgt : 1 < Real.sqrt (2 * Real.pi * 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hinv_lt : (Real.sqrt (2 * Real.pi * 2))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hgt
  have hpi : 1 < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hrhs : Real.sqrt (2 * Real.pi / 1) * Real.exp (-(0 ^ 2) / (2 * 1)) =
      Real.sqrt (2 * Real.pi) := by
    simp
  linarith

/-- Refutation of the intermediate bound at `y = 0` with `γ_- = 3 / 10` when the exponent `σ y^2`
is omitted from the right-hand side `e^{-γ_- / 2}`. -/
theorem not_remark_step_bound_at_zero :
    ¬ (Real.exp (-((3 / 10 : ℝ) / 2)) ^ ((2 : ℝ) * 0 ^ 2) ≤
      Real.exp (-((3 / 10 : ℝ) / 2))) := by
  have hpow : Real.exp (-((3 / 10 : ℝ) / 2)) ^ ((2 : ℝ) * 0 ^ 2) = 1 := by
    rw [show (2 : ℝ) * 0 ^ 2 = 0 by norm_num, Real.rpow_zero]
  rw [hpow, not_le, Real.exp_lt_one_iff]
  norm_num

/-- Refutation of the intermediate bound for `stdGaussianPDF` at `y = 1 / 4` (`σ = 2`,
`γ_- = 3 / 10`) when the exponent `σ y^2` is omitted from `e^{-γ_- / 2}`. -/
theorem not_remark_step_bound_pos :
    ¬ ((sSup ((fun t : ℝ ↦
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ ^
          (1 / t ^ 2)) '' Set.Ioo (0 : ℝ) (1 / 4))) ^ ((2 : ℝ) * (1 / 4 : ℝ) ^ 2) ≤
      Real.exp (-((3 / 10 : ℝ) / 2))) := by
  have himg : ((fun t : ℝ ↦
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-t)‖ ^
        (1 / t ^ 2)) '' Set.Ioo (0 : ℝ) (1 / 4)) = {Real.exp (-1 / 2)} := by
    ext z
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, _⟩, rfl⟩
      rw [norm_charFun_stdGaussianPDF, ← Real.exp_mul]
      congr 1
      have htne : t ≠ 0 := ht0.ne'
      field_simp [htne]
    · rintro rfl
      refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [norm_charFun_stdGaussianPDF, ← Real.exp_mul]
      congr 1
      norm_num
  rw [himg, csSup_singleton, ← Real.exp_mul, not_le, Real.exp_lt_exp]
  norm_num

/-- Non-degenerate joint-inhabitation check: `stdGaussianPDF` satisfies all hypotheses of
`local_limit_tendstoUniformly_of_paper_freq` for `σ = 2`, `δ = 1 / 2`, `γ_- = 3 / 10`, `T = 1`,
yielding uniform convergence to `gaussianPDFReal 0 2`. -/
theorem local_limit_stdGaussianPDF :
    TendstoUniformly (scaledIterConv stdGaussianPDF 2)
      (ProbabilityTheory.gaussianPDFReal 0 ((2 : ℝ) * ∫ x, x ^ 2 * stdGaussianPDF x).toNNReal)
      atTop := by
  refine local_limit_tendstoUniformly_of_paper_freq (σ := 2) (by omega) (δ := 1 / 2)
    (by norm_num) (by norm_num) integrable_stdGaussianPDF stdGaussianPDF_nonneg
    integral_stdGaussianPDF integral_mul_stdGaussianPDF integrable_sq_mul_stdGaussianPDF
    (γ_ := 3 / 10) (T := 1) (by norm_num) fun t ht ↦ ?_
  have hpow :
      (1 : ℝ) ^ (1 / (((2 : ℕ) : ℝ) - 1 / 2)) * (1 - (3 / 10 : ℝ) * 1 ^ 2) = 7 / 10 := by
    norm_num
  have hsub : ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [hpow, hsub]
  exact stdGaussianPDF_high_freq_bound t ht

/-- Counterexample for `main.tex`:314 (`|\hat\rho(t)|^2 = (\hat\rho(t))^2`): for the centered
finite-variance asymmetric density `(1/3) N(-2, 1) + (2/3) N(1, 1)`, the characteristic function at
`t = 1` is non-real with nonzero imaginary part in its square, so
`(charFun μ 1)^2 ≠ ‖charFun μ 1‖^2`. -/
theorem not_charFun_sq_eq_norm_sq :
    let ρ : ℝ → ℝ := fun x ↦
      (1 / 3 : ℝ) * ProbabilityTheory.gaussianPDFReal (-2) 1 x +
        (2 / 3 : ℝ) * ProbabilityTheory.gaussianPDFReal 1 1 x
    Integrable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 ∧ ∫ x, x * ρ x = 0 ∧
      Integrable (fun x ↦ x ^ 2 * ρ x) ∧
      (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) 1) ^ 2 ≠
        ((‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) 1‖ ^ 2 : ℝ) : ℂ) := by
  intro ρ
  have hi1 : Integrable (ProbabilityTheory.gaussianPDFReal (-2) 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal (-2) 1
  have hi2 : Integrable (ProbabilityTheory.gaussianPDFReal 1 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 1 1
  have hρ_int : Integrable ρ := (hi1.const_mul _).add (hi2.const_mul _)
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ add_nonneg
    (mul_nonneg (by norm_num) (ProbabilityTheory.gaussianPDFReal_nonneg (-2) 1 x))
    (mul_nonneg (by norm_num) (ProbabilityTheory.gaussianPDFReal_nonneg 1 1 x))
  have hρ_mass : ∫ x, ρ x = 1 := by
    change ∫ x, (1 / 3 : ℝ) * ProbabilityTheory.gaussianPDFReal (-2) 1 x +
      (2 / 3 : ℝ) * ProbabilityTheory.gaussianPDFReal 1 1 x = 1
    rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (-2) one_ne_zero,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero]
    norm_num
  have hmean_term : ∀ m : ℝ,
      Integrable (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal m 1 x • x) ∧
      ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal m 1 x • x = m := by
    intro m
    have hmem : MemLp id 1 (gaussianReal m 1) :=
      ProbabilityTheory.memLp_id_gaussianReal' 1 (by simp)
    have hint1 : Integrable (fun x : ℝ ↦ x) (gaussianReal m 1) := hmem.integrable le_rfl
    have hint2 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x)).mp hint1
    have hval : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal m 1 x • x = m := by
      rw [← ProbabilityTheory.integral_gaussianReal_eq_integral_smul
        (μ := m) (one_ne_zero : (1 : ℝ≥0) ≠ 0), ProbabilityTheory.integral_id_gaussianReal]
    exact ⟨hint2, hval⟩
  have hρ_mean : ∫ x, x * ρ x = 0 := by
    have heq : (fun x : ℝ ↦ x * ρ x) = fun x ↦
        (1 / 3 : ℝ) * (ProbabilityTheory.gaussianPDFReal (-2) 1 x • x) +
          (2 / 3 : ℝ) * (ProbabilityTheory.gaussianPDFReal 1 1 x • x) := by
      ext x
      simp only [ρ, smul_eq_mul]
      ring
    rw [heq, integral_add ((hmean_term (-2)).1.const_mul _) ((hmean_term 1).1.const_mul _),
      integral_const_mul, integral_const_mul, (hmean_term (-2)).2, (hmean_term 1).2]
    norm_num
  have hvar_term : ∀ m : ℝ,
      Integrable (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gaussianPDFReal m 1 x) := by
    intro m
    have hmem : MemLp id 2 (gaussianReal m 1) := ProbabilityTheory.memLp_id_gaussianReal 2
    have hint1 : Integrable (fun x : ℝ ↦ (id x) ^ 2) (gaussianReal m 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
    have hint2 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m) (v := 1) one_ne_zero (g := fun x : ℝ ↦ x ^ 2)).mp hint1
    simpa [smul_eq_mul, mul_comm] using hint2
  have hρ_var : Integrable (fun x ↦ x ^ 2 * ρ x) := by
    have heq : (fun x : ℝ ↦ x ^ 2 * ρ x) = fun x ↦
        (1 / 3 : ℝ) * (x ^ 2 * ProbabilityTheory.gaussianPDFReal (-2) 1 x) +
          (2 / 3 : ℝ) * (x ^ 2 * ProbabilityTheory.gaussianPDFReal 1 1 x) := by
      ext x
      dsimp only [ρ]
      ring
    rw [heq]
    exact ((hvar_term (-2)).const_mul _).add ((hvar_term 1).const_mul _)
  refine ⟨hρ_int, hρ_nn, hρ_mass, hρ_mean, hρ_var, ?_⟩
  have hcf_term : ∀ m : ℝ,
      Integrable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I) *
        (ProbabilityTheory.gaussianPDFReal m 1 x : ℂ)) ∧
      (∫ x : ℝ, Complex.exp ((1 : ℝ) * x * Complex.I) *
        (ProbabilityTheory.gaussianPDFReal m 1 x : ℂ)) =
        Complex.exp (m * Complex.I - 1 / 2) := by
    intro m
    have him := ProbabilityTheory.integrable_gaussianPDFReal m 1
    have hint_c : Integrable (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I) *
        (ProbabilityTheory.gaussianPDFReal m 1 x : ℂ)) := by
      refine him.ofReal.mono' ?_ (.of_forall fun x ↦ ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable him.aestronglyMeasurable)
      · simp [Complex.norm_exp, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg m 1 x)]
    have hwd :
        (volume.withDensity fun x ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal m 1 x)) =
          gaussianReal m 1 := by
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m one_ne_zero,
        ProbabilityTheory.gaussianPDF_def]
    have hval : (∫ x : ℝ, Complex.exp ((1 : ℝ) * x * Complex.I) *
        (ProbabilityTheory.gaussianPDFReal m 1 x : ℂ)) =
        Complex.exp (m * Complex.I - 1 / 2) := by
      rw [← charFun_withDensity_ofReal him (ProbabilityTheory.gaussianPDFReal_nonneg m 1) 1, hwd,
        ProbabilityTheory.charFun_gaussianReal]
      simp
    exact ⟨hint_c, hval⟩
  have hcf_val : charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) 1 =
      Complex.exp (-((1 / 2 : ℝ) : ℂ)) *
        ((1 / 3 : ℂ) * Complex.exp (-2 * Complex.I) + (2 / 3 : ℂ) * Complex.exp Complex.I) := by
    rw [charFun_withDensity_ofReal hρ_int hρ_nn 1]
    have heq : (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I) * (ρ x : ℂ)) =
        fun x : ℝ ↦
          (1 / 3 : ℂ) * (Complex.exp ((1 : ℝ) * x * Complex.I) *
              (ProbabilityTheory.gaussianPDFReal (-2) 1 x : ℂ)) +
            (2 / 3 : ℂ) * (Complex.exp ((1 : ℝ) * x * Complex.I) *
              (ProbabilityTheory.gaussianPDFReal 1 1 x : ℂ)) := by
      ext x
      dsimp only [ρ]
      push_cast
      ring
    rw [heq, integral_add ((hcf_term (-2)).1.const_mul _) ((hcf_term 1).1.const_mul _),
      integral_const_mul, integral_const_mul, (hcf_term (-2)).2, (hcf_term 1).2]
    have he1 : Complex.exp ((-2 : ℝ) * Complex.I - 1 / 2) =
        Complex.exp (-((1 / 2 : ℝ) : ℂ)) * Complex.exp (-2 * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he2 : Complex.exp ((1 : ℝ) * Complex.I - 1 / 2) =
        Complex.exp (-((1 / 2 : ℝ) : ℂ)) * Complex.exp Complex.I := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he1, he2]
    ring
  let w : ℂ := (1 / 3 : ℂ) * Complex.exp (-2 * Complex.I) + (2 / 3 : ℂ) * Complex.exp Complex.I
  have hw_re : 0 < w.re := by
    have hre : w.re = (1 / 3 : ℝ) * Real.cos 2 + (2 / 3 : ℝ) * Real.cos 1 := by
      dsimp only [w]
      have hcos1 : (Complex.exp Complex.I).re = Real.cos 1 := by
        simpa using Complex.exp_ofReal_mul_I_re 1
      have hcos2 : (Complex.exp (-2 * Complex.I)).re = Real.cos (-2) := by
        have hcast : (-2 * Complex.I : ℂ) = (((-2 : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hcast, Complex.exp_ofReal_mul_I_re]
      rw [Complex.add_re, Complex.mul_re, Complex.mul_re, hcos2, hcos1, Real.cos_neg]
      norm_num
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hcos1 : 1 / 2 < Real.cos 1 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have hcos2 : -(1 / 2) < Real.cos 2 := by
      have hpi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      rw [← hpi3]
      exact Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hw_im : 0 < w.im := by
    have him : w.im = (2 * Real.sin 1 - Real.sin 2) / 3 := by
      dsimp only [w]
      have hsin1 : (Complex.exp Complex.I).im = Real.sin 1 := by
        simpa using Complex.exp_ofReal_mul_I_im 1
      have hsin2 : (Complex.exp (-2 * Complex.I)).im = Real.sin (-2) := by
        have hcast : (-2 * Complex.I : ℂ) = (((-2 : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hcast, Complex.exp_ofReal_mul_I_im]
      rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hsin2, hsin1, Real.sin_neg]
      norm_num
      ring
    have hs2 : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
      simpa using Real.sin_two_mul 1
    have him' : w.im = 2 * Real.sin 1 * (1 - Real.cos 1) / 3 := by
      rw [him, hs2]
      ring
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsin1_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith)
    have hcos1_lt : Real.cos 1 < 1 := by
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨zero_le_one, by linarith⟩
      have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      simpa [Real.cos_zero] using Real.strictAntiOn_cos h0_mem h1_mem zero_lt_one
    have hprod : 0 < 2 * Real.sin 1 * (1 - Real.cos 1) / 3 :=
      div_pos (mul_pos (mul_pos two_pos hsin1_pos) (sub_pos.mpr hcos1_lt)) three_pos
    exact him'.symm ▸ hprod
  intro h_eq
  have him_eq := congrArg Complex.im h_eq
  rw [hcf_val, Complex.ofReal_im] at him_eq
  have heq_sq : (Complex.exp (-((1 / 2 : ℝ) : ℂ)) * w) ^ 2 =
      ((Real.exp (-1) : ℝ) : ℂ) * w ^ 2 := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [heq_sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    sq, Complex.mul_im] at him_eq
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hw2_pos : 0 < w.im * w.re + w.re * w.im := by nlinarith
  nlinarith

/-- Counterexample for `main.tex`:471: on the admissible `stdGaussianPDF` parameters
`T = 1 < √e`, `γ_- = 3/10`, `σ_- = 1`, `C = T^(1/σ_-)(1 - γ_- T^2) = 7/10`, and `t = exp(1/2) > T`,
the paper's derivative formula `-d/dt (1/(σ_- t^2) log (t/C)) = -(C/(σ_- t^3))(1 - 2 log t)`
fails (`RHS = 0` while the true derivative is `-2 log (7/10) / exp (3/2) > 0`). -/
theorem not_freqEnvelope_deriv_claim :
    let T : ℝ := 1
    let γ_ : ℝ := 3 / 10
    let σ_ : ℝ := 1
    let C : ℝ := T ^ (1 / σ_) * (1 - γ_ * T ^ 2)
    let t : ℝ := Real.exp (1 / 2 : ℝ)
    0 < T ∧ T < Real.sqrt (Real.exp 1) ∧ 0 < γ_ ∧ γ_ < ∫ x, x ^ 2 * stdGaussianPDF x ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) T,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ^ 2 ≤
          1 - γ_ * s ^ 2) ∧
      (∀ s > T,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ≤
          C / s ^ (1 / σ_)) ∧
      T < t ∧
      deriv (fun u : ℝ ↦ -(1 / (σ_ * u ^ 2) * Real.log (u / C))) t ≠
        -(C / (σ_ * t ^ 3)) * (1 - 2 * Real.log t) := by
  intro T γ_ σ_ C t
  have hC_val : C = 7 / 10 := by
    dsimp [C, T, σ_, γ_]
    norm_num
  have hT_lt_sqrt_e : T < Real.sqrt (Real.exp 1) := by
    dsimp [T]
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hγ_lt : γ_ < ∫ x, x ^ 2 * stdGaussianPDF x := by
    rw [integral_sq_mul_stdGaussianPDF]
    norm_num [γ_]
  have hfreq : ∀ s > T,
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ≤
        C / s ^ (1 / σ_) := by
    intro s hs
    have hs1 : (1 : ℝ) < s := hs
    rw [hC_val, norm_charFun_stdGaussianPDF, show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring, Real.exp_neg]
    have hexp_sum : 1 + s ^ 2 / 2 + s ^ 4 / 8 ≤ Real.exp (s ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := s ^ 2 / 2) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
        Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
      linarith [show (s ^ 2 / 2) ^ 2 / 2 = s ^ 4 / 8 by ring]
    have hpoly : 10 / 7 * s ≤ 1 + s ^ 2 / 2 + s ^ 4 / 8 := by
      have hs0 : 0 ≤ s - 1 := sub_nonneg.mpr hs1.le
      set w := s - 1
      have hseq : s = 1 + w := by ring
      rw [hseq]
      nlinarith [sq_nonneg w, pow_nonneg hs0 3, pow_nonneg hs0 4]
    have hbound : 10 / 7 * s ≤ Real.exp (s ^ 2 / 2) := hpoly.trans hexp_sum
    have hspos : 0 < s := zero_lt_one.trans hs1
    have hinv := inv_anti₀ (by positivity) hbound
    refine hinv.trans_eq ?_
    simp only [σ_, div_one, Real.rpow_one]
    field_simp [hspos.ne']
  have hT_lt_t : T < t := by
    dsimp [T, t]
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  refine ⟨by norm_num [T], hT_lt_sqrt_e, by norm_num [γ_], hγ_lt,
    stdGaussianPDF_small_freq_bound, hfreq, hT_lt_t, ?_⟩
  have ht_pos : 0 < t := Real.exp_pos _
  have hC_pos : 0 < C := by rw [hC_val]; norm_num
  have hrhs : -(C / (σ_ * t ^ 3)) * (1 - 2 * Real.log t) = 0 := by
    simp [t, Real.log_exp]
  have hderiv : HasDerivAt (fun u : ℝ ↦ -(1 / (σ_ * u ^ 2) * Real.log (u / C)))
      (-(1 / t ^ 3) * (1 - 2 * (Real.log t - Real.log C))) t := by
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u / C)) (1 / t) t := by
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / C) (1 / C) t := (hasDerivAt_id t).div_const C
      have hcomp := (Real.hasDerivAt_log (div_pos ht_pos hC_pos).ne').comp t hdiv
      have heq : (t / C)⁻¹ * (1 / C) = 1 / t := by field_simp [ht_pos.ne', hC_pos.ne']
      exact heq ▸ hcomp
    have hpow : HasDerivAt (fun u : ℝ ↦ 1 / (σ_ * u ^ 2)) (-(2 / t ^ 3)) t := by
      have hden : HasDerivAt (fun u : ℝ ↦ σ_ * u ^ 2) (2 * t) t := by
        simpa [σ_] using (hasDerivAt_pow 2 t).const_mul 1
      convert (hasDerivAt_const t (1 : ℝ)).div hden
        (mul_ne_zero (by norm_num [σ_]) (pow_ne_zero 2 ht_pos.ne')) using 1
      dsimp [σ_]
      field_simp [ht_pos.ne']
      ring
    convert (hpow.mul hlog).neg using 1
    have ht_log : Real.log (t / C) = Real.log t - Real.log C :=
      Real.log_div ht_pos.ne' hC_pos.ne'
    rw [ht_log]
    dsimp [σ_]
    field_simp [ht_pos.ne']
    ring
  rw [hderiv.deriv, hrhs]
  have hlogt : Real.log t = 1 / 2 := by simp [t, Real.log_exp]
  rw [hlogt]
  have hlogC : Real.log C < 0 := Real.log_neg hC_pos (by rw [hC_val]; norm_num)
  have hval : -(1 / t ^ 3) * (1 - 2 * (1 / 2 - Real.log C)) = -(2 * Real.log C) / t ^ 3 := by
    ring
  rw [hval]
  exact (div_pos (by linarith) (pow_pos ht_pos 3)).ne'

/-- Counterexample for `main.tex`:497: for `stdGaussianPDF` (`γ = 1`) with `σ = 2`, `σ_- = 3/2`,
`T = 3/2 < √e`, `γ_- = 1/10`, `C = T^(1/σ_-)(1 - γ_- T^2) = (3/2)^(2/3)(31/40) > 1`, and
`y = 5`, all standing hypotheses of Sections 1–2 hold, `y = 5` lies strictly above `y₀`
(there exists `y₀ ∈ (√e, 5)` solving `ζ(y₀) = exp (-γ_- / 2)` and `5 > C^σ_- √e` with
`exp (-γ_- / 2) < freqEnvelope C σ_- 5 < 1`), yet both `(C / y^(1/σ_-))^(σ) > C y^(-(σ/σ_-))` and
`(|C / y|^(1/(σ_- y^2)))^(σ y^2) > C y^(-(σ/σ_-))`. -/
theorem not_tail_power_bound_claim :
    let σ : ℕ := 2
    let σ_ : ℝ := 3 / 2
    let T : ℝ := 3 / 2
    let γ_ : ℝ := 1 / 10
    let C : ℝ := T ^ (1 / σ_) * (1 - γ_ * T ^ 2)
    let y : ℝ := 5
    0 < T ∧ T < Real.sqrt (Real.exp 1) ∧ 0 < γ_ ∧ γ_ < ∫ x, x ^ 2 * stdGaussianPDF x ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) T,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ^ 2 ≤
          1 - γ_ * s ^ 2) ∧
      (∀ s > T,
        ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ≤
          C / s ^ (1 / σ_)) ∧
      1 < C ∧
      (∃ y₀ ∈ Set.Ioo (Real.sqrt (Real.exp 1)) y,
        Real.exp (-(1 / (σ_ * y₀ ^ 2)) * Real.log (y₀ / C)) = Real.exp (-γ_ / 2)) ∧
      Real.exp (1 / 2 + σ_ * Real.log C) < y ∧
      Real.exp (-γ_ / 2) < freqEnvelope C σ_ y ∧ freqEnvelope C σ_ y < 1 ∧
      ¬ (((C / y ^ (1 / σ_)) ^ (1 / y ^ 2)) ^ ((σ : ℝ) * y ^ 2) ≤
          C * y ^ (-((σ : ℝ) / σ_))) ∧
      ¬ ((|C / y| ^ (1 / (σ_ * y ^ 2))) ^ ((σ : ℝ) * y ^ 2) ≤
          C * y ^ (-((σ : ℝ) / σ_))) := by
  intro σ σ_ T γ_ C y
  have hC_eq : C = (3 / 2 : ℝ) ^ (2 / 3 : ℝ) * (31 / 40 : ℝ) := by
    dsimp [C, T, σ_, γ_]
    norm_num
  have hT_lt_sqrt_e : T < Real.sqrt (Real.exp 1) := by
    dsimp [T]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, div_one, one_pow] at hsum
    linarith
  have hγ_lt : γ_ < ∫ x, x ^ 2 * stdGaussianPDF x := by
    rw [integral_sq_mul_stdGaussianPDF]
    norm_num [γ_]
  have hsmall : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ^ 2 ≤
        1 - γ_ * s ^ 2 := by
    intro s hs
    rw [norm_charFun_stdGaussianPDF, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (-s ^ 2 / 2) = -(s ^ 2) := by
      push_cast
      ring
    rw [h2, Real.exp_neg]
    have hadd : 1 + s ^ 2 ≤ Real.exp (s ^ 2) := by
      linarith [Real.add_one_le_exp (s ^ 2)]
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hinv : (Real.exp (s ^ 2))⁻¹ ≤ (1 + s ^ 2)⁻¹ := inv_anti₀ hpos hadd
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hs_lt : s < 3 / 2 := hs.2
    have hs_sq_lt : s ^ 2 < 9 := by nlinarith [hs.1]
    have hs_sq_pos : 0 ≤ s ^ 2 := sq_nonneg s
    dsimp [γ_]
    nlinarith
  have hC_gt_one : 1 < C := by
    rw [hC_eq]
    have hpow3 : (40 / 31 : ℝ) ^ (3 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hrpow : (40 / 31 : ℝ) < (3 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : (40 / 31 : ℝ) = ((40 / 31 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (40 / 31 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h2 : (3 / 2 : ℝ) ^ (2 / 3 : ℝ) = ((3 / 2 : ℝ) ^ (2 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (3 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1, h2]
      exact Real.rpow_lt_rpow (by positivity) hpow3 (by norm_num)
    linarith
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt_one
  have hC_lt : C < 3 / 2 := by
    rw [hC_eq]
    have hr1 : (3 / 2 : ℝ) ^ (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hr1
    linarith
  have hfreq : ∀ s > T,
      ‖charFun (volume.withDensity fun x ↦ ENNReal.ofReal (stdGaussianPDF x)) (-s)‖ ≤
        C / s ^ (1 / σ_) := by
    intro s hs
    have hs1 : 1 < s := lt_trans (by norm_num [T]) hs
    rw [norm_charFun_stdGaussianPDF, show -s ^ 2 / 2 = -(s ^ 2 / 2) by ring, Real.exp_neg]
    have hrpow_le : s ^ (1 / σ_) ≤ s := by
      have h1 : s ^ (1 / σ_) ≤ s ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num [σ_])
      simpa using h1
    have hquad : s ≤ s ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (s - 1)]
    have hexp : s ^ (1 / σ_) ≤ Real.exp (s ^ 2 / 2) :=
      hrpow_le.trans (hquad.trans (Real.add_one_le_exp (s ^ 2 / 2)))
    have hrpos : 0 < s ^ (1 / σ_) := Real.rpow_pos_of_pos (zero_lt_one.trans hs1) _
    have hinv : (Real.exp (s ^ 2 / 2))⁻¹ ≤ 1 / s ^ (1 / σ_) := by
      simpa [one_div] using inv_anti₀ hrpos hexp
    exact hinv.trans (div_le_div_of_nonneg_right hC_gt_one.le hrpos.le)
  have hlogC_lt : Real.log C < 7 / 384 := by
    have hC3_lt : C ^ (3 : ℕ) < 135 / 128 := by
      rw [hC_eq, mul_pow]
      have hpow2 : ((3 / 2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 9 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hpow2]
      norm_num
    have h3 : 3 * Real.log C = Real.log (C ^ (3 : ℕ)) := by
      rw [Real.log_pow]
      ring
    have hlog_ub : Real.log (C ^ (3 : ℕ)) ≤ C ^ (3 : ℕ) - 1 :=
      Real.log_le_sub_one_of_pos (pow_pos hC_pos 3)
    linarith
  have he_lt : Real.exp 1 < 4 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have h1 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hsqrt_e_lt_y : Real.sqrt (Real.exp 1) < y := by
    dsimp [y]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_lt_sqrt (Real.exp_pos 1).le he_lt).trans (by rw [hsq4]; norm_num)
  have hy₀ : ∃ y₀ ∈ Set.Ioo (Real.sqrt (Real.exp 1)) y,
      Real.exp (-(1 / (σ_ * y₀ ^ 2)) * Real.log (y₀ / C)) = Real.exp (-γ_ / 2) := by
    let g : ℝ → ℝ := fun u ↦ -(1 / (σ_ * u ^ 2)) * Real.log (u / C)
    let a : ℝ := Real.sqrt (Real.exp 1)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (Real.exp_pos 1)
    have ha_sq : a ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
    have ha_log : Real.log a = 1 / 2 := by
      rw [show a = Real.exp 1 ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (Real.exp 1),
        Real.log_rpow (Real.exp_pos 1), Real.log_exp, mul_one]
    have hga : g a < -γ_ / 2 := by
      dsimp [g]
      rw [Real.log_div ha_pos.ne' hC_pos.ne', ha_log, ha_sq]
      have hden : 0 < σ_ * Real.exp 1 := mul_pos (by norm_num [σ_]) (Real.exp_pos 1)
      have hden_lt : σ_ * Real.exp 1 < 6 := by
        dsimp [σ_]
        linarith
      have hnum_gt : 1 / 2 - Real.log C > 4 / 9 := by linarith
      have hprod : 1 / 20 * (σ_ * Real.exp 1) < 1 / 2 - Real.log C := by nlinarith
      have hdiv : 1 / 20 < (1 / 2 - Real.log C) / (σ_ * Real.exp 1) :=
        (lt_div_iff₀ hden).mpr hprod
      have heq : -(1 / (σ_ * Real.exp 1)) * (1 / 2 - Real.log C) =
          -((1 / 2 - Real.log C) / (σ_ * Real.exp 1)) := by ring
      rw [heq]
      dsimp [γ_]
      linarith
    have hgy : -γ_ / 2 < g y := by
      dsimp [g]
      have hsum := Real.sum_le_exp_of_nonneg (x := (15 / 8 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
        Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
      have hexp5 : y < C * Real.exp (15 / 8) := by
        have hexp_gt : (5 : ℝ) < Real.exp (15 / 8) := by
          have : (5 : ℝ) < 1 + 15 / 8 + (15 / 8) ^ 2 / 2 + (15 / 8) ^ 3 / (3 * 2 * 1) := by
            norm_num
          have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
          linarith [hsum, h3]
        have h1 : (5 : ℝ) < 1 * Real.exp (15 / 8) := by linarith
        exact h1.trans (mul_lt_mul_of_pos_right hC_gt_one (Real.exp_pos _))
      have hdiv_lt : y / C < Real.exp (15 / 8) := (div_lt_iff₀ hC_pos).mpr (by linarith [hexp5])
      have hlog_lt : Real.log (y / C) < 15 / 8 := by
        simpa [Real.log_exp] using Real.log_lt_log (div_pos (by norm_num [y]) hC_pos) hdiv_lt
      have heq : -(1 / (σ_ * y ^ 2)) * Real.log (y / C) = -Real.log (y / C) / (75 / 2) := by
        dsimp [σ_, y]
        ring
      rw [heq]
      dsimp [γ_]
      linarith
    have hg_cont : ContinuousOn g (Set.Icc a y) := by
      refine ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.neg
          (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun u hu ↦ ?_)
        exact (mul_pos (by norm_num [σ_]) (sq_pos_of_pos (ha_pos.trans_le hu.1))).ne'
      · exact Real.continuousOn_log.comp (continuousOn_id.div_const C)
          fun u hu ↦ (div_pos (ha_pos.trans_le hu.1) hC_pos).ne'
    obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
      intermediate_value_Ioo hsqrt_e_lt_y.le hg_cont ⟨hga, hgy⟩
    exact ⟨y₀, hy₀_mem, by rw [← hy₀_eq]⟩
  have htStar_lt : Real.exp (1 / 2 + σ_ * Real.log C) < y := by
    have hexp_lt : Real.exp (1 / 2 + σ_ * Real.log C) < Real.exp 1 := by
      rw [Real.exp_lt_exp]
      dsimp [σ_]
      linarith
    exact hexp_lt.trans (he_lt.trans (by norm_num [y]))
  have hfreq_gt : Real.exp (-γ_ / 2) < freqEnvelope C σ_ y := by
    rw [freqEnvelope_def, Real.exp_lt_exp]
    have hsum := Real.sum_le_exp_of_nonneg (x := (15 / 4 : ℝ)) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    have hexp25 : (25 : ℝ) < Real.exp (15 / 4) := by
      have : (25 : ℝ) < 1 + 15 / 4 + (15 / 4) ^ 2 / 2 + (15 / 4) ^ 3 / 6 + (15 / 4) ^ 4 / 24 := by
        norm_num
      linarith [hsum, h3, h4]
    have h25_lt : (25 : ℝ) < (C * Real.exp (5 / 4)) ^ (3 : ℕ) := by
      have hC3 : 1 < C ^ (3 : ℕ) := one_lt_pow₀ hC_gt_one (by norm_num)
      have he3 : (Real.exp (5 / 4)) ^ (3 : ℕ) = Real.exp (15 / 4) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      rw [mul_pow, he3]
      nlinarith
    have hy_rpow_lt : y ^ (1 / σ_) < C * Real.exp (5 / 4) := by
      have h1 : y ^ (1 / σ_) = (25 : ℝ) ^ (1 / 3 : ℝ) := by
        have hy2 : (25 : ℝ) = y ^ (2 : ℕ) := by norm_num [y]
        rw [hy2, ← Real.rpow_natCast y 2, ← Real.rpow_mul (by norm_num [y])]
        congr 1
        norm_num [σ_]
      have h2 : C * Real.exp (5 / 4) = ((C * Real.exp (5 / 4)) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (C * Real.exp (5 / 4)) 3,
          ← Real.rpow_mul (mul_pos hC_pos (Real.exp_pos _)).le]
        norm_num
      rw [h1, h2]
      exact Real.rpow_lt_rpow (by norm_num) h25_lt (by norm_num)
    have hlog_lt : (1 / σ_) * Real.log y < Real.log C + 5 / 4 := by
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num [y]) _) hy_rpow_lt
      rw [Real.log_rpow (by norm_num [y]), Real.log_mul hC_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog
      exact hlog
    have hdiv : -γ_ / 2 < (Real.log C - σ_⁻¹ * Real.log y) / y ^ 2 := by
      rw [one_div] at hlog_lt
      have heq_y : y ^ 2 = 25 := by norm_num [y]
      rw [heq_y]
      dsimp [γ_]
      linarith
    exact hdiv
  have hfreq_lt_one : freqEnvelope C σ_ y < 1 := by
    refine freqEnvelope_lt_one hC_pos (by norm_num [σ_]) ?_
    have h1 : C ^ σ_ < (3 / 2 : ℝ) ^ σ_ := Real.rpow_lt_rpow hC_pos.le hC_lt (by norm_num [σ_])
    have h2 : (3 / 2 : ℝ) ^ σ_ ≤ (3 / 2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [σ_])
    have h3 : (3 / 2 : ℝ) ^ (2 : ℝ) < y := by norm_num [y]
    exact lt_trans h1 (lt_of_le_of_lt h2 h3)
  have hfail1 : ¬ (((C / y ^ (1 / σ_)) ^ (1 / y ^ 2)) ^ ((σ : ℝ) * y ^ 2) ≤
      C * y ^ (-((σ : ℝ) / σ_))) := by
    have hbase : 0 < C / y ^ (1 / σ_) := div_pos hC_pos (Real.rpow_pos_of_pos (by norm_num [y]) _)
    have hpow : (((C / y ^ (1 / σ_)) ^ (1 / y ^ 2)) ^ ((σ : ℝ) * y ^ 2)) =
        C ^ (2 : ℝ) * y ^ (-((σ : ℝ) / σ_)) := by
      rw [← Real.rpow_mul hbase.le, show (1 / y ^ 2) * ((σ : ℝ) * y ^ 2) = 2 by norm_num [σ, y],
        Real.div_rpow hC_pos.le (Real.rpow_pos_of_pos (by norm_num [y]) _).le,
        ← Real.rpow_mul (by norm_num [y]), div_eq_mul_inv, ← Real.rpow_neg (by norm_num [y])]
      congr 2
      norm_num [σ, σ_]
    rw [hpow, not_le]
    have hpos : 0 < y ^ (-((σ : ℝ) / σ_)) := Real.rpow_pos_of_pos (by norm_num [y]) _
    have hC2 : C < C ^ (2 : ℝ) := by
      calc C = C ^ (1 : ℝ) := (Real.rpow_one C).symm
        _ < C ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hC_gt_one (by norm_num)
    exact mul_lt_mul_of_pos_right hC2 hpos
  have hfail2 : ¬ ((|C / y| ^ (1 / (σ_ * y ^ 2))) ^ ((σ : ℝ) * y ^ 2) ≤
      C * y ^ (-((σ : ℝ) / σ_))) := by
    have hdiv_pos : 0 < C / y := div_pos hC_pos (by norm_num [y])
    rw [abs_of_pos hdiv_pos, ← Real.rpow_mul hdiv_pos.le]
    have hexp : 1 / (σ_ * y ^ 2) * ((σ : ℝ) * y ^ 2) = (σ : ℝ) / σ_ := by
      field_simp [show σ_ ≠ 0 by norm_num [σ_], show y ≠ 0 by norm_num [y]]
    rw [hexp, Real.div_rpow hC_pos.le (by norm_num [y]), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num [y]), not_le]
    have hpos : 0 < y ^ (-((σ : ℝ) / σ_)) := Real.rpow_pos_of_pos (by norm_num [y]) _
    have hCp : C < C ^ ((σ : ℝ) / σ_) := by
      calc C = C ^ (1 : ℝ) := (Real.rpow_one C).symm
        _ < C ^ ((σ : ℝ) / σ_) :=
          Real.rpow_lt_rpow_of_exponent_lt hC_gt_one (by norm_num [σ, σ_])
    exact mul_lt_mul_of_pos_right hCp hpos
  exact ⟨by norm_num [T], hT_lt_sqrt_e, by norm_num [γ_], hγ_lt, hsmall, hfreq, hC_gt_one,
    hy₀, htStar_lt, hfreq_gt, hfreq_lt_one, hfail1, hfail2⟩

end Counterexamples

end Papers.arxiv_2412_15648
