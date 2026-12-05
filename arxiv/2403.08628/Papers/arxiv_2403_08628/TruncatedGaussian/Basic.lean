module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OptimalVarianceProxy
public import TauCeti.Probability.Distributions.TruncatedNormal.Moments

import PaperLib.Probability.GaussianTail.LogConcavity
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.TruncatedNormal.Affine

/-!
# Truncated Gaussian Optimal Sub-Gaussian Variance Proxy: Setup, Reductions, and Unbounded Cases

This module establishes the foundational framework for computing the optimal sub-Gaussian variance
proxy and characterizing strict sub-Gaussianity of truncated Gaussian random variables in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2403_08628.truncatedNormalMeasure_eq_preimage_Ioo`: endpoint invariance of
  interval-truncated Gaussian laws at positive variance.
- `Papers.arxiv_2403_08628.stdLower`, `Papers.arxiv_2403_08628.stdUpper`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormalMeasure_eq`,
  `Papers.arxiv_2403_08628.variance_truncatedNormalMeasure_eq`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormalMeasure_iff`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormalMeasure_neg`,
  `Papers.arxiv_2403_08628.variance_truncatedNormalMeasure_neg`: standardization reduction to
  `N(0, 1)` and reflection symmetry `(α, β) ↦ (-β, -α)`.
- `Papers.arxiv_2403_08628.gaussC`, `Papers.arxiv_2403_08628.gaussTheta0`,
  `Papers.arxiv_2403_08628.gaussF`, `Papers.arxiv_2403_08628.gaussf`,
  `Papers.arxiv_2403_08628.gaussh`, `Papers.arxiv_2403_08628.gausshDeriv`,
  `Papers.arxiv_2403_08628.gaussP`, `Papers.arxiv_2403_08628.gauss_symmetry`,
  `Papers.arxiv_2403_08628.hasSubgaussianMGF_truncatedNormal_finite_iff`: paper functions for
  finite truncation, derivatives, symmetry identities, and MGF characterization.
- `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_bot_top`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_Iio`,
  `Papers.arxiv_2403_08628.variance_truncatedNormal_Iio_lt_one`,
  `Papers.arxiv_2403_08628.not_isStrictlySubgaussian_truncatedNormal_Iio`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_Ioi`,
  `Papers.arxiv_2403_08628.variance_truncatedNormal_Ioi_lt_one`,
  `Papers.arxiv_2403_08628.not_isStrictlySubgaussian_truncatedNormal_Ioi`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_infinite`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormal_infinite_iff`: complete analysis
  of the infinite-endpoint cases `(⊥, ⊤)`, `(⊥, β)`, and `(α, ⊤)`.
- `Papers.arxiv_2403_08628.truncNormalStdOptVP`, `Papers.arxiv_2403_08628.truncNormalOptVP`,
  `Papers.arxiv_2403_08628.truncNormalOptVP_eq_nonstandard`: closed-form optimal variance proxy
  formulas for standard and general truncated Gaussians.

## Source correspondence

Corresponds to Section 2 of Barreto–Marchal–Arbel (`arXiv:2403.08628`):
- Eq. `\label{eq3.1}`: `TauCeti.Probability.mgf_id_truncatedNormalMeasure_eq_cdf_zero_one`,
  `TauCeti.Probability.integral_id_truncatedNormalMeasure_eq_cdf_zero_one`,
  `TauCeti.Probability.variance_id_truncatedNormalMeasure_eq_cdf_zero_one`.
- Eq. `\label{eq3.2}`: `optimalVarianceProxy_truncatedNormalMeasure_eq`,
  `variance_truncatedNormalMeasure_eq`, `isStrictlySubgaussian_truncatedNormalMeasure_iff`.
- Eq. `\label{eq3.3}` and auxiliary functions: `gaussC`, `gaussTheta0`, `gaussF`, `gaussf`,
  `gaussh`, `gausshDeriv`, `gaussP`, `hasSubgaussianMGF_truncatedNormal_finite_iff`.
- Lemma `\label{Lemma3.2.1}`: `gauss_symmetry`.
- Theorem `\label{thm:main_trunc_normal_standard}` (infinite-endpoint cases & formula):
  `optimalVarianceProxy_truncatedNormal_bot_top`, `optimalVarianceProxy_truncatedNormal_Iio`,
  `variance_truncatedNormal_Iio_lt_one`, `not_isStrictlySubgaussian_truncatedNormal_Iio`,
  `optimalVarianceProxy_truncatedNormal_Ioi`, `variance_truncatedNormal_Ioi_lt_one`,
  `not_isStrictlySubgaussian_truncatedNormal_Ioi`, `truncNormalStdOptVP`.
- Theorem `\label{thm:main_trunc_normal_non_standard}` (infinite-endpoint cases & formula):
  `optimalVarianceProxy_truncatedNormal_infinite`,
  `isStrictlySubgaussian_truncatedNormal_infinite_iff`, `truncNormalOptVP`,
  `truncNormalOptVP_eq_nonstandard`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_08628

/-! ### 1. Canonical Truncated Gaussian Law and Endpoint Standardization -/

section Standardization

/-- At positive variance, any truncation set sandwiched between the open and closed intervals with
extended bounds `a` and `b` induces the same truncated normal measure as the open interval. -/
theorem truncatedNormalMeasure_eq_preimage_Ioo (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : EReal)
    {s : Set ℝ} (hs₁ : Real.toEReal ⁻¹' Set.Ioo a b ⊆ s)
    (hs₂ : s ⊆ Real.toEReal ⁻¹' Set.Icc a b) :
    TauCeti.Probability.truncatedNormalMeasure μ v s =
      TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b) := by
  rw [TauCeti.Probability.truncatedNormalMeasure_eq_preimage_Ioc hv hs₁ hs₂]
  exact (TauCeti.Probability.truncatedNormalMeasure_eq_preimage_Ioc hv subset_rfl
    (Set.preimage_mono Set.Ioo_subset_Icc_self)).symm

/-- Standardized lower endpoint `(a - μ) / √v` in `EReal`, mapping `⊥ ↦ ⊥` and `⊤ ↦ ⊤`. -/
noncomputable def stdLower (μ : ℝ) (v : ℝ≥0) (a : EReal) : EReal :=
  EReal.rec ⊥ (fun x : ℝ ↦ (((x - μ) / √(v : ℝ) : ℝ) : EReal)) ⊤ a

/-- Definitional unfolding of `stdLower`. -/
theorem stdLower_def (μ : ℝ) (v : ℝ≥0) (a : EReal) :
    stdLower μ v a = EReal.rec ⊥ (fun x : ℝ ↦ (((x - μ) / √(v : ℝ) : ℝ) : EReal)) ⊤ a :=
  rfl

/-- Standardized upper endpoint `(b - μ) / √v` in `EReal`, mapping `⊥ ↦ ⊥` and `⊤ ↦ ⊤`. -/
noncomputable def stdUpper (μ : ℝ) (v : ℝ≥0) (b : EReal) : EReal :=
  EReal.rec ⊥ (fun x : ℝ ↦ (((x - μ) / √(v : ℝ) : ℝ) : EReal)) ⊤ b

/-- Definitional unfolding of `stdUpper`. -/
theorem stdUpper_def (μ : ℝ) (v : ℝ≥0) (b : EReal) :
    stdUpper μ v b = EReal.rec ⊥ (fun x : ℝ ↦ (((x - μ) / √(v : ℝ) : ℝ) : EReal)) ⊤ b :=
  rfl

@[simp]
theorem stdLower_bot (μ : ℝ) (v : ℝ≥0) : stdLower μ v ⊥ = ⊥ :=
  rfl

@[simp]
theorem stdLower_top (μ : ℝ) (v : ℝ≥0) : stdLower μ v ⊤ = ⊤ :=
  rfl

@[simp]
theorem stdLower_coe (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    stdLower μ v (x : EReal) = (((x - μ) / √(v : ℝ) : ℝ) : EReal) :=
  rfl

@[simp]
theorem stdLower_zero_one (a : EReal) : stdLower 0 1 a = a := by
  induction a <;> simp

@[simp]
theorem stdUpper_bot (μ : ℝ) (v : ℝ≥0) : stdUpper μ v ⊥ = ⊥ :=
  rfl

@[simp]
theorem stdUpper_top (μ : ℝ) (v : ℝ≥0) : stdUpper μ v ⊤ = ⊤ :=
  rfl

@[simp]
theorem stdUpper_coe (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    stdUpper μ v (x : EReal) = (((x - μ) / √(v : ℝ) : ℝ) : EReal) :=
  rfl

@[simp]
theorem stdUpper_zero_one (b : EReal) : stdUpper 0 1 b = b := by
  induction b <;> simp

@[simp]
theorem stdLower_eq_bot_iff (μ : ℝ) (v : ℝ≥0) {a : EReal} :
    stdLower μ v a = ⊥ ↔ a = ⊥ := by
  induction a <;> simp

@[simp]
theorem stdLower_eq_top_iff (μ : ℝ) (v : ℝ≥0) {a : EReal} :
    stdLower μ v a = ⊤ ↔ a = ⊤ := by
  induction a <;> simp

@[simp]
theorem stdUpper_eq_bot_iff (μ : ℝ) (v : ℝ≥0) {b : EReal} :
    stdUpper μ v b = ⊥ ↔ b = ⊥ := by
  induction b <;> simp

@[simp]
theorem stdUpper_eq_top_iff (μ : ℝ) (v : ℝ≥0) {b : EReal} :
    stdUpper μ v b = ⊤ ↔ b = ⊤ := by
  induction b <;> simp

/-- Standardization preserves strict inequality of extended endpoints at positive variance. -/
theorem stdLower_lt_stdUpper_iff {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} :
    stdLower μ v a < stdUpper μ v b ↔ a < b := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  induction a <;> induction b <;>
    simp only [stdLower_bot, stdLower_top, stdLower_coe, stdUpper_bot, stdUpper_top,
      stdUpper_coe, EReal.bot_lt_coe, EReal.coe_lt_top, bot_lt_top,
      EReal.coe_lt_coe_iff, not_top_lt, not_lt_bot, lt_self_iff_false,
      div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right]

/-- Strict ordering of standardized endpoints from `a < b` when `v ≠ 0`. -/
theorem stdLower_lt_stdUpper {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a < b) :
    stdLower μ v a < stdUpper μ v b :=
  (stdLower_lt_stdUpper_iff hv).mpr hab

/-- Pushing forward the standardized truncated Gaussian law on `(α, β)` by `y ↦ μ + √v * y`
recovers the truncated Gaussian law `N(μ, v)` on `(a, b)`. -/
theorem map_affine_truncatedNormalMeasure_Ioo (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : EReal) :
    (TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))).map
        (fun y ↦ μ + √(v : ℝ) * y) =
      TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hpre : (fun y : ℝ ↦ μ + √(v : ℝ) * y) ⁻¹' (Real.toEReal ⁻¹' Set.Ioo a b) =
      Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioo]
    have ha : a < ((μ + √(v : ℝ) * y : ℝ) : EReal) ↔ stdLower μ v a < (y : EReal) := by
      induction a with
      | bot => simp only [EReal.bot_lt_coe, stdLower_bot]
      | top => simp only [not_top_lt, stdLower_top]
      | coe r =>
        simp only [stdLower_coe, EReal.coe_lt_coe_iff, div_lt_iff₀ hσ]
        constructor <;> intro h <;> linarith
    have hb : ((μ + √(v : ℝ) * y : ℝ) : EReal) < b ↔ (y : EReal) < stdUpper μ v b := by
      induction b with
      | bot => simp only [not_lt_bot, stdUpper_bot]
      | top => simp only [EReal.coe_lt_top, stdUpper_top]
      | coe r =>
        simp only [stdUpper_coe, EReal.coe_lt_coe_iff, lt_div_iff₀ hσ]
        constructor <;> intro h <;> linarith
    exact and_congr ha hb
  have hmeas : MeasurableSet (Real.toEReal ⁻¹' Set.Ioo a b) :=
    (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hmap := TauCeti.Probability.map_affine_truncatedNormalMeasure_preimage 0 1 μ √(v : ℝ) hmeas
  rw [hpre, mul_zero, add_zero] at hmap
  have hv_eq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg √(v : ℝ)) * 1 = v := by
    ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  convert hmap using 2
  exact hv_eq.symm

private lemma truncatedNormalMeasure_Ioo_eq_zero_of_not_lt (μ : ℝ) (v : ℝ≥0) {a b : EReal}
    (hab : ¬ a < b) :
    TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b) = 0 := by
  rw [Set.Ioo_eq_empty_of_le (le_of_not_gt hab), Set.preimage_empty]
  exact TauCeti.Probability.truncatedNormalMeasure_eq_zero_iff.mpr measure_empty

/-- Standardization reduction for the optimal sub-Gaussian variance proxy of a truncated Gaussian
law on `(a, b)`. -/
theorem optimalVarianceProxy_truncatedNormalMeasure_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a b : EReal) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) =
      ENNReal.ofReal (v : ℝ) * optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1
          (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))) := by
  by_cases hab : a < b
  · have hprob : IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))) :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
        (stdLower_lt_stdUpper hv hab) subset_rfl
    rw [← map_affine_truncatedNormalMeasure_Ioo μ hv a b,
      ← optimalVarianceProxy_id_map (by fun_prop), optimalVarianceProxy_const_add,
      optimalVarianceProxy_const_mul, Real.sq_sqrt (NNReal.coe_nonneg v)]
    rfl
  · have hab' : ¬ stdLower μ v a < stdUpper μ v b := mt (stdLower_lt_stdUpper_iff hv).mp hab
    rw [truncatedNormalMeasure_Ioo_eq_zero_of_not_lt μ v hab,
      truncatedNormalMeasure_Ioo_eq_zero_of_not_lt 0 1 hab',
      optimalVarianceProxy_zero_measure, mul_zero]

/-- Standardization reduction for the variance of a truncated Gaussian law on `(a, b)`. -/
theorem variance_truncatedNormalMeasure_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : EReal) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)] =
      (v : ℝ) * Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))] := by
  by_cases hab : a < b
  · have hprob : IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))) :=
      TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
        (stdLower_lt_stdUpper hv hab) subset_rfl
    rw [← map_affine_truncatedNormalMeasure_Ioo μ hv a b,
      variance_id_map (by fun_prop), variance_const_add (by fun_prop), variance_const_mul,
      Real.sq_sqrt (NNReal.coe_nonneg v)]
    rfl
  · have hab' : ¬ stdLower μ v a < stdUpper μ v b := mt (stdLower_lt_stdUpper_iff hv).mp hab
    rw [truncatedNormalMeasure_Ioo_eq_zero_of_not_lt μ v hab,
      truncatedNormalMeasure_Ioo_eq_zero_of_not_lt 0 1 hab',
      variance_zero_measure, mul_zero]

/-- Standardization reduction for strict sub-Gaussianity of a truncated Gaussian law on `(a, b)`. -/
theorem isStrictlySubgaussian_truncatedNormalMeasure_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (a b : EReal) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) ↔
      IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure 0 1
          (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hne0 : ENNReal.ofReal (v : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hvpos).ne'
  have hnetop : ENNReal.ofReal (v : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [isStrictlySubgaussian_def, isStrictlySubgaussian_def,
    optimalVarianceProxy_truncatedNormalMeasure_eq μ hv a b,
    variance_truncatedNormalMeasure_eq μ hv a b,
    ENNReal.ofReal_mul hvpos.le]
  exact ENNReal.mul_right_inj hne0 hnetop

/-- Negation pushes forward the standard truncated Gaussian on `(α, β)` to the standard truncated
Gaussian on `(-β, -α)`. -/
theorem map_neg_truncatedNormalMeasure (α β : EReal) :
    (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)).map
        (fun x : ℝ ↦ -x) =
      TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (-β) (-α)) := by
  have hpre : (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) ⁻¹' (Real.toEReal ⁻¹' Set.Ioo (-β) (-α)) =
      Real.toEReal ⁻¹' Set.Ioo α β := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo, zero_add, neg_mul, one_mul, EReal.coe_neg,
      EReal.neg_lt_comm, EReal.lt_neg_comm, neg_neg, and_comm]
  have hmeas : MeasurableSet (Real.toEReal ⁻¹' Set.Ioo (-β) (-α)) :=
    (isOpen_Ioo.preimage continuous_coe_real_ereal).measurableSet
  have hmap := TauCeti.Probability.map_affine_truncatedNormalMeasure_preimage 0 1 0 (-1) hmeas
  rw [hpre] at hmap
  have hv_eq : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * 1 = 1 := by
    ext
    norm_num
  have hfun : (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) = fun x : ℝ ↦ -x := by
    ext x
    ring
  rw [hfun, mul_zero, add_zero] at hmap
  convert hmap using 2
  exact hv_eq.symm

/-- Reflection symmetry of the optimal variance proxy for standard truncated Gaussians:
`(-β, -α)` and `(α, β)` share the same optimal variance proxy. -/
theorem optimalVarianceProxy_truncatedNormalMeasure_neg (α β : EReal) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo (-β) (-α))) =
      optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)) := by
  rw [← map_neg_truncatedNormalMeasure α β, ← optimalVarianceProxy_id_map (by fun_prop)]
  exact optimalVarianceProxy_neg

/-- Reflection symmetry of the variance for standard truncated Gaussians. -/
theorem variance_truncatedNormalMeasure_neg (α β : EReal) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (-β) (-α))] =
      Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo α β)] := by
  rw [← map_neg_truncatedNormalMeasure α β, variance_id_map (by fun_prop)]
  exact variance_fun_neg

/-- Reflection symmetry of strict sub-Gaussianity for standard truncated Gaussians. -/
theorem isStrictlySubgaussian_truncatedNormalMeasure_neg_iff (α β : EReal) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo (-β) (-α))) ↔
      IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)) := by
  rw [isStrictlySubgaussian_def, isStrictlySubgaussian_def,
    optimalVarianceProxy_truncatedNormalMeasure_neg, variance_truncatedNormalMeasure_neg]

end Standardization

/-! ### 2. Auxiliary Functions, Derivatives, Symmetry, and Finite-Interval MGF Criterion -/

section FiniteFunctions

/-- Mean shift `c_{α, β} = (φ(α) - φ(β)) / (Φ(β) - Φ(α))` of the standard Gaussian truncated to
`(α, β)`. -/
noncomputable def gaussC (α β : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 α - gaussianPDFReal 0 1 β) /
    (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α)

/-- Definitional unfolding of `gaussC`. -/
theorem gaussC_def (α β : ℝ) :
    gaussC α β =
      (gaussianPDFReal 0 1 α - gaussianPDFReal 0 1 β) /
        (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α) :=
  rfl

/-- Symmetry midpoint `θ₀ = (α + β) / 2` of the interval `(α, β)`. -/
noncomputable def gaussTheta0 (α β : ℝ) : ℝ :=
  (α + β) / 2

/-- Definitional unfolding of `gaussTheta0`. -/
theorem gaussTheta0_def (α β : ℝ) : gaussTheta0 α β = (α + β) / 2 :=
  rfl

/-- Shifted Gaussian interval mass `F_{α, β}(θ) = Φ(β - θ) - Φ(α - θ)`. -/
noncomputable def gaussF (α β θ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (β - θ) - cdf (gaussianReal 0 1) (α - θ)

/-- Definitional unfolding of `gaussF`. -/
theorem gaussF_def (α β θ : ℝ) :
    gaussF α β θ = cdf (gaussianReal 0 1) (β - θ) - cdf (gaussianReal 0 1) (α - θ) :=
  rfl

/-- Log-ratio `f_{α, β}(θ) = log (F_{α, β}(θ) / (Φ(β) - Φ(α)))`. -/
noncomputable def gaussf (α β θ : ℝ) : ℝ :=
  Real.log (gaussF α β θ / (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α))

/-- Definitional unfolding of `gaussf`. -/
theorem gaussf_def (α β θ : ℝ) :
    gaussf α β θ =
      Real.log (gaussF α β θ / (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α)) :=
  rfl

/-- Logarithmic derivative `h_{α, β}(θ) = (φ(α - θ) - φ(β - θ)) / F_{α, β}(θ)`. -/
noncomputable def gaussh (α β θ : ℝ) : ℝ :=
  (gaussianPDFReal 0 1 (α - θ) - gaussianPDFReal 0 1 (β - θ)) / gaussF α β θ

/-- Definitional unfolding of `gaussh`. -/
theorem gaussh_def (α β θ : ℝ) :
    gaussh α β θ = (gaussianPDFReal 0 1 (α - θ) - gaussianPDFReal 0 1 (β - θ)) / gaussF α β θ :=
  rfl

/-- Derivative expression `h'_{α, β}(θ)` for `gaussh α β`. -/
noncomputable def gausshDeriv (α β θ : ℝ) : ℝ :=
  ((α - θ) * gaussianPDFReal 0 1 (α - θ) - (β - θ) * gaussianPDFReal 0 1 (β - θ)) /
      gaussF α β θ - gaussh α β θ ^ 2

/-- Definitional unfolding of `gausshDeriv`. -/
theorem gausshDeriv_def (α β θ : ℝ) :
    gausshDeriv α β θ =
      ((α - θ) * gaussianPDFReal 0 1 (α - θ) - (β - θ) * gaussianPDFReal 0 1 (β - θ)) /
          gaussF α β θ - gaussh α β θ ^ 2 :=
  rfl

/-- Quadratic comparison polynomial `p_{α, β; w}(θ) = w θ² + c_{α, β} θ`. -/
noncomputable def gaussP (α β w θ : ℝ) : ℝ :=
  w * θ ^ 2 + gaussC α β * θ

/-- Definitional unfolding of `gaussP`. -/
theorem gaussP_def (α β w θ : ℝ) : gaussP α β w θ = w * θ ^ 2 + gaussC α β * θ :=
  rfl

/-- Evaluation of `gaussF α β` at `0`. -/
@[simp]
theorem gaussF_zero (α β : ℝ) :
    gaussF α β 0 = cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α := by
  simp [gaussF_def]

/-- Strict positivity of `gaussF α β θ` whenever `α < β`. -/
theorem gaussF_pos {α β : ℝ} (hαβ : α < β) (θ : ℝ) : 0 < gaussF α β θ := by
  rw [gaussF_def, sub_pos]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_lt_sub_right hαβ θ)

/-- Nonvanishing of `gaussF α β θ` whenever `α < β`. -/
theorem gaussF_ne_zero {α β : ℝ} (hαβ : α < β) (θ : ℝ) : gaussF α β θ ≠ 0 :=
  (gaussF_pos hαβ θ).ne'

/-- Derivative of `gaussF α β` with respect to `θ`. -/
theorem hasDerivAt_gaussF (α β θ : ℝ) :
    HasDerivAt (gaussF α β)
      (gaussianPDFReal 0 1 (α - θ) - gaussianPDFReal 0 1 (β - θ)) θ := by
  rw [funext (gaussF_def α β)]
  have hβ : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (β - t))
      (-gaussianPDFReal 0 1 (β - θ)) θ := by
    refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (β - θ)).comp θ
      ((hasDerivAt_id' θ).const_sub β)).congr_deriv ?_
    ring
  have hα : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (α - t))
      (-gaussianPDFReal 0 1 (α - θ)) θ := by
    refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (α - θ)).comp θ
      ((hasDerivAt_id' θ).const_sub α)).congr_deriv ?_
    ring
  exact (hβ.sub hα).congr_deriv (by ring)

/-- Derivative of `gaussf α β` with respect to `θ`. -/
theorem hasDerivAt_gaussf {α β : ℝ} (hαβ : α < β) (θ : ℝ) :
    HasDerivAt (gaussf α β) (gaussh α β θ) θ := by
  rw [funext (gaussf_def α β), gaussh_def]
  set D : ℝ := cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α
  have hDpos : 0 < D := by simpa [D] using gaussF_pos hαβ 0
  have hquot : HasDerivAt (fun t : ℝ ↦ gaussF α β t / D)
      ((gaussianPDFReal 0 1 (α - θ) - gaussianPDFReal 0 1 (β - θ)) / D) θ :=
    (hasDerivAt_gaussF α β θ).div_const D
  have hne : gaussF α β θ / D ≠ 0 := div_ne_zero (gaussF_ne_zero hαβ θ) hDpos.ne'
  refine (hquot.log hne).congr_deriv ?_
  exact div_div_div_cancel_right₀ hDpos.ne' _ _

/-- Derivative of `gaussh α β` with respect to `θ`. -/
theorem hasDerivAt_gaussh {α β : ℝ} (hαβ : α < β) (θ : ℝ) :
    HasDerivAt (gaussh α β) (gausshDeriv α β θ) θ := by
  rw [funext (gaussh_def α β), gausshDeriv_def, gaussh_def]
  have hpdf (c : ℝ) : HasDerivAt (fun t : ℝ ↦ gaussianPDFReal 0 1 (c - t))
      ((c - θ) * gaussianPDFReal 0 1 (c - θ)) θ := by
    have h1 := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (c - θ)).comp θ
      ((hasDerivAt_id' θ).const_sub c)
    refine h1.congr_deriv ?_
    simp only [sub_zero, NNReal.coe_one]
    ring
  have hnum := (hpdf α).fun_sub (hpdf β)
  have hFne : gaussF α β θ ≠ 0 := gaussF_ne_zero hαβ θ
  refine (hnum.fun_div (hasDerivAt_gaussF α β θ) hFne).congr_deriv ?_
  field_simp [hFne]

/-- Pointwise derivative formula for `gaussh α β`. -/
@[simp]
theorem deriv_gaussh {α β : ℝ} (hαβ : α < β) (θ : ℝ) :
    deriv (gaussh α β) θ = gausshDeriv α β θ :=
  (hasDerivAt_gaussh hαβ θ).deriv

/-- Vanishing of `gaussf α β` at `0`. -/
@[simp]
theorem gaussf_zero {α β : ℝ} (hαβ : α < β) : gaussf α β 0 = 0 := by
  have hD : cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α ≠ 0 := by
    simpa using gaussF_ne_zero hαβ 0
  rw [gaussf_def, gaussF_zero, div_self hD, Real.log_one]

/-- Evaluation of `gaussF α β` at `2 * θ₀ = α + β`. -/
@[simp]
theorem gaussF_two_theta0 (α β : ℝ) :
    gaussF α β (2 * gaussTheta0 α β) =
      cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α := by
  have h2 : 2 * gaussTheta0 α β = α + β := by
    rw [gaussTheta0_def]
    ring
  rw [gaussF_def, h2, show β - (α + β) = -α by ring, show α - (α + β) = -β by ring,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Vanishing of `gaussf α β` at `2 * θ₀ = α + β`. -/
@[simp]
theorem gaussf_two_theta0 {α β : ℝ} (hαβ : α < β) :
    gaussf α β (2 * gaussTheta0 α β) = 0 := by
  have hD : cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α ≠ 0 := by
    simpa using gaussF_ne_zero hαβ 0
  rw [gaussf_def, gaussF_two_theta0, div_self hD, Real.log_one]

/-- Evaluation of `gaussh α β` at `0`. -/
@[simp]
theorem gaussh_zero (α β : ℝ) : gaussh α β 0 = gaussC α β := by
  simp [gaussh_def, gaussC_def, gaussF_def]

/-- Vanishing of `gaussh α β` at the midpoint `θ₀ = (α + β) / 2`. -/
@[simp]
theorem gaussh_theta0 (α β : ℝ) : gaussh α β (gaussTheta0 α β) = 0 := by
  have harg : α - gaussTheta0 α β = -(β - gaussTheta0 α β) := by
    rw [gaussTheta0_def]
    ring
  rw [gaussh_def, harg, TauCeti.Probability.gaussianPDFReal_zero_neg, sub_self, zero_div]

/-- Vanishing of `gaussP α β w` at `0`. -/
@[simp]
theorem gaussP_zero (α β w : ℝ) : gaussP α β w 0 = 0 := by
  simp [gaussP_def]

/-- Derivative of `gaussP α β w` with respect to `θ`. -/
theorem hasDerivAt_gaussP (α β w θ : ℝ) :
    HasDerivAt (gaussP α β w) (2 * w * θ + gaussC α β) θ := by
  rw [funext (gaussP_def α β w)]
  refine ((((hasDerivAt_pow 2 θ).const_mul w).add
    ((hasDerivAt_id' θ).const_mul (gaussC α β)))).congr_deriv ?_
  ring

/-- Derivative of `gaussP α β w` at `0`. -/
@[simp]
theorem gaussP_deriv_zero (α β w : ℝ) : deriv (gaussP α β w) 0 = gaussC α β := by
  simpa using (hasDerivAt_gaussP α β w 0).deriv

/-- Symmetry of the comparison parabola `gaussP α β w` about `-c_{α, β} / (2w)`. -/
theorem gaussP_symm (α β : ℝ) {w : ℝ} (hw : w ≠ 0) (θ : ℝ) :
    gaussP α β w (-gaussC α β / (2 * w) + θ) =
      gaussP α β w (-gaussC α β / (2 * w) - θ) := by
  simp only [gaussP_def]
  field_simp [hw]
  ring

/-- Symmetry of `gaussF α β` about `θ₀ = (α + β) / 2`. -/
theorem gaussF_symm (α β θ : ℝ) :
    gaussF α β (gaussTheta0 α β - θ) = gaussF α β (gaussTheta0 α β + θ) := by
  have h1 : β - (gaussTheta0 α β + θ) = -(α - (gaussTheta0 α β - θ)) := by
    rw [gaussTheta0_def]
    ring
  have h2 : α - (gaussTheta0 α β + θ) = -(β - (gaussTheta0 α β - θ)) := by
    rw [gaussTheta0_def]
    ring
  rw [gaussF_def, gaussF_def, h1, h2, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Symmetry of `gaussf α β` about `θ₀ = (α + β) / 2`. -/
theorem gaussf_symm (α β θ : ℝ) :
    gaussf α β (gaussTheta0 α β - θ) = gaussf α β (gaussTheta0 α β + θ) := by
  rw [gaussf_def, gaussf_def, gaussF_symm]

/-- Antisymmetry of `gaussh α β` about `θ₀ = (α + β) / 2`. -/
theorem gaussh_symm (α β θ : ℝ) :
    gaussh α β (gaussTheta0 α β - θ) = -gaussh α β (gaussTheta0 α β + θ) := by
  have h1 : α - (gaussTheta0 α β - θ) = -(β - (gaussTheta0 α β + θ)) := by
    rw [gaussTheta0_def]
    ring
  have h2 : β - (gaussTheta0 α β - θ) = -(α - (gaussTheta0 α β + θ)) := by
    rw [gaussTheta0_def]
    ring
  rw [gaussh_def, gaussh_def, gaussF_symm, h1, h2,
    TauCeti.Probability.gaussianPDFReal_zero_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg]
  ring

/-- Evaluation of `gaussh α β` at `2 * θ₀ = α + β`. -/
@[simp]
theorem gaussh_two_theta0 (α β : ℝ) : gaussh α β (2 * gaussTheta0 α β) = -gaussC α β := by
  have h := gaussh_symm α β (gaussTheta0 α β)
  rw [sub_self, gaussh_zero, ← two_mul] at h
  linarith

/-- Combined symmetry properties for `gaussP`, `gaussf`, and `gaussh`. -/
theorem gauss_symmetry (α β : ℝ) {w : ℝ} (hw : w ≠ 0) (θ : ℝ) :
    gaussP α β w (-gaussC α β / (2 * w) + θ) =
        gaussP α β w (-gaussC α β / (2 * w) - θ) ∧
      gaussf α β (gaussTheta0 α β - θ) = gaussf α β (gaussTheta0 α β + θ) ∧
      gaussh α β (gaussTheta0 α β - θ) = -gaussh α β (gaussTheta0 α β + θ) :=
  ⟨gaussP_symm α β hw θ, gaussf_symm α β θ, gaussh_symm α β θ⟩

/-- Mean of the standard Gaussian truncated to a finite open interval `(α, β)` with `α < β`. -/
theorem integral_id_truncatedNormal_finite {α β : ℝ} (hαβ : α < β) :
    ∫ y, y ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β) = gaussC α β := by
  rw [TauCeti.Probability.integral_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero hαβ
    subset_rfl Set.Ioo_subset_Icc_self]
  simp [gaussC_def]

/-- Centered moment-generating function of the standard Gaussian truncated to `(α, β)`. -/
theorem mgf_sub_integral_truncatedNormal_finite {α β : ℝ} (hαβ : α < β) (θ : ℝ) :
    mgf (fun x ↦ x - ∫ y, y ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β))
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) θ =
      Real.exp (θ ^ 2 / 2 + gaussf α β θ - gaussC α β * θ) := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)
  rw [integral_id_truncatedNormal_finite hαβ]
  change mgf (fun x : ℝ ↦ id x + (-gaussC α β)) μT θ = _
  rw [mgf_add_const (X := id) (μ := μT) (t := θ) (-gaussC α β),
    TauCeti.Probability.mgf_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero hαβ.le
      subset_rfl Set.Ioo_subset_Icc_self]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add, sub_zero, Real.sqrt_one, div_one]
  have hDpos : 0 < cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α := by
    simpa using gaussF_pos hαβ 0
  have hratio_pos :
      0 < gaussF α β θ / (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α) :=
    div_pos (gaussF_pos hαβ θ) hDpos
  have hexp_f :
      Real.exp (gaussf α β θ) =
        gaussF α β θ / (cdf (gaussianReal 0 1) β - cdf (gaussianReal 0 1) α) := by
    rw [gaussf_def, Real.exp_log hratio_pos]
  rw [← gaussF_def, mul_div_assoc, ← hexp_f, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrable_exp_mul_sub_const_truncatedNormal (s : Set ℝ) (c θ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (θ * (x - c)))
      (TauCeti.Probability.truncatedNormalMeasure 0 1 s) := by
  have hexp_eq : (fun x : ℝ ↦ Real.exp (θ * (x - c))) =
      fun x : ℝ ↦ Real.exp (-(θ * c)) * Real.exp (θ * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_eq]
  exact (TauCeti.Probability.integrable_exp_mul_truncatedNormalMeasure 0 1 s θ).const_mul _

/-- Sub-Gaussian MGF characterization for a standard Gaussian truncated to a finite open interval
`(α, β)` with `α < β`. -/
theorem hasSubgaussianMGF_truncatedNormal_finite_iff {α β : ℝ} (hαβ : α < β) (s : ℝ≥0) :
    HasSubgaussianMGF
        (fun x ↦ x - ∫ y, y ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β))
        s (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) ↔
      ∀ θ : ℝ, gaussf α β θ ≤ ((s : ℝ) - 1) / 2 * θ ^ 2 + gaussC α β * θ := by
  constructor
  · intro hsg θ
    have hle := hsg.mgf_le θ
    rw [mgf_sub_integral_truncatedNormal_finite hαβ θ, Real.exp_le_exp] at hle
    linarith
  · intro hbound
    refine ⟨fun θ ↦ integrable_exp_mul_sub_const_truncatedNormal (Set.Ioo α β) _ θ,
      fun θ ↦ ?_⟩
    rw [mgf_sub_integral_truncatedNormal_finite hαβ θ, Real.exp_le_exp]
    linarith [hbound θ]

end FiniteFunctions

/-! ### 3. Infinite-Endpoint Cases (`a = ⊥` and/or `b = ⊤`) -/

section InfiniteEndpoints

/-- Untruncated `(⊥, ⊤)` Gaussian law has optimal variance proxy equal to its variance `v`. -/
theorem optimalVarianceProxy_truncatedNormal_bot_top (μ : ℝ) (v : ℝ≥0) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo (⊥ : EReal) ⊤)) =
      (v : ℝ≥0∞) := by
  rw [EReal.preimage_coe_Ioo_bot_top, TauCeti.Probability.truncatedNormalMeasure_univ,
    optimalVarianceProxy_id_gaussianReal]

/-- Untruncated `(⊥, ⊤)` Gaussian law is strictly sub-Gaussian. -/
theorem isStrictlySubgaussian_truncatedNormal_bot_top (μ : ℝ) (v : ℝ≥0) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure μ v
          (Real.toEReal ⁻¹' Set.Ioo (⊥ : EReal) ⊤)) := by
  rw [EReal.preimage_coe_Ioo_bot_top, TauCeti.Probability.truncatedNormalMeasure_univ]
  exact isStrictlySubgaussian_id_gaussianReal μ v

private lemma measureReal_gaussianReal_Iio (μ β : ℝ) :
    (gaussianReal μ 1).real (Set.Iio β) = ProbabilityTheory.gaussianQ (μ - β) := by
  have := nullSingletonClass_gaussianReal (μ := μ) one_ne_zero
  rw [MeasureTheory.measureReal_congr (Iio_ae_eq_Iic (a := β)), ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ one_ne_zero β,
    NNReal.coe_one, Real.sqrt_one, div_one, gaussianQ_eq_cdf_neg, neg_sub]

private lemma cdf_gaussianReal_zero_one_eq_gaussianQ (β : ℝ) :
    cdf (gaussianReal 0 1) β = ProbabilityTheory.gaussianQ (-β) := by
  rw [gaussianQ_eq_cdf_neg, neg_neg]

/-- Expectation of a standard Gaussian truncated to `(-∞, β)`. -/
theorem integral_id_truncatedNormal_Iio (β : ℝ) :
    ∫ x, x ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β) =
      -gaussianPDFReal 0 1 β / cdf (gaussianReal 0 1) β := by
  have h := TauCeti.Probability.integral_id_truncatedNormalMeasure (m := 0) (v := 1)
    (l := ⊥) (r := (β : EReal)) (s := Set.Iio β) one_ne_zero (EReal.bot_lt_coe β)
    (by simp) (by simp)
  rw [zero_add, NNReal.coe_one, one_mul, TauCeti.Probability.gaussianPDFRealEReal_bot,
    TauCeti.Probability.gaussianPDFRealEReal_coe, zero_sub,
    measureReal_gaussianReal_Iio, zero_sub, ← cdf_gaussianReal_zero_one_eq_gaussianQ] at h
  exact h

/-- Cumulant-generating function of the centered standard Gaussian truncated to `(-∞, β)`. -/
theorem cgf_sub_integral_truncatedNormal_Iio (β θ : ℝ) :
    cgf (fun x ↦ x - ∫ y, y ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β))
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)) θ =
      θ ^ 2 / 2 + Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β) +
        θ * (gaussianPDFReal 0 1 β / cdf (gaussianReal 0 1) β) := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)
  have hprob : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
      (EReal.bot_lt_coe β) (by simp)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) μT :=
    TauCeti.Probability.integrable_exp_mul_truncatedNormalMeasure 0 1 (Set.Iio β) θ
  have hmgf_pos : 0 < mgf id μT θ := mgf_pos (by simpa using hint)
  have hs0 : gaussianReal 0 1 (Set.Iio β) ≠ 0 := by
    simpa [EReal.preimage_coe_Ioo_bot] using
      (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
        (EReal.bot_lt_coe β)).ne'
  have hcgf : cgf id μT θ =
      θ ^ 2 / 2 + Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β) := by
    rw [TauCeti.Probability.cgf_id_truncatedNormalMeasure hs0 θ]
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
    rw [measureReal_gaussianReal_Iio, measureReal_gaussianReal_Iio, zero_sub,
      ← cdf_gaussianReal_zero_one_eq_gaussianQ,
      ← neg_sub β θ, ← cdf_gaussianReal_zero_one_eq_gaussianQ,
      Real.log_div (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne']
    ring
  have hmgf_sub : mgf (fun x ↦ x - ∫ y, y ∂μT) μT θ =
      mgf id μT θ * Real.exp (θ * (-∫ y, y ∂μT)) := by
    simpa [sub_eq_add_neg] using mgf_add_const (X := id) (μ := μT) (t := θ) (-∫ y, y ∂μT)
  rw [cgf, hmgf_sub, Real.log_mul hmgf_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← cgf, hcgf,
    integral_id_truncatedNormal_Iio β]
  ring

private lemma logGaussianQ_shift_sub_le_zero (β θ : ℝ) :
    ProbabilityTheory.logGaussianQ (θ - β) - ProbabilityTheory.logGaussianQ (-β) -
        θ * ProbabilityTheory.logGaussianQDeriv (-β) ≤ 0 := by
  let ψ : ℝ → ℝ := fun t ↦
    ProbabilityTheory.logGaussianQ (t - β) - ProbabilityTheory.logGaussianQ (-β) -
      t * ProbabilityTheory.logGaussianQDeriv (-β)
  have hderiv : ∀ t : ℝ, HasDerivAt ψ
      (ProbabilityTheory.logGaussianQDeriv (t - β) -
        ProbabilityTheory.logGaussianQDeriv (-β)) t := by
    intro t
    have h1 := (ProbabilityTheory.hasDerivAt_logGaussianQ (t - β)).comp t
      ((hasDerivAt_id' t).sub_const β)
    have h2 : HasDerivAt (fun _ : ℝ ↦ ProbabilityTheory.logGaussianQ (-β)) 0 t :=
      hasDerivAt_const t _
    have h3 : HasDerivAt (fun s : ℝ ↦ s * ProbabilityTheory.logGaussianQDeriv (-β))
        (ProbabilityTheory.logGaussianQDeriv (-β)) t := by
      simpa using (hasDerivAt_id' t).mul_const (ProbabilityTheory.logGaussianQDeriv (-β))
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hcont : Continuous ψ :=
    Differentiable.continuous fun t ↦ (hderiv t).differentiableAt
  have hderiv2_neg : ∀ t : ℝ, deriv^[2] ψ t < 0 := by
    intro t
    have hfun : deriv ψ = fun u : ℝ ↦
        ProbabilityTheory.logGaussianQDeriv (u - β) -
          ProbabilityTheory.logGaussianQDeriv (-β) :=
      funext fun u ↦ (hderiv u).deriv
    have h2 : HasDerivAt (deriv ψ) (ProbabilityTheory.logGaussianQSecondDeriv (t - β)) t := by
      rw [hfun]
      have hsub := (ProbabilityTheory.hasDerivAt_logGaussianQDeriv (t - β)).comp t
        ((hasDerivAt_id' t).sub_const β)
      exact (hsub.sub (hasDerivAt_const t _)).congr_deriv (by ring)
    rw [Function.iterate_succ_apply', Function.iterate_one, h2.deriv]
    exact ProbabilityTheory.logGaussianQSecondDeriv_neg (t - β)
  have hsc : StrictConcaveOn ℝ Set.univ ψ :=
    strictConcaveOn_univ_of_deriv2_neg hcont hderiv2_neg
  have h0 : HasDerivAt ψ 0 0 := by
    simpa using hderiv 0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  change ψ θ ≤ 0
  rcases lt_trichotomy θ 0 with hθ | rfl | hθ
  · have hslope : 0 < slope ψ θ 0 :=
      hsc.lt_slope_of_hasDerivAt (Set.mem_univ θ) (Set.mem_univ 0) hθ h0
    rw [slope_def_field, hψ0, zero_sub, zero_sub] at hslope
    have hnum : 0 < -ψ θ := (div_pos_iff_of_pos_right (neg_pos.mpr hθ)).mp hslope
    linarith
  · exact hψ0.le
  · have hslope : slope ψ 0 θ < 0 :=
      hsc.slope_lt_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ θ) hθ h0
    rw [slope_def_field, hψ0, sub_zero, sub_zero] at hslope
    have hnum : ψ θ < 0 := by simpa using (div_lt_iff₀ hθ).mp hslope
    exact hnum.le

/-- Variance proxy `1` is valid for a standard Gaussian truncated to `(-∞, β)`. -/
theorem hasSubgaussianMGF_truncatedNormal_Iio_one (β : ℝ) :
    HasSubgaussianMGF
      (fun x ↦ x - ∫ y, y ∂TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β))
      1 (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)) := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)
  have hprob : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
      (EReal.bot_lt_coe β) (by simp)
  refine ⟨fun θ ↦ integrable_exp_mul_sub_const_truncatedNormal (Set.Iio β) _ θ, fun θ ↦ ?_⟩
  have hint : Integrable (fun x : ℝ ↦ Real.exp (θ * (x - ∫ y, y ∂μT))) μT :=
    integrable_exp_mul_sub_const_truncatedNormal (Set.Iio β) _ θ
  rw [← exp_cgf hint, Real.exp_le_exp]
  have hcgf := cgf_sub_integral_truncatedNormal_Iio β θ
  have hlog1 :
      Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β) =
        ProbabilityTheory.logGaussianQ (θ - β) - ProbabilityTheory.logGaussianQ (-β) := by
    rw [Real.log_div (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne',
      cdf_gaussianReal_zero_one_eq_gaussianQ,
      cdf_gaussianReal_zero_one_eq_gaussianQ,
      neg_sub, ProbabilityTheory.logGaussianQ_def, ProbabilityTheory.logGaussianQ_def]
  have hlog2 :
      gaussianPDFReal 0 1 β / cdf (gaussianReal 0 1) β =
        -ProbabilityTheory.logGaussianQDeriv (-β) := by
    rw [ProbabilityTheory.logGaussianQDeriv_def,
      ← cdf_gaussianReal_zero_one_eq_gaussianQ,
      TauCeti.Probability.gaussianPDFReal_zero_neg]
    ring
  have hle := logGaussianQ_shift_sub_le_zero β θ
  change cgf (fun x ↦ x - ∫ y, y ∂μT) μT θ ≤ ((1 : ℝ≥0) : ℝ) * θ ^ 2 / 2
  rw [hcgf, hlog1, hlog2]
  norm_num
  linarith

/-- Optimal variance proxy of a standard Gaussian truncated to `(-∞, β)` equals `1`. -/
theorem optimalVarianceProxy_truncatedNormal_Iio (β : ℝ) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)) = 1 := by
  refine optimalVarianceProxy_eq_of_isLeast (c₀ := 1) (hasSubgaussianMGF_truncatedNormal_Iio_one β)
    ?_
  intro c hc
  by_contra! hlt
  have hw : ((c : ℝ) - 1) / 2 < 0 := by
    have hc' : (c : ℝ) < 1 := NNReal.coe_lt_coe.mpr hlt
    linarith
  set w : ℝ := ((c : ℝ) - 1) / 2
  set E : ℝ := gaussianPDFReal 0 1 β / cdf (gaussianReal 0 1) β
  have hle_all : ∀ θ : ℝ,
      Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β) ≤
        w * θ ^ 2 - θ * E := by
    intro θ
    have hcgf := hc.cgf_le θ
    simp only [id_eq] at hcgf
    rw [cgf_sub_integral_truncatedNormal_Iio β θ] at hcgf
    dsimp only [w, E]
    linarith
  have hΦβ_pos : 0 < cdf (gaussianReal 0 1) β :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero β
  have hlhs : Tendsto
      (fun θ : ℝ ↦ Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β))
      atBot (𝓝 (Real.log (1 / cdf (gaussianReal 0 1) β))) := by
    have harg : Tendsto (fun θ : ℝ ↦ β - θ) atBot atTop :=
      Filter.tendsto_atTop.mpr fun M ↦ eventually_atBot.mpr ⟨β - M, fun θ hθ ↦ by linarith⟩
    have hcdf : Tendsto (fun θ : ℝ ↦ cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β)
        atBot (𝓝 (1 / cdf (gaussianReal 0 1) β)) :=
      ((tendsto_cdf_atTop (gaussianReal 0 1)).comp harg).div_const _
    exact (Real.continuousAt_log (div_pos one_pos hΦβ_pos).ne').tendsto.comp hcdf
  have hrhs : Tendsto (fun θ : ℝ ↦ w * θ ^ 2 - θ * E) atBot atBot := by
    rw [Filter.tendsto_atBot]
    intro B
    set K : ℝ := max 1 ((|E| + |B| + 1) / (-w))
    refine eventually_atBot.mpr ⟨-K, fun θ hθ ↦ ?_⟩
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : (|E| + |B| + 1) / (-w) ≤ K := le_max_right _ _
    have hnegθ : K ≤ -θ := by linarith
    have hwneg : 0 < -w := neg_pos.mpr hw
    have hlin : |E| + |B| + 1 ≤ (-w) * (-θ) := by
      have h1 := (div_le_iff₀ hwneg).mp hK2
      nlinarith
    have hpos1 : |B| + 1 ≤ (-w) * (-θ) - E := by
      linarith [le_abs_self E]
    have hprod : |B| + 1 ≤ (-θ) * ((-w) * (-θ) - E) := by
      have h1 : 1 ≤ -θ := hK1.trans hnegθ
      have hBpos : 0 ≤ |B| + 1 := by positivity
      calc
        |B| + 1 = 1 * (|B| + 1) := (one_mul _).symm
        _ ≤ (-θ) * ((-w) * (-θ) - E) := mul_le_mul h1 hpos1 hBpos (by linarith)
    have hB : -B ≤ |B| := neg_le_abs B
    nlinarith [show w * θ ^ 2 - θ * E = -((-θ) * ((-w) * (-θ) - E)) by ring]
  set L : ℝ := Real.log (1 / cdf (gaussianReal 0 1) β)
  have hev_lhs : ∀ᶠ θ in atBot, L - 1 <
      Real.log (cdf (gaussianReal 0 1) (β - θ) / cdf (gaussianReal 0 1) β) :=
    hlhs.eventually (Ioi_mem_nhds (by linarith))
  have hev_rhs : ∀ᶠ θ in atBot, w * θ ^ 2 - θ * E < L - 1 :=
    hrhs.eventually (eventually_lt_atBot (L - 1))
  obtain ⟨θ, h1, h2⟩ := (hev_lhs.and hev_rhs).exists
  linarith [hle_all θ]

/-- Optimal variance proxy of a standard Gaussian truncated to `(⊥, (β : EReal))` equals `1`. -/
theorem optimalVarianceProxy_truncatedNormal_bot_coe (β : ℝ) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1
          (Real.toEReal ⁻¹' Set.Ioo (⊥ : EReal) (β : EReal))) = 1 := by
  simpa [EReal.preimage_coe_Ioo_bot] using optimalVarianceProxy_truncatedNormal_Iio β

/-- The variance of a standard Gaussian truncated to `(-∞, β)` is strictly less than `1`. -/
theorem variance_truncatedNormal_Iio_lt_one (β : ℝ) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)] < 1 := by
  have hvar := TauCeti.Probability.variance_id_truncatedNormalMeasure (m := 0) (v := 1)
    (l := ⊥) (r := (β : EReal)) (s := Set.Iio β) one_ne_zero (EReal.bot_lt_coe β)
    (by simp) (by simp)
  simp only [NNReal.coe_one, one_mul, EReal.toReal_bot, EReal.toReal_coe, sub_zero,
    TauCeti.Probability.gaussianPDFRealEReal_bot, TauCeti.Probability.gaussianPDFRealEReal_coe,
    mul_zero, zero_sub, neg_div, neg_sq, measureReal_gaussianReal_Iio] at hvar
  rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 β] at hvar
  set x : ℝ := -β
  set φ : ℝ := gaussianPDFReal 0 1 x
  set Q : ℝ := ProbabilityTheory.gaussianQ x
  have hφ_pos : 0 < φ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hQ_pos : 0 < Q := ProbabilityTheory.gaussianQ_pos x
  have hgordon : x * Q < φ := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal x
  have hdiff : 1 + -(β * φ / Q) - (φ / Q) ^ 2 - 1 =
      (φ / Q ^ 2) * (x * Q - φ) := by
    have hx : x = -β := rfl
    rw [hx]
    field_simp [hQ_pos.ne']
    ring
  have hneg : (φ / Q ^ 2) * (x * Q - φ) < 0 :=
    mul_neg_of_pos_of_neg (div_pos hφ_pos (sq_pos_of_pos hQ_pos)) (sub_neg.mpr hgordon)
  rw [hvar]
  linarith

/-- A standard Gaussian truncated to `(-∞, β)` is never strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_truncatedNormal_Iio (β : ℝ) :
    ¬ IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)) := by
  intro hstrict
  have hEq := hstrict.eq
  rw [optimalVarianceProxy_truncatedNormal_Iio] at hEq
  have hlt : ENNReal.ofReal
      (Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Iio β)]) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (variance_nonneg _ _) |>.mpr
      (variance_truncatedNormal_Iio_lt_one β)
  exact hlt.ne hEq.symm

/-- Optimal variance proxy of a standard Gaussian truncated to `(α, ∞)` equals `1`. -/
theorem optimalVarianceProxy_truncatedNormal_Ioi (α : ℝ) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioi α)) = 1 := by
  have h := optimalVarianceProxy_truncatedNormalMeasure_neg (α : EReal) ⊤
  rw [EReal.neg_top, ← EReal.coe_neg, EReal.preimage_coe_Ioo_bot, EReal.preimage_coe_Ioo_top] at h
  rw [← h, optimalVarianceProxy_truncatedNormal_Iio (-α)]

/-- Optimal variance proxy of a standard Gaussian truncated to `((α : EReal), ⊤)` equals `1`. -/
theorem optimalVarianceProxy_truncatedNormal_coe_top (α : ℝ) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1
          (Real.toEReal ⁻¹' Set.Ioo (α : EReal) ⊤)) = 1 := by
  simpa [EReal.preimage_coe_Ioo_top] using optimalVarianceProxy_truncatedNormal_Ioi α

/-- The variance of a standard Gaussian truncated to `(α, ∞)` is strictly less than `1`. -/
theorem variance_truncatedNormal_Ioi_lt_one (α : ℝ) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioi α)] < 1 := by
  have h := variance_truncatedNormalMeasure_neg (α : EReal) ⊤
  rw [EReal.neg_top, ← EReal.coe_neg, EReal.preimage_coe_Ioo_bot, EReal.preimage_coe_Ioo_top] at h
  rw [← h]
  exact variance_truncatedNormal_Iio_lt_one (-α)

/-- A standard Gaussian truncated to `(α, ∞)` is never strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_truncatedNormal_Ioi (α : ℝ) :
    ¬ IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioi α)) := by
  have h := isStrictlySubgaussian_truncatedNormalMeasure_neg_iff (α : EReal) ⊤
  rw [EReal.neg_top, ← EReal.coe_neg, EReal.preimage_coe_Ioo_bot, EReal.preimage_coe_Ioo_top] at h
  rw [← h]
  exact not_isStrictlySubgaussian_truncatedNormal_Iio (-α)

/-- For any normal law with positive variance truncated to an interval `(a, b)` with `a < b` where
`a = ⊥` or `b = ⊤`, the optimal variance proxy equals `v`. -/
theorem optimalVarianceProxy_truncatedNormal_infinite (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) (hinf : a = ⊥ ∨ b = ⊤) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) =
      ENNReal.ofReal (v : ℝ) := by
  rw [optimalVarianceProxy_truncatedNormalMeasure_eq μ hv a b]
  have hstd1 : optimalVarianceProxy id
      (TauCeti.Probability.truncatedNormalMeasure 0 1
        (Real.toEReal ⁻¹' Set.Ioo (stdLower μ v a) (stdUpper μ v b))) = 1 := by
    rcases hinf with rfl | rfl
    · induction b with
      | bot => exact absurd hab (lt_irrefl ⊥)
      | coe β =>
        rw [stdLower_bot, stdUpper_coe]
        exact optimalVarianceProxy_truncatedNormal_bot_coe _
      | top =>
        rw [stdLower_bot, stdUpper_top]
        exact optimalVarianceProxy_truncatedNormal_bot_top 0 1
    · induction a with
      | bot =>
        rw [stdLower_bot, stdUpper_top]
        exact optimalVarianceProxy_truncatedNormal_bot_top 0 1
      | coe α =>
        rw [stdLower_coe, stdUpper_top]
        exact optimalVarianceProxy_truncatedNormal_coe_top _
      | top => exact absurd hab (lt_irrefl ⊤)
  rw [hstd1, mul_one]

/-- When at least one endpoint of `(a, b)` is infinite (`a = ⊥ ∨ b = ⊤`) and `v ≠ 0`, a truncated
normal variable is strictly sub-Gaussian iff both endpoints are infinite (`a = ⊥ ∧ b = ⊤`). -/
theorem isStrictlySubgaussian_truncatedNormal_infinite_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) (hinf : a = ⊥ ∨ b = ⊤) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) ↔
      a = ⊥ ∧ b = ⊤ := by
  rw [isStrictlySubgaussian_truncatedNormalMeasure_iff μ hv a b]
  rcases hinf with rfl | rfl
  · induction b with
    | bot => exact absurd hab (lt_irrefl ⊥)
    | coe β =>
      simp only [stdLower_bot, stdUpper_coe, EReal.preimage_coe_Ioo_bot, EReal.coe_ne_top,
        and_false, iff_false]
      exact not_isStrictlySubgaussian_truncatedNormal_Iio _
    | top =>
      simp only [stdLower_bot, stdUpper_top, and_self, iff_true]
      exact isStrictlySubgaussian_truncatedNormal_bot_top 0 1
  · induction a with
    | bot =>
      simp only [stdLower_bot, stdUpper_top, and_self, iff_true]
      exact isStrictlySubgaussian_truncatedNormal_bot_top 0 1
    | coe α =>
      simp only [stdLower_coe, stdUpper_top, EReal.preimage_coe_Ioo_top, EReal.coe_ne_bot,
        false_and, iff_false]
      exact not_isStrictlySubgaussian_truncatedNormal_Ioi _
    | top => exact absurd hab (lt_irrefl ⊤)

end InfiniteEndpoints

/-! ### 4. Closed-Form Optimal Variance Proxy Formulas -/

section ClosedForm

/-- Closed-form optimal variance proxy formula for a standard Gaussian `N(0, 1)` truncated to
`(α, β)` with `α, β : EReal`. -/
noncomputable def truncNormalStdOptVP (α β : EReal) : ℝ :=
  EReal.rec 1 (fun a : ℝ ↦
    EReal.rec 1 (fun b : ℝ ↦
      if a = -b then
        1 - 2 * b * gaussianPDFReal 0 1 b / (2 * cdf (gaussianReal 0 1) b - 1)
      else
        1 - 2 * (gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) /
          ((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)))
      1 β) 1 α

/-- Definitional unfolding of `truncNormalStdOptVP`. -/
theorem truncNormalStdOptVP_def (α β : EReal) :
    truncNormalStdOptVP α β =
      EReal.rec 1 (fun a : ℝ ↦
        EReal.rec 1 (fun b : ℝ ↦
          if a = -b then
            1 - 2 * b * gaussianPDFReal 0 1 b / (2 * cdf (gaussianReal 0 1) b - 1)
          else
            1 - 2 * (gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) /
              ((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)))
          1 β) 1 α :=
  rfl

@[simp]
theorem truncNormalStdOptVP_bot_left (β : EReal) : truncNormalStdOptVP ⊥ β = 1 :=
  rfl

@[simp]
theorem truncNormalStdOptVP_top_left (β : EReal) : truncNormalStdOptVP ⊤ β = 1 :=
  rfl

@[simp]
theorem truncNormalStdOptVP_coe_bot (a : ℝ) : truncNormalStdOptVP (a : EReal) ⊥ = 1 :=
  rfl

@[simp]
theorem truncNormalStdOptVP_coe_top (a : ℝ) : truncNormalStdOptVP (a : EReal) ⊤ = 1 :=
  rfl

@[simp]
theorem truncNormalStdOptVP_top_right (α : EReal) : truncNormalStdOptVP α ⊤ = 1 := by
  induction α <;> rfl

@[simp]
theorem truncNormalStdOptVP_bot_right (α : EReal) : truncNormalStdOptVP α ⊥ = 1 := by
  induction α <;> rfl

/-- Evaluation of `truncNormalStdOptVP` at finite endpoints `a, b : ℝ`. -/
theorem truncNormalStdOptVP_coe_coe (a b : ℝ) :
    truncNormalStdOptVP (a : EReal) (b : EReal) =
      if a = -b then
        1 - 2 * b * gaussianPDFReal 0 1 b / (2 * cdf (gaussianReal 0 1) b - 1)
      else
        1 - 2 * (gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) /
          ((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) :=
  rfl

/-- Symmetric finite-interval specialization of `truncNormalStdOptVP`. -/
theorem truncNormalStdOptVP_coe_neg_self (b : ℝ) :
    truncNormalStdOptVP ((-b : ℝ) : EReal) (b : EReal) =
      1 - 2 * b * gaussianPDFReal 0 1 b / (2 * cdf (gaussianReal 0 1) b - 1) := by
  rw [truncNormalStdOptVP_coe_coe, ite_eq_left rfl]

/-- Asymmetric finite-interval specialization of `truncNormalStdOptVP`. -/
theorem truncNormalStdOptVP_coe_of_add_ne_zero {a b : ℝ} (hsum : a + b ≠ 0) :
    truncNormalStdOptVP (a : EReal) (b : EReal) =
      1 - 2 * (gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) /
        ((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) := by
  have hne : a ≠ -b := fun h ↦ hsum (by linarith)
  rw [truncNormalStdOptVP_coe_coe, ite_eq_right hne]

/-- Relation `truncNormalStdOptVP a b = 1 - gaussC a b / gaussTheta0 a b` when `a + b ≠ 0`. -/
theorem truncNormalStdOptVP_coe_eq_one_sub_gaussC_div {a b : ℝ} (hsum : a + b ≠ 0) :
    truncNormalStdOptVP (a : EReal) (b : EReal) = 1 - gaussC a b / gaussTheta0 a b := by
  rw [truncNormalStdOptVP_coe_of_add_ne_zero hsum, gaussC_def, gaussTheta0_def, div_div,
    show (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) * ((a + b) / 2) =
      ((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) / 2 by ring,
    div_div_eq_mul_div, mul_comm _ 2]

/-- In the symmetric finite case `(-β, β)` with `β > 0`, `truncNormalStdOptVP (-β) β` coincides
with the variance of the truncated standard Gaussian. -/
theorem variance_truncatedNormal_symm_eq_truncNormalStdOptVP {β : ℝ} (hβ : 0 < β) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-β) β)] =
      truncNormalStdOptVP ((-β : ℝ) : EReal) (β : EReal) := by
  have hlt : -β < β := by linarith
  rw [TauCeti.Probability.variance_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero hlt
    subset_rfl Set.Ioo_subset_Icc_self, truncNormalStdOptVP_coe_neg_self]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, one_mul]
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Reflection symmetry of `truncNormalStdOptVP`:
`truncNormalStdOptVP (-β) (-α) = truncNormalStdOptVP α β`. -/
theorem truncNormalStdOptVP_neg (α β : EReal) :
    truncNormalStdOptVP (-β) (-α) = truncNormalStdOptVP α β := by
  induction α with
  | bot => simp
  | top => simp
  | coe a =>
    induction β with
    | bot => simp
    | top => simp
    | coe b =>
      rw [← EReal.coe_neg, ← EReal.coe_neg, truncNormalStdOptVP_coe_coe,
        truncNormalStdOptVP_coe_coe]
      by_cases hab : a = -b
      · have hab' : -b = -(-a) := by linarith
        rw [ite_eq_left hab, ite_eq_left hab', show -a = b by linarith]
      · have hab' : -b ≠ -(-a) := fun h ↦ hab (by linarith)
        rw [ite_eq_right hab, ite_eq_right hab',
          TauCeti.Probability.gaussianPDFReal_zero_neg,
          TauCeti.Probability.gaussianPDFReal_zero_neg,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
          show gaussianPDFReal 0 1 b - gaussianPDFReal 0 1 a =
            -(gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) by ring,
          show (-b + -a) * (1 - cdf (gaussianReal 0 1) a - (1 - cdf (gaussianReal 0 1) b)) =
            -((a + b) * (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) by ring,
          mul_neg, neg_div_neg_eq]

/-- Closed-form optimal variance proxy formula for a general Gaussian `N(μ, v)` truncated to
`(a, b)`. -/
noncomputable def truncNormalOptVP (μ : ℝ) (v : ℝ≥0) (a b : EReal) : ℝ :=
  (v : ℝ) * truncNormalStdOptVP (stdLower μ v a) (stdUpper μ v b)

/-- Definitional unfolding of `truncNormalOptVP`. -/
theorem truncNormalOptVP_def (μ : ℝ) (v : ℝ≥0) (a b : EReal) :
    truncNormalOptVP μ v a b =
      (v : ℝ) * truncNormalStdOptVP (stdLower μ v a) (stdUpper μ v b) :=
  rfl

/-- Infinite-endpoint case of `truncNormalOptVP`: for `a = ⊥` or `b = ⊤`, the formula yields `v`. -/
theorem truncNormalOptVP_eq_of_infinite (μ : ℝ) (v : ℝ≥0) {a b : EReal}
    (hinf : a = ⊥ ∨ b = ⊤) :
    truncNormalOptVP μ v a b = (v : ℝ) := by
  rw [truncNormalOptVP_def]
  rcases hinf with rfl | rfl
  · rw [stdLower_bot, truncNormalStdOptVP_bot_left, mul_one]
  · rw [stdUpper_top, truncNormalStdOptVP_top_right, mul_one]

/-- Non-standard asymmetric finite-interval specialization of `truncNormalOptVP`. -/
theorem truncNormalOptVP_eq_nonstandard_of_add_ne (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (hsum : a + b ≠ 2 * μ) :
    truncNormalOptVP μ v (a : EReal) (b : EReal) =
      (v : ℝ) * (1 - 2 * √(v : ℝ) / (b + a - 2 * μ) *
        ((gaussianPDFReal 0 1 ((a - μ) / √(v : ℝ)) -
            gaussianPDFReal 0 1 ((b - μ) / √(v : ℝ))) /
          (cdf (gaussianReal 0 1) ((b - μ) / √(v : ℝ)) -
            cdf (gaussianReal 0 1) ((a - μ) / √(v : ℝ))))) := by
  have hσ : √(v : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  have hstd_sum : (a - μ) / √(v : ℝ) + (b - μ) / √(v : ℝ) ≠ 0 := by
    rw [← add_div, div_ne_zero_iff]
    exact ⟨fun h ↦ hsum (by linarith), hσ⟩
  rw [truncNormalOptVP_def, stdLower_coe, stdUpper_coe,
    truncNormalStdOptVP_coe_of_add_ne_zero hstd_sum]
  congr 2
  have hden : (a - μ) / √(v : ℝ) + (b - μ) / √(v : ℝ) = (b + a - 2 * μ) / √(v : ℝ) := by
    ring
  rw [hden, div_mul_eq_div_div, div_div_eq_mul_div]
  ring

/-- Non-standard symmetric finite-interval specialization of `truncNormalOptVP`. -/
theorem truncNormalOptVP_eq_nonstandard_of_add_eq (μ : ℝ) (v : ℝ≥0) {a b : ℝ}
    (hsum : a + b = 2 * μ) :
    truncNormalOptVP μ v (a : EReal) (b : EReal) =
      (v : ℝ) * (1 - 2 * (b - μ) / √(v : ℝ) *
        (gaussianPDFReal 0 1 ((b - μ) / √(v : ℝ)) /
          (2 * cdf (gaussianReal 0 1) ((b - μ) / √(v : ℝ)) - 1))) := by
  have hneg : (a - μ) / √(v : ℝ) = -((b - μ) / √(v : ℝ)) := by
    rw [← neg_div]
    congr 1
    linarith
  rw [truncNormalOptVP_def, stdLower_coe, stdUpper_coe, hneg, truncNormalStdOptVP_coe_neg_self]
  congr 2
  ring

/-- Complete piecewise matching between `truncNormalOptVP` and the non-standard formula for all
`a < b` when `v ≠ 0`. -/
theorem truncNormalOptVP_eq_nonstandard (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : EReal) :
    truncNormalOptVP μ v a b =
      EReal.rec (v : ℝ) (fun x : ℝ ↦
        EReal.rec (v : ℝ) (fun y : ℝ ↦
          if x + y = 2 * μ then
            (v : ℝ) * (1 - 2 * (y - μ) / √(v : ℝ) *
              (gaussianPDFReal 0 1 ((y - μ) / √(v : ℝ)) /
                (2 * cdf (gaussianReal 0 1) ((y - μ) / √(v : ℝ)) - 1)))
          else
            (v : ℝ) * (1 - 2 * √(v : ℝ) / (y + x - 2 * μ) *
              ((gaussianPDFReal 0 1 ((x - μ) / √(v : ℝ)) -
                  gaussianPDFReal 0 1 ((y - μ) / √(v : ℝ))) /
                (cdf (gaussianReal 0 1) ((y - μ) / √(v : ℝ)) -
                  cdf (gaussianReal 0 1) ((x - μ) / √(v : ℝ))))))
          (v : ℝ) b) (v : ℝ) a := by
  induction a with
  | bot => exact truncNormalOptVP_eq_of_infinite μ v (Or.inl rfl)
  | top =>
    simp only [EReal.rec_top]
    rw [truncNormalOptVP_def, stdLower_top, truncNormalStdOptVP_top_left, mul_one]
  | coe x =>
    induction b with
    | bot =>
      simp only [EReal.rec_coe, EReal.rec_bot]
      rw [truncNormalOptVP_def, stdUpper_bot, truncNormalStdOptVP_bot_right, mul_one]
    | top => exact truncNormalOptVP_eq_of_infinite μ v (Or.inr rfl)
    | coe y =>
      by_cases hsum : x + y = 2 * μ
      · simp only [EReal.rec_coe, ite_eq_left hsum]
        exact truncNormalOptVP_eq_nonstandard_of_add_eq μ v hsum
      · simp only [EReal.rec_coe, ite_eq_right hsum]
        exact truncNormalOptVP_eq_nonstandard_of_add_ne μ hv hsum

/-- In the symmetric finite case `a + b = 2 * μ` with `a < b` and `v ≠ 0`, `truncNormalOptVP` equals
the variance of the truncated Gaussian. -/
theorem variance_truncatedNormal_symm_eq_truncNormalOptVP (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a < b) (hsum : a + b = 2 * μ) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure μ v (Set.Ioo a b)] =
      truncNormalOptVP μ v (a : EReal) (b : EReal) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hβ : 0 < (b - μ) / √(v : ℝ) := div_pos (by linarith) hσ
  have hneg : (a - μ) / √(v : ℝ) = -((b - μ) / √(v : ℝ)) := by
    rw [← neg_div]
    congr 1
    linarith
  have hvar := variance_truncatedNormalMeasure_eq μ hv (a : EReal) (b : EReal)
  simp only [EReal.preimage_coe_Ioo, stdLower_coe, stdUpper_coe, hneg] at hvar
  rw [hvar, variance_truncatedNormal_symm_eq_truncNormalStdOptVP hβ,
    truncNormalOptVP_def, stdLower_coe, stdUpper_coe, hneg]

/-- When `a < b`, `v ≠ 0`, and `a = ⊥ ∨ b = ⊤`, the optimal variance proxy agrees with
`ENNReal.ofReal (truncNormalOptVP μ v a b)`. -/
theorem optimalVarianceProxy_truncatedNormal_eq_ofReal_infinite (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) (hinf : a = ⊥ ∨ b = ⊤) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) =
      ENNReal.ofReal (truncNormalOptVP μ v a b) := by
  rw [optimalVarianceProxy_truncatedNormal_infinite μ hv hab hinf,
    truncNormalOptVP_eq_of_infinite μ v hinf]

end ClosedForm

end Papers.arxiv_2403_08628
