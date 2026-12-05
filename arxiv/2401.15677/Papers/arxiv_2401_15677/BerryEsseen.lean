module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.CentralLimitTheorem.PrawitzSmoothing
import Papers.arxiv_2401_15677.BerryEsseenAux

/-!
# Sharp i.i.d. Berry–Esseen Inequality with Universal Constant `1`

This module proves the classical i.i.d. Berry–Esseen inequality with universal constant `1`
(matching Section 6, Eq. (19) of `arXiv:2401.15677v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), combining Cantelli's inequality for large Lyapunov ratios with
Prawitz's (1972) two-sided smoothing inequality (`Papers.«arxiv-2401.15677».BerryEsseenAux`),
improved Feller symmetrization, convexity telescoping, and rational bounds on Gaussian tails.

## Main declarations

* `Papers.«arxiv-2401.15677».abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`:
  pointwise `≤ x` standardized i.i.d. Berry–Esseen inequality with universal constant `1`.
* `Papers.«arxiv-2401.15677».abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one`:
  pointwise `< x` standardized i.i.d. Berry–Esseen inequality with universal constant `1`.
* `Papers.«arxiv-2401.15677».sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`:
  Kolmogorov `sSup` form (`≤ x`) for general-mean i.i.d. sums with universal constant `1`.
* `Papers.«arxiv-2401.15677».sSup_abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one`:
  exact zero-mean `< a` Kolmogorov `sSup` form matching Section 6, Eq. (19) of
  `arXiv:2401.15677v1`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 6 (`Second-order_asymptotics.tex`):
* Unnumbered Berry–Esseen Theorem, Eq. (19) (`Second-order_asymptotics.tex`, lines 42–48):
  `Papers.«arxiv-2401.15677».sSup_abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one`,
  `Papers.«arxiv-2401.15677».sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`,
  `Papers.«arxiv-2401.15677».abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one`, and
  `Papers.«arxiv-2401.15677».abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate NNReal Topology
open Papers.arxiv_2401_15677.BerryEsseenAux

namespace Papers.arxiv_2401_15677

/-! ### 1. Sharp Characteristic-Function Estimates and Telescoping -/

private lemma one_le_third_abs_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) :
    1 ≤ ∫ y : ℝ, |y| ^ 3 ∂μ := by
  have h := ProbabilityTheory.sqrt_integral_sq_pow_three_le hint3
  rw [hvar, Real.sqrt_one, one_pow] at h
  exact h

private lemma charFunTaylorPoly_two_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ y : ℝ, y ∂μ = 0) (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) (s : ℝ) :
    ProbabilityTheory.charFunTaylorPoly μ 2 s = ((1 - s ^ 2 / 2 : ℝ) : ℂ) := by
  rw [ProbabilityTheory.charFunTaylorPoly_succ, ProbabilityTheory.charFunTaylorPoly_succ,
    ProbabilityTheory.charFunTaylorPoly_zero_left]
  simp only [probReal_univ, zero_add, pow_one, hmean, Complex.ofReal_zero, mul_zero, add_zero]
  have hvar2 : ∫ x : ℝ, x ^ (1 + 1) ∂μ = 1 := hvar
  rw [hvar2, Complex.ofReal_one, mul_one]
  have hfac : ((1 + 1).factorial : ℂ) = 2 := by norm_num [Nat.factorial]
  rw [hfac, show (1 + 1 : ℕ) = 2 from rfl, mul_pow, Complex.I_sq]
  push_cast; ring

private lemma norm_charFun_le_exp_fifth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) (s : ℝ) :
    ‖charFun μ s‖ ≤ Real.exp (-(s ^ 2 / 2) + (1 / 5 : ℝ) * |s| ^ 3 * ∫ y : ℝ, |y| ^ 3 ∂μ) := by
  have h1 : Integrable (fun y : ℝ ↦ y) μ := by
    simpa only [pow_one] using
      ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 1 ≤ 3) hint3
  have h2 := ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hint3
  have h1abs : Integrable (fun y : ℝ ↦ |y|) μ := h1.abs
  have habs2 : Integrable (fun y : ℝ ↦ |y| * y) μ := by
    refine h2.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    simp [Real.norm_eq_abs, sq]
  have hrho_ge1 : 1 ≤ ∫ y : ℝ, |y| ^ 3 ∂μ := one_le_third_abs_moment hint3 hvar
  have hEabs_le : ∫ y : ℝ, |y| ∂μ ≤ ∫ y : ℝ, |y| ^ 3 ∂μ := by
    have hpt : ∫ y : ℝ, (3 * |y|) ∂μ ≤ ∫ y : ℝ, (2 + |y| ^ 3) ∂μ :=
      integral_mono (h1abs.const_mul 3) ((integrable_const 2).fun_add hint3) fun y ↦ by
        nlinarith [mul_nonneg (sq_nonneg (|y| - 1)) (by positivity : 0 ≤ |y| + 2)]
    rw [integral_const_mul, integral_add (integrable_const 2) hint3, integral_const,
      probReal_univ, one_smul] at hpt
    linarith
  have hnorm_sq : ‖charFun μ s‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (s * (p.1 - p.2)) ∂(μ.prod μ) := by
    have hcexp_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (((s * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)) (μ.prod μ) :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hprod : ((‖charFun μ s‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp (((s * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) ∂(μ.prod μ) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← charFun_neg, charFun_apply_real,
        charFun_apply_real, ← integral_prod_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    have hre := congrArg RCLike.re hprod
    rw [← integral_re hcexp_int] at hre
    change ‖charFun μ s‖ ^ 2 = _ at hre
    exact hre.trans <| integral_congr_ae <| ae_of_all _ fun p ↦ by
      change (Complex.exp (((s * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)).re = _
      rw [Complex.exp_ofReal_mul_I_re]
  have hp_cos : Integrable (fun p : ℝ × ℝ ↦ Real.cos (s * (p.1 - p.2))) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hp_sq1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := h2.comp_fst μ
  have hp_sq2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := h2.comp_snd μ
  have hp_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := h1.mul_prod h1
  have hp_diff_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ.prod μ) :=
    ((hp_sq1.fun_add hp_sq2).sub (hp_mul.const_mul 2)).congr (ae_of_all _ fun _ ↦ by
      simp only [Pi.sub_apply]; ring)
  have hp_abs1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ 3) (μ.prod μ) := hint3.comp_fst μ
  have hp_abs2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ 3) (μ.prod μ) := hint3.comp_snd μ
  have hp_cross1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| * p.2 ^ 2) (μ.prod μ) := h1abs.mul_prod h2
  have hp_cross2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * |p.2|) (μ.prod μ) := h2.mul_prod h1abs
  have hp_odd1 : Integrable (fun p : ℝ × ℝ ↦ (|p.1| * p.1) * p.2) (μ.prod μ) := habs2.mul_prod h1
  have hp_odd2 : Integrable (fun p : ℝ × ℝ ↦ p.1 * (|p.2| * p.2)) (μ.prod μ) := h1.mul_prod habs2
  let M3 : ℝ × ℝ → ℝ := fun p ↦
    |p.1| ^ 3 + |p.2| ^ 3 + |p.1| * p.2 ^ 2 + p.1 ^ 2 * |p.2| -
      2 * ((|p.1| * p.1) * p.2) - 2 * (p.1 * (|p.2| * p.2))
  have hM3_s1 : Integrable (fun p : ℝ × ℝ ↦
      |p.1| ^ 3 + |p.2| ^ 3 + |p.1| * p.2 ^ 2 + p.1 ^ 2 * |p.2| -
        2 * ((|p.1| * p.1) * p.2)) (μ.prod μ) :=
    (((hp_abs1.fun_add hp_abs2).fun_add hp_cross1).fun_add hp_cross2).sub (hp_odd1.const_mul 2)
  have hM3_int : Integrable M3 (μ.prod μ) := hM3_s1.sub (hp_odd2.const_mul 2)
  have hM3_ge : ∀ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ≤ M3 p := fun p ↦ by
    have h2' : |p.1 - p.2| ^ 3 = |p.1 - p.2| * (p.1 - p.2) ^ 2 := by
      rw [← sq_abs (p.1 - p.2)]; ring
    have h3' : |p.1 - p.2| * (p.1 - p.2) ^ 2 ≤ (|p.1| + |p.2|) * (p.1 - p.2) ^ 2 :=
      mul_le_mul_of_nonneg_right (abs_sub p.1 p.2) (sq_nonneg _)
    have h4' : (|p.1| + |p.2|) * (p.1 - p.2) ^ 2 = M3 p := by
      calc (|p.1| + |p.2|) * (p.1 - p.2) ^ 2
          = |p.1| * p.1 ^ 2 + |p.2| * p.2 ^ 2 + |p.1| * p.2 ^ 2 + p.1 ^ 2 * |p.2| -
              2 * ((|p.1| * p.1) * p.2) - 2 * (p.1 * (|p.2| * p.2)) := by ring
        _ = M3 p := by dsimp [M3]; rw [← sq_abs p.1, ← sq_abs p.2]; ring
    linarith
  have hM3_val : ∫ p : ℝ × ℝ, M3 p ∂(μ.prod μ) ≤ 4 * ∫ y : ℝ, |y| ^ 3 ∂μ := by
    dsimp [M3]
    rw [integral_sub hM3_s1 (hp_odd2.const_mul 2),
      integral_sub (((hp_abs1.fun_add hp_abs2).fun_add hp_cross1).fun_add hp_cross2)
        (hp_odd1.const_mul 2),
      integral_add ((hp_abs1.fun_add hp_abs2).fun_add hp_cross1) hp_cross2,
      integral_add (hp_abs1.fun_add hp_abs2) hp_cross1,
      integral_add hp_abs1 hp_abs2,
      integral_const_mul, integral_const_mul,
      show ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = ∫ y : ℝ, |y| ^ 3 ∂μ by
        simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ |y| ^ 3) (g := fun _ ↦ 1),
      show ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = ∫ y : ℝ, |y| ^ 3 ∂μ by
        simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ ↦ 1) (g := fun y ↦ |y| ^ 3),
      integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ |y|) (g := fun y ↦ y ^ 2),
      integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ y ^ 2) (g := fun y ↦ |y|),
      integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ |y| * y) (g := fun y ↦ y),
      integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ y) (g := fun y ↦ |y| * y),
      hvar, hmean]
    linarith [hEabs_le]
  have hdiff_val : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 := by
    have hrew : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
        fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2) := by ext p; ring
    rw [hrew, integral_sub (hp_sq1.fun_add hp_sq2) (hp_mul.const_mul 2),
      integral_add hp_sq1 hp_sq2, integral_const_mul,
      show ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ y : ℝ, y ^ 2 ∂μ by
        simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ y ^ 2) (g := fun _ ↦ 1),
      show ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ y : ℝ, y ^ 2 ∂μ by
        simpa using integral_prod_mul (μ := μ) (ν := μ) (f := fun _ ↦ 1) (g := fun y ↦ y ^ 2),
      integral_prod_mul (μ := μ) (ν := μ) (f := fun y ↦ y) (g := fun y ↦ y), hvar, hmean]
    ring
  have hcos_le : ∫ p : ℝ × ℝ, Real.cos (s * (p.1 - p.2)) ∂(μ.prod μ) ≤
      1 - s ^ 2 + (2 / 5 : ℝ) * |s| ^ 3 * ∫ y : ℝ, |y| ^ 3 ∂μ := by
    let g : ℝ × ℝ → ℝ := fun p ↦
      1 - (s ^ 2 / 2) * (p.1 - p.2) ^ 2 + (|s| ^ 3 / 10) * M3 p
    have hg1_int : Integrable (fun p : ℝ × ℝ ↦ 1 - (s ^ 2 / 2) * (p.1 - p.2) ^ 2) (μ.prod μ) :=
      (integrable_const 1).sub (hp_diff_sq.const_mul _)
    have hg_int : Integrable g (μ.prod μ) := hg1_int.fun_add (hM3_int.const_mul _)
    have hmono := integral_mono hp_cos hg_int fun p ↦ by
      dsimp [g]
      have hc := cos_le_one_sub_sq_div_two_add_abs_cube_div_ten (s * (p.1 - p.2))
      rw [mul_pow, abs_mul, mul_pow] at hc
      linarith [mul_le_mul_of_nonneg_left (hM3_ge p) (by positivity : 0 ≤ |s| ^ 3 / 10)]
    have hg_val : ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) =
        1 - s ^ 2 + (|s| ^ 3 / 10) * ∫ p : ℝ × ℝ, M3 p ∂(μ.prod μ) := by
      dsimp [g]
      rw [integral_add hg1_int (hM3_int.const_mul _),
        integral_sub (integrable_const 1) (hp_diff_sq.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul, hdiff_val]
      ring
    rw [hg_val] at hmono
    have h4 := mul_le_mul_of_nonneg_left hM3_val (by positivity : 0 ≤ |s| ^ 3 / 10)
    linarith
  refine le_of_sq_le_sq ?_ (Real.exp_nonneg _)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  refine (hnorm_sq.trans_le hcos_le).trans ?_
  have harg : 1 - s ^ 2 + (2 / 5 : ℝ) * |s| ^ 3 * ∫ y : ℝ, |y| ^ 3 ∂μ =
      (2 * (-(s ^ 2 / 2) + (1 / 5 : ℝ) * |s| ^ 3 * ∫ y : ℝ, |y| ^ 3 ∂μ)) + 1 := by ring
  rw [harg]
  exact Real.add_one_le_exp _

private lemma norm_charFun_le_exp_sixth_of_small {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 7 / 5) :
    ‖charFun μ s‖ ≤ Real.exp (-(s ^ 2 / 2) + s ^ 3 * (∫ y : ℝ, |y| ^ 3 ∂μ) / 6) := by
  have h := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := 2) hint3 s
  rw [charFunTaylorPoly_two_eq hmean hvar s, abs_of_nonneg hs0] at h
  have h6 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have h1s : 0 ≤ 1 - s ^ 2 / 2 := by nlinarith
  have htri : ‖charFun μ s‖ ≤ (1 - s ^ 2 / 2) + s ^ 3 * (∫ y : ℝ, |y| ^ 3 ∂μ) / 6 := by
    have hnorm_p : ‖((1 - s ^ 2 / 2 : ℝ) : ℂ)‖ = 1 - s ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1s]
    have htri' := norm_add_le (charFun μ s - ((1 - s ^ 2 / 2 : ℝ) : ℂ)) ((1 - s ^ 2 / 2 : ℝ) : ℂ)
    rw [sub_add_cancel, hnorm_p] at htri'
    linarith
  refine htri.trans ?_
  rw [show (1 - s ^ 2 / 2) + s ^ 3 * (∫ y : ℝ, |y| ^ 3 ∂μ) / 6 =
      (-(s ^ 2 / 2) + s ^ 3 * (∫ y : ℝ, |y| ^ 3 ∂μ) / 6) + 1 by ring]
  exact Real.add_one_le_exp _

private lemma norm_charFun_sub_exp_le_121_500 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 7 / 5) :
    ‖charFun μ s - Complex.exp (-(s ^ 2 / 2))‖ ≤
      (121 / 500 : ℝ) * s ^ 3 * ∫ y : ℝ, |y| ^ 3 ∂μ := by
  let ρ : ℝ := ∫ y : ℝ, |y| ^ 3 ∂μ
  have hrho_ge1 : 1 ≤ ρ := one_le_third_abs_moment hint3 hvar
  have h2 := ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hint3
  have hcos_int : Integrable (fun y : ℝ ↦ Real.cos (s * y)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  have hsub2_int : Integrable (fun y : ℝ ↦ 1 - (s ^ 2 / 2) * y ^ 2) μ :=
    (integrable_const (1 : ℝ)).sub (h2.const_mul (s ^ 2 / 2))
  have hre_ge : 1 - s ^ 2 / 2 ≤ (charFun μ s).re := by
    rw [ProbabilityTheory.charFun_re_eq_integral_cos]
    have hmono := integral_mono hsub2_int hcos_int fun y ↦ by
      have hc := one_sub_sq_div_two_le_cos (s * y)
      rw [mul_pow] at hc; linarith
    rw [integral_sub (integrable_const 1) (h2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hvar] at hmono
    linarith
  have hre_le : (charFun μ s).re ≤ 1 - s ^ 2 / 2 + s ^ 3 * ρ / 10 := by
    rw [ProbabilityTheory.charFun_re_eq_integral_cos]
    have hmono := integral_mono hcos_int (hsub2_int.fun_add (hint3.const_mul (s ^ 3 / 10)))
      fun y ↦ by
        have hc := cos_le_one_sub_sq_div_two_add_abs_cube_div_ten (s * y)
        rw [mul_pow, abs_mul, abs_of_nonneg hs0, mul_pow] at hc
        linarith
    rw [integral_add hsub2_int (hint3.const_mul _),
      integral_sub (integrable_const 1) (h2.const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, hvar] at hmono
    dsimp [ρ]; linarith
  have hexp_ge : 1 - s ^ 2 / 2 ≤ Real.exp (-(s ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-(s ^ 2 / 2))]
  have hexp_le : Real.exp (-(s ^ 2 / 2)) ≤ 1 - s ^ 2 / 2 + (7 / 40 : ℝ) * s ^ 3 * ρ := by
    have h1 := exp_neg_le_one_sub_add_sq_div_two (by positivity : 0 ≤ s ^ 2 / 2)
    have h2' : (s ^ 2 / 2) ^ 2 / 2 ≤ (7 / 40 : ℝ) * s ^ 3 * ρ := by
      have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
      have hcmp : s / 8 ≤ (7 / 40 : ℝ) * ρ := by nlinarith
      nlinarith
    linarith
  have hre_diff : |(charFun μ s - Complex.exp (-(s ^ 2 / 2))).re| ≤ (7 / 40 : ℝ) * s ^ 3 * ρ := by
    have hce : (Complex.exp (-((s : ℂ) ^ 2 / 2))).re = Real.exp (-(s ^ 2 / 2)) := by
      rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [Complex.sub_re, hce]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [pow_nonneg hs0 3, hrho_ge1]
  have him_diff : |(charFun μ s - Complex.exp (-(s ^ 2 / 2))).im| ≤ s ^ 3 * ρ / 6 := by
    have h := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := 2) hint3 s
    rw [charFunTaylorPoly_two_eq hmean hvar s, abs_of_nonneg hs0] at h
    have h6 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    have hce : (Complex.exp (-((s : ℂ) ^ 2 / 2))).im = 0 := by
      rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.ofReal_im]
    have him_eq : (charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))).im =
        (charFun μ s - ((1 - s ^ 2 / 2 : ℝ) : ℂ)).im := by
      rw [Complex.sub_im, Complex.sub_im, hce, Complex.ofReal_im]
    rw [him_eq]
    exact (Complex.abs_im_le_norm _).trans (by dsimp [ρ]; linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))).re ^ 2 ≤
      ((7 / 40 : ℝ) * s ^ 3 * ρ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_diff 2
  have h2' : (charFun μ s - Complex.exp (-((s : ℂ) ^ 2 / 2))).im ^ 2 ≤
      (s ^ 3 * ρ / 6) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_diff 2
  have hnum : (7 / 40 : ℝ) ^ 2 + (1 / 6 : ℝ) ^ 2 ≤ (121 / 500 : ℝ) ^ 2 := by norm_num
  have hfac : 0 ≤ (s ^ 3 * ρ) ^ 2 := sq_nonneg _
  nlinarith [h1, h2', hnum, hfac]

private lemma sum_exp_mul_le (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * d)) ≤
      (n : ℝ) / 2 * (1 + Real.exp (((n - 1 : ℕ) : ℝ) * d)) := by
  rcases n with _ | m
  · simp
  · have hpair : ∀ k ∈ Finset.range (m + 1),
        Real.exp ((k : ℝ) * d) + Real.exp (((m - k : ℕ) : ℝ) * d) ≤
          1 + Real.exp ((m : ℝ) * d) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have ha : 1 ≤ Real.exp ((k : ℝ) * d) := Real.one_le_exp (by positivity)
      have hb : 1 ≤ Real.exp (((m - k : ℕ) : ℝ) * d) := Real.one_le_exp (by positivity)
      have hprod : Real.exp ((k : ℝ) * d) * Real.exp (((m - k : ℕ) : ℝ) * d) =
          Real.exp ((m : ℝ) * d) := by
        rw [← Real.exp_add]; congr 1
        rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hkm]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have hsum_rev : (∑ k ∈ Finset.range (m + 1), Real.exp (((m - k : ℕ) : ℝ) * d)) =
        ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * d) := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun k ↦ Real.exp ((k : ℝ) * d)) (m + 1)
    have hsum := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, hsum_rev, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    simp only [Nat.add_sub_cancel]
    linarith

private lemma norm_pow_sub_pow_le_of_exp {n : ℕ} {z w : ℂ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ A) :
    ‖z ^ n - w ^ n‖ ≤ ‖z - w‖ * ((n : ℝ) / 2 * (A ^ (n - 1) + B ^ (n - 1))) := by
  have hgeom : z ^ n - w ^ n = (z - w) * ∑ k ∈ Finset.range n, z ^ k * w ^ (n - 1 - k) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsub : ∀ k ∈ Finset.range m, m + 1 - 1 - k = (m - 1 - k) + 1 := fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk; omega
      have hrew : (∑ k ∈ Finset.range m, z ^ k * w ^ (m + 1 - 1 - k)) =
          w * ∑ k ∈ Finset.range m, z ^ k * w ^ (m - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsub k hk, pow_succ]; ring
      rw [hrew, show (z - w) * (w * ∑ k ∈ Finset.range m, z ^ k * w ^ (m - 1 - k)) =
          w * ((z - w) * ∑ k ∈ Finset.range m, z ^ k * w ^ (m - 1 - k)) by ring, ← ih]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      ring
  rw [hgeom, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsum_le : ‖∑ k ∈ Finset.range n, z ^ k * w ^ (n - 1 - k)‖ ≤
      ∑ k ∈ Finset.range n, B ^ k * A ^ (n - 1 - k) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k)
      (pow_le_pow_left₀ (norm_nonneg _) hw (n - 1 - k)) (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (hA.le.trans hAB) _)
  refine hsum_le.trans ?_
  let d : ℝ := Real.log (B / A)
  have hB : 0 < B := hA.trans_le hAB
  have hd : 0 ≤ d := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hed : Real.exp d = B / A := Real.exp_log (div_pos hB hA)
  have hterm : ∀ k ∈ Finset.range n, B ^ k * A ^ (n - 1 - k) =
      A ^ (n - 1) * Real.exp ((k : ℝ) * d) := fun k hk ↦ by
    have hk_le : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    rw [Real.exp_nat_mul, hed, div_pow]
    have hsplit : A ^ (n - 1) = A ^ k * A ^ (n - 1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hsplit]
    field_simp [(pow_pos hA k).ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hend : A ^ (n - 1) * Real.exp (((n - 1 : ℕ) : ℝ) * d) = B ^ (n - 1) := by
    rw [Real.exp_nat_mul, hed, div_pow, mul_div_cancel₀ _ (pow_pos hA _).ne']
  calc A ^ (n - 1) * ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * d)
      ≤ A ^ (n - 1) * ((n : ℝ) / 2 * (1 + Real.exp (((n - 1 : ℕ) : ℝ) * d))) :=
        mul_le_mul_of_nonneg_left (sum_exp_mul_le n hd) (pow_nonneg hA.le _)
    _ = (n : ℝ) / 2 * (A ^ (n - 1) + B ^ (n - 1)) := by
        rw [show A ^ (n - 1) * ((n : ℝ) / 2 * (1 + Real.exp (((n - 1 : ℕ) : ℝ) * d))) =
            (n : ℝ) / 2 * (A ^ (n - 1) + A ^ (n - 1) * Real.exp (((n - 1 : ℕ) : ℝ) * d)) by ring,
          hend]

/-! ### 2. Rational Constant Assembly for Ranges A and B -/

private lemma inv_mul_exp_neg_div_sq_mono {A : ℝ} {L1 L2 : ℝ} (hL1 : 0 < L1) (hL12 : L1 ≤ L2)
    (hL2A : L2 ^ 2 ≤ 2 * A) :
    L1⁻¹ * Real.exp (-(A / L1 ^ 2)) ≤ L2⁻¹ * Real.exp (-(A / L2 ^ 2)) := by
  let f : ℝ → ℝ := fun L ↦ L⁻¹ * Real.exp (-(A / L ^ 2))
  have hd : ∀ L ∈ Set.Icc L1 L2,
      HasDerivAt f ((2 * A - L ^ 2) / L ^ 4 * Real.exp (-(A / L ^ 2))) L := fun L hL ↦ by
    have hL_pos : 0 < L := hL1.trans_le hL.1
    have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(L ^ 2)⁻¹) L := hasDerivAt_inv hL_pos.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ -(A / x ^ 2)) (2 * A / L ^ 3) L := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * L) L := by simpa using hasDerivAt_pow 2 L
      refine ((hasDerivAt_const L A).div hp (pow_pos hL_pos 2).ne').neg.congr_deriv ?_
      field_simp [hL_pos.ne']; ring
    refine (h1.mul h2.exp).congr_deriv ?_
    field_simp [hL_pos.ne']; ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc L1 L2)
    (fun L hL ↦ (hd L hL).continuousAt.continuousWithinAt)
    (fun L hL ↦ (hd L (interior_subset hL)).differentiableAt.differentiableWithinAt)
    (fun L hL ↦ by
      have hL_icc := interior_subset hL
      rw [(hd L hL_icc).deriv]
      have hL_pos : 0 < L := hL1.trans_le hL_icc.1
      have hsq : L ^ 2 ≤ 2 * A := (pow_le_pow_left₀ hL_pos.le hL_icc.2 2).trans hL2A
      exact mul_nonneg (div_nonneg (by linarith) (pow_nonneg hL_pos.le 4)) (Real.exp_pos _).le)
    ⟨le_rfl, hL12⟩ ⟨hL12, le_rfl⟩ hL12

private lemma rangeA_const_le_one {r L : ℝ} (hr : 6 / 7 ≤ r) (hL0 : 0 < L) (hLA : L ≤ 2 / 5) :
    (121 / 3000 : ℝ) * (√Real.pi / 4) *
        (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r))) +
      (L / (3 * (7 / 5 : ℝ) ^ 2)) *
        (Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) / (6 / 25 : ℝ) +
          Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2)))) +
      (√(Real.pi / 2) / (19 / 10 : ℝ) -
        (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 *
          (1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))))) +
      L / (Real.pi * (19 / 10 : ℝ) ^ 2) * Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤ 1 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt_pi : √Real.pi ≤ 17725 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hsqrt_pi2 : √(Real.pi / 2) ≤ 12534 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hs0 : (3273 / 5000 : ℝ) ≤ √(r / 2) :=
    Real.le_sqrt_of_sq_le (by linarith [show (3273 / 5000 : ℝ) ^ 2 ≤ 3 / 7 by norm_num])
  have hs1 : (239 / 500 : ℝ) ≤ √((4 / 15 : ℝ) * r) :=
    Real.le_sqrt_of_sq_le (by linarith [show (239 / 500 : ℝ) ^ 2 ≤ 8 / 35 by norm_num])
  have h1a : (121 / 3000 : ℝ) * (√Real.pi / 4) *
      (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r))) ≤
      (121 / 3000 : ℝ) * ((17725 / 10000 : ℝ) / 4) *
        (1 / ((3 / 7 : ℝ) * (3273 / 5000)) + 1 / ((8 / 35 : ℝ) * (239 / 500))) := by
    have ha0 : (3 / 7 : ℝ) * (3273 / 5000) ≤ (r / 2) * √(r / 2) :=
      mul_le_mul (by linarith) hs0 (by norm_num) (by linarith)
    have ha1 : (8 / 35 : ℝ) * (239 / 500) ≤ ((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r) :=
      mul_le_mul (by linarith) hs1 (by norm_num) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      (add_le_add (one_div_le_one_div_of_le (by norm_num) ha0)
        (one_div_le_one_div_of_le (by norm_num) ha1)) (by positivity) (by positivity)
  have hLsq : L ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le hLA 2
  have he1 : Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) ≤
      (1 + (147 / 100 : ℝ) + (147 / 100 : ℝ) ^ 2 / 2 + (147 / 100 : ℝ) ^ 3 / 6 +
        (147 / 100 : ℝ) ^ 4 / 24 + (147 / 100 : ℝ) ^ 5 / 120)⁻¹ := by
    have hmono : Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) ≤
        Real.exp (-(147 / 100 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / (2 / 5 : ℝ) ^ 2 ≤
          (3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hL0) hLsq
      norm_num at hdiv; linarith
    exact hmono.trans (exp_neg_le_inv_taylor6 (by norm_num))
  have he2 : Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (1 + (49 / 8 : ℝ) + (49 / 8 : ℝ) ^ 2 / 2 + (49 / 8 : ℝ) ^ 3 / 6 +
        (49 / 8 : ℝ) ^ 4 / 24 + (49 / 8 : ℝ) ^ 5 / 120)⁻¹ := by
    have hmono : Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2))) ≤ Real.exp (-(49 / 8 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (7 / 5 : ℝ) ^ 2 / (2 * (2 / 5 : ℝ) ^ 2) ≤ (7 / 5 : ℝ) ^ 2 / (2 * L ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      norm_num at hdiv; linarith
    exact hmono.trans (exp_neg_le_inv_taylor6 (by norm_num))
  have he3 : Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (1 + (361 / 32 : ℝ) + (361 / 32 : ℝ) ^ 2 / 2 + (361 / 32 : ℝ) ^ 3 / 6 +
        (361 / 32 : ℝ) ^ 4 / 24 + (361 / 32 : ℝ) ^ 5 / 120)⁻¹ := by
    have hmono : Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤ Real.exp (-(361 / 32 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (19 / 10 : ℝ) ^ 2 / (2 * (2 / 5 : ℝ) ^ 2) ≤ (19 / 10 : ℝ) ^ 2 / (2 * L ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      norm_num at hdiv; linarith
    exact hmono.trans (exp_neg_le_inv_taylor6 (by norm_num))
  have h1b : (L / (3 * (7 / 5 : ℝ) ^ 2)) *
      (Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) / (6 / 25 : ℝ) +
        Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2)))) ≤
      ((2 / 5 : ℝ) / (3 * (7 / 5 : ℝ) ^ 2)) *
        ((1 + (147 / 100 : ℝ) + (147 / 100 : ℝ) ^ 2 / 2 + (147 / 100 : ℝ) ^ 3 / 6 +
            (147 / 100 : ℝ) ^ 4 / 24 + (147 / 100 : ℝ) ^ 5 / 120)⁻¹ / (6 / 25 : ℝ) +
          (1 + (49 / 8 : ℝ) + (49 / 8 : ℝ) ^ 2 / 2 + (49 / 8 : ℝ) ^ 3 / 6 +
            (49 / 8 : ℝ) ^ 4 / 24 + (49 / 8 : ℝ) ^ 5 / 120)⁻¹) :=
    mul_le_mul (div_le_div_of_nonneg_right hLA (by norm_num))
      (add_le_add (div_le_div_of_nonneg_right he1 (by norm_num)) he2) (by positivity) (by norm_num)
  have h2 : √(Real.pi / 2) / (19 / 10 : ℝ) -
      (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 *
        (1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2)))) ≤
      (12534 / 10000 : ℝ) / (19 / 10 : ℝ) := by
    have hnn : 0 ≤ (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 *
        (1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2)))) :=
      mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    have hdiv : √(Real.pi / 2) / (19 / 10 : ℝ) ≤ (12534 / 10000 : ℝ) / (19 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hsqrt_pi2 (by norm_num)
    linarith
  have h3 : L / (Real.pi * (19 / 10 : ℝ) ^ 2) *
      Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (2 / 5 : ℝ) / ((3.1415 : ℝ) * (19 / 10 : ℝ) ^ 2) *
        (1 + (361 / 32 : ℝ) + (361 / 32 : ℝ) ^ 2 / 2 + (361 / 32 : ℝ) ^ 3 / 6 +
          (361 / 32 : ℝ) ^ 4 / 24 + (361 / 32 : ℝ) ^ 5 / 120)⁻¹ :=
    mul_le_mul (div_le_div₀ (by norm_num) hLA (by positivity) (by nlinarith))
      he3 (Real.exp_pos _).le (by norm_num)
  have hnum :
      (121 / 3000 : ℝ) * ((17725 / 10000 : ℝ) / 4) *
        (1 / ((3 / 7 : ℝ) * (3273 / 5000)) + 1 / ((8 / 35 : ℝ) * (239 / 500))) +
      ((2 / 5 : ℝ) / (3 * (7 / 5 : ℝ) ^ 2)) *
        ((1 + (147 / 100 : ℝ) + (147 / 100 : ℝ) ^ 2 / 2 + (147 / 100 : ℝ) ^ 3 / 6 +
            (147 / 100 : ℝ) ^ 4 / 24 + (147 / 100 : ℝ) ^ 5 / 120)⁻¹ / (6 / 25 : ℝ) +
          (1 + (49 / 8 : ℝ) + (49 / 8 : ℝ) ^ 2 / 2 + (49 / 8 : ℝ) ^ 3 / 6 +
            (49 / 8 : ℝ) ^ 4 / 24 + (49 / 8 : ℝ) ^ 5 / 120)⁻¹) +
      (12534 / 10000 : ℝ) / (19 / 10 : ℝ) +
      (2 / 5 : ℝ) / ((3.1415 : ℝ) * (19 / 10 : ℝ) ^ 2) *
        (1 + (361 / 32 : ℝ) + (361 / 32 : ℝ) ^ 2 / 2 + (361 / 32 : ℝ) ^ 3 / 6 +
          (361 / 32 : ℝ) ^ 4 / 24 + (361 / 32 : ℝ) ^ 5 / 120)⁻¹ ≤ 1 := by norm_num
  linarith [h1a, h1b, h2, h3, hnum]

private lemma rangeB_const_le_one {r L : ℝ} (hr : 3 / 4 ≤ r) (hLB : 2 / 5 < L)
    (hLhi : L < 11 / 20) :
    (121 / 3000 : ℝ) * (√Real.pi / 4) *
        (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r))) +
      (((19 / 10 : ℝ) - 7 / 5) / (3 * (7 / 5 : ℝ))) *
        (L⁻¹ * Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) +
          L⁻¹ * Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2)))) +
      (√(Real.pi / 2) / (19 / 10 : ℝ) -
        (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 *
          (1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))))) +
      L / (Real.pi * (19 / 10 : ℝ) ^ 2) * Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤ 1 := by
  have hL0 : 0 < L := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt_pi : √Real.pi ≤ 17725 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hsqrt_pi2 : √(Real.pi / 2) ≤ 12534 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hs0 : (6123 / 10000 : ℝ) ≤ √(r / 2) :=
    Real.le_sqrt_of_sq_le (by linarith [show (6123 / 10000 : ℝ) ^ 2 ≤ 3 / 8 by norm_num])
  have hs1 : (559 / 1250 : ℝ) ≤ √((4 / 15 : ℝ) * r) :=
    Real.le_sqrt_of_sq_le (by linarith [show (559 / 1250 : ℝ) ^ 2 ≤ 1 / 5 by norm_num])
  have h1a : (121 / 3000 : ℝ) * (√Real.pi / 4) *
      (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r))) ≤
      (121 / 3000 : ℝ) * ((17725 / 10000 : ℝ) / 4) *
        (1 / ((3 / 8 : ℝ) * (6123 / 10000)) + 1 / ((1 / 5 : ℝ) * (559 / 1250))) := by
    have ha0 : (3 / 8 : ℝ) * (6123 / 10000) ≤ (r / 2) * √(r / 2) :=
      mul_le_mul (by linarith) hs0 (by norm_num) (by linarith)
    have ha1 : (1 / 5 : ℝ) * (559 / 1250) ≤ ((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r) :=
      mul_le_mul (by linarith) hs1 (by norm_num) (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      (add_le_add (one_div_le_one_div_of_le (by norm_num) ha0)
        (one_div_le_one_div_of_le (by norm_num) ha1)) (by positivity) (by positivity)
  have hm1 : L⁻¹ * Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) ≤
      (11 / 20 : ℝ)⁻¹ * Real.exp (-(2352 / 3025 : ℝ)) := by
    have h := inv_mul_exp_neg_div_sq_mono (A := (3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2) hL0 hLhi.le
      (by norm_num)
    refine h.trans_eq ?_; norm_num
  have hm2 : L⁻¹ * Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (11 / 20 : ℝ)⁻¹ * Real.exp (-(392 / 121 : ℝ)) := by
    have h := inv_mul_exp_neg_div_sq_mono (A := (7 / 5 : ℝ) ^ 2 / 2) hL0 hLhi.le (by norm_num)
    simp only [div_div] at h
    refine h.trans_eq ?_; norm_num
  have h1b : (((19 / 10 : ℝ) - 7 / 5) / (3 * (7 / 5 : ℝ))) *
      (L⁻¹ * Real.exp (-((3 / 25 : ℝ) * (7 / 5 : ℝ) ^ 2 / L ^ 2)) +
        L⁻¹ * Real.exp (-((7 / 5 : ℝ) ^ 2 / (2 * L ^ 2)))) ≤
      (((19 / 10 : ℝ) - 7 / 5) / (3 * (7 / 5 : ℝ))) * ((11 / 20 : ℝ)⁻¹ *
        ((1 + (2352 / 3025 : ℝ) + (2352 / 3025 : ℝ) ^ 2 / 2 + (2352 / 3025 : ℝ) ^ 3 / 6 +
            (2352 / 3025 : ℝ) ^ 4 / 24 + (2352 / 3025 : ℝ) ^ 5 / 120)⁻¹ +
          (1 + (392 / 121 : ℝ) + (392 / 121 : ℝ) ^ 2 / 2 + (392 / 121 : ℝ) ^ 3 / 6 +
            (392 / 121 : ℝ) ^ 4 / 24 + (392 / 121 : ℝ) ^ 5 / 120)⁻¹)) := by
    have hadd := add_le_add
      (hm1.trans (mul_le_mul_of_nonneg_left (exp_neg_le_inv_taylor6 (by norm_num)) (by norm_num)))
      (hm2.trans (mul_le_mul_of_nonneg_left (exp_neg_le_inv_taylor6 (by norm_num)) (by norm_num)))
    rw [← mul_add (11 / 20 : ℝ)⁻¹] at hadd
    exact mul_le_mul_of_nonneg_left hadd (by norm_num)
  have he_T : Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 + (722 / 121 : ℝ) ^ 3 / 6 +
        (722 / 121 : ℝ) ^ 4 / 24 + (722 / 121 : ℝ) ^ 5 / 120)⁻¹ := by
    have hLsq : L ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le hLhi.le 2
    have hmono : Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤ Real.exp (-(722 / 121 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (19 / 10 : ℝ) ^ 2 / (2 * (11 / 20 : ℝ) ^ 2) ≤ (19 / 10 : ℝ) ^ 2 / (2 * L ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      norm_num at hdiv; linarith
    exact hmono.trans (exp_neg_le_inv_taylor6 (by norm_num))
  have h2 : √(Real.pi / 2) / (19 / 10 : ℝ) -
      (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 *
        (1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2)))) ≤
      (12534 / 10000 : ℝ) / (19 / 10 : ℝ) -
        (3 / 5 : ℝ) * (2 / 5 : ℝ) / (19 / 10 : ℝ) ^ 2 *
          (1 - (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 + (722 / 121 : ℝ) ^ 3 / 6 +
            (722 / 121 : ℝ) ^ 4 / 24 + (722 / 121 : ℝ) ^ 5 / 120)⁻¹) := by
    have hdiv : √(Real.pi / 2) / (19 / 10 : ℝ) ≤ (12534 / 10000 : ℝ) / (19 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hsqrt_pi2 (by norm_num)
    have h1m : 1 - (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 +
          (722 / 121 : ℝ) ^ 3 / 6 + (722 / 121 : ℝ) ^ 4 / 24 +
          (722 / 121 : ℝ) ^ 5 / 120)⁻¹ ≤
        1 - Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) := by linarith
    have hcoeff : (3 / 5 : ℝ) * (2 / 5 : ℝ) / (19 / 10 : ℝ) ^ 2 ≤
        (3 / 5 : ℝ) * L / (19 / 10 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hprod := mul_le_mul hcoeff h1m (by norm_num) (by positivity)
    linarith
  have h3 : L / (Real.pi * (19 / 10 : ℝ) ^ 2) *
      Real.exp (-((19 / 10 : ℝ) ^ 2 / (2 * L ^ 2))) ≤
      (11 / 20 : ℝ) / ((3.1415 : ℝ) * (19 / 10 : ℝ) ^ 2) *
        (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 + (722 / 121 : ℝ) ^ 3 / 6 +
          (722 / 121 : ℝ) ^ 4 / 24 + (722 / 121 : ℝ) ^ 5 / 120)⁻¹ :=
    mul_le_mul (div_le_div₀ (by norm_num) hLhi.le (by positivity) (by nlinarith))
      he_T (Real.exp_pos _).le (by norm_num)
  have hnum :
      (121 / 3000 : ℝ) * ((17725 / 10000 : ℝ) / 4) *
        (1 / ((3 / 8 : ℝ) * (6123 / 10000)) + 1 / ((1 / 5 : ℝ) * (559 / 1250))) +
      (((19 / 10 : ℝ) - 7 / 5) / (3 * (7 / 5 : ℝ))) * ((11 / 20 : ℝ)⁻¹ *
        ((1 + (2352 / 3025 : ℝ) + (2352 / 3025 : ℝ) ^ 2 / 2 + (2352 / 3025 : ℝ) ^ 3 / 6 +
            (2352 / 3025 : ℝ) ^ 4 / 24 + (2352 / 3025 : ℝ) ^ 5 / 120)⁻¹ +
          (1 + (392 / 121 : ℝ) + (392 / 121 : ℝ) ^ 2 / 2 + (392 / 121 : ℝ) ^ 3 / 6 +
            (392 / 121 : ℝ) ^ 4 / 24 + (392 / 121 : ℝ) ^ 5 / 120)⁻¹)) +
      ((12534 / 10000 : ℝ) / (19 / 10 : ℝ) -
        (3 / 5 : ℝ) * (2 / 5 : ℝ) / (19 / 10 : ℝ) ^ 2 *
          (1 - (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 + (722 / 121 : ℝ) ^ 3 / 6 +
            (722 / 121 : ℝ) ^ 4 / 24 + (722 / 121 : ℝ) ^ 5 / 120)⁻¹)) +
      (11 / 20 : ℝ) / ((3.1415 : ℝ) * (19 / 10 : ℝ) ^ 2) *
        (1 + (722 / 121 : ℝ) + (722 / 121 : ℝ) ^ 2 / 2 + (722 / 121 : ℝ) ^ 3 / 6 +
          (722 / 121 : ℝ) ^ 4 / 24 + (722 / 121 : ℝ) ^ 5 / 120)⁻¹ ≤ 1 := by norm_num
  linarith [h1a, h1b, h2, h3, hnum]

/-! ### 3. Core Normalized Theorem and Public Berry–Esseen Inequalities -/

private lemma prawitz_term2_bound {L c : ℝ} (hL_pos : 0 < L) (hc_pos : 0 < c) :
    (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
      Real.exp (-(((c / L) * u) ^ 2 / 2))) ≤
    L * (√(Real.pi / 2) / c -
      (3 / 5 : ℝ) * L / c ^ 2 * (1 - Real.exp (-(c ^ 2 / (2 * L ^ 2))))) := by
  let T : ℝ := c / L
  have hT_pos : 0 < T := div_pos hc_pos hL_pos
  have hae_Ioo : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hae_Icc_Ioo : ∀ᵐ u ∂volume, u ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
    have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hne0, hne1] with u hu0 hu1 hu
    exact ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  have hfin_1 : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hint_l : IntervalIntegrable (fun u : ℝ ↦
      √((1 - u) ^ 2 + prawitzImDiff u ^ 2) * Real.exp (-((T * u) ^ 2 / 2))) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound
      ((((continuous_const.sub continuous_id).pow 2).measurable.add
        (measurable_prawitzImDiff.pow_const 2)).sqrt.mul (by fun_prop)).aestronglyMeasurable
      1 ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    have hu' := hu hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have h1 := (prawitzImDiff_norm_le hu').trans (by linarith [hu'.1] : 1 - (3 / 5 : ℝ) * u ≤ 1)
    have h2 : Real.exp (-((T * u) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (by linarith [h2])
  have hmono : (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
      Real.exp (-((T * u) ^ 2 / 2))) ≤
      ∫ u in (0 : ℝ)..1, (1 - (3 / 5 : ℝ) * u) * Real.exp (-((T * u) ^ 2 / 2)) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_l
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_Icc_Ioo] with u hu hmem
    exact mul_le_mul_of_nonneg_right (prawitzImDiff_norm_le (hu hmem)) (Real.exp_pos _).le
  have hsplit : (∫ u in (0 : ℝ)..1, (1 - (3 / 5 : ℝ) * u) * Real.exp (-((T * u) ^ 2 / 2))) =
      (∫ u in (0 : ℝ)..1, Real.exp (-((T * u) ^ 2 / 2))) -
      (3 / 5 : ℝ) * (∫ u in (0 : ℝ)..1, u * Real.exp (-((T * u) ^ 2 / 2))) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hi1 : (∫ u in (0 : ℝ)..1, Real.exp (-((T * u) ^ 2 / 2))) ≤ √(Real.pi / 2) / T := by
    have hcov := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := T) hT_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hcov
    have heq1 : (∫ u in (0 : ℝ)..1, Real.exp (-((T * u) ^ 2 / 2))) =
        T⁻¹ * ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      rw [← hcov]
      refine intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring
    rw [heq1, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hT_pos.le
    rw [intervalIntegral.integral_of_le hT_pos.le]
    have hg := setIntegral_mono_set (s := Set.Ioc (0 : ℝ) T) (t := Set.Ioi (0 : ℝ))
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (ht : _ ∈ Set.Ioc (0 : ℝ) T) ↦ ht.1)
    rw [integral_gaussian_Ioi (1 / 2 : ℝ)] at hg
    refine hg.trans_eq ?_
    refine le_antisymm ?_ ?_ <;>
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
  have hi2 : (∫ u in (0 : ℝ)..1, u * Real.exp (-((T * u) ^ 2 / 2))) =
      (1 - Real.exp (-(T ^ 2 / 2))) / T ^ 2 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-((T * s) ^ 2 / 2)) / T ^ 2)
          (u * Real.exp (-((T * u) ^ 2 / 2))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -((T * s) ^ 2 / 2)) (-(T ^ 2 * u)) u := by
        have hlin : HasDerivAt (fun s : ℝ ↦ T * s) T u := by
          simpa using (hasDerivAt_id u).const_mul T
        exact (((hlin.pow 2).div_const 2).neg).congr_deriv (by ring)
      exact ((h1.exp).neg.div_const (T ^ 2)).congr_deriv (by field_simp [hT_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp [mul_one, mul_zero]; ring
  have hrew_T : √(Real.pi / 2) / T - (3 / 5 : ℝ) * ((1 - Real.exp (-(T ^ 2 / 2))) / T ^ 2) =
      L * (√(Real.pi / 2) / c -
        (3 / 5 : ℝ) * L / c ^ 2 * (1 - Real.exp (-(c ^ 2 / (2 * L ^ 2))))) := by
    dsimp [T]; field_simp [hL_pos.ne', hc_pos.ne']
  linarith [hmono, hsplit, hi1, hi2, hrew_T]

private lemma berryEsseen_term1a_bound {g_cf : ℝ → ℝ} {L r T1 : ℝ}
    (hL_pos : 0 < L) (hr_pos : 0 < r) (hT1_pos : 0 < T1)
    (hint_a : IntervalIntegrable g_cf volume 0 T1)
    (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) T1, g_cf t ≤
      (121 / 3000 : ℝ) * L *
        (t ^ 2 * Real.exp (-(r / 2) * t ^ 2) + t ^ 2 * Real.exp (-((4 / 15 : ℝ) * r) * t ^ 2))) :
    (∫ t in (0 : ℝ)..T1, g_cf t) ≤
      L * ((121 / 3000 : ℝ) * (√Real.pi / 4) *
        (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r)))) := by
  have hmono : (∫ t in (0 : ℝ)..T1, g_cf t) ≤
      ∫ t in (0 : ℝ)..T1, (121 / 3000 : ℝ) * L *
        (t ^ 2 * Real.exp (-(r / 2) * t ^ 2) +
          t ^ 2 * Real.exp (-((4 / 15 : ℝ) * r) * t ^ 2)) := by
    refine intervalIntegral.integral_mono_ae_restrict hT1_pos.le hint_a
      ((by fun_prop : Continuous _).intervalIntegrable 0 T1) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hne0] with t ht0 hmem
    exact hbound t ⟨lt_of_le_of_ne hmem.1 ht0.symm, hmem.2⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 T1)] at hmono
  have hi1 := intervalIntegral_sq_mul_exp_neg_le (α := r / 2) (by linarith) hT1_pos.le
  have hi2 :=
    intervalIntegral_sq_mul_exp_neg_le (α := (4 / 15 : ℝ) * r) (by linarith) hT1_pos.le
  have hcomb : (121 / 3000 : ℝ) * L *
      (√Real.pi / (4 * (r / 2) * √(r / 2)) +
        √Real.pi / (4 * ((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r))) =
      L * ((121 / 3000 : ℝ) * (√Real.pi / 4) *
        (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r)))) := by
    ring
  have hadd := mul_le_mul_of_nonneg_left (add_le_add hi1 hi2)
    (by positivity : 0 ≤ (121 / 3000 : ℝ) * L)
  linarith

private lemma berryEsseen_term1b_rangeA_bound {g_cf : ℝ → ℝ} {L c1 c : ℝ}
    (hL_pos : 0 < L) (hc1_pos : 0 < c1) (hc1_lt : c1 < c)
    (hint_b : IntervalIntegrable g_cf volume (c1 / L) (c / L))
    (houter : ∀ t ∈ Set.Icc (c1 / L) (c / L), g_cf t ≤
      (1 / (3 * t)) * (Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2)))) :
    (∫ t in (c1 / L)..(c / L), g_cf t) ≤
      L * ((L / (3 * c1 ^ 2)) *
        (Real.exp (-((3 / 25 : ℝ) * c1 ^ 2 / L ^ 2)) / (6 / 25 : ℝ) +
          Real.exp (-(c1 ^ 2 / (2 * L ^ 2))))) := by
  let T1 : ℝ := c1 / L
  let T : ℝ := c / L
  have hT1_pos : 0 < T1 := div_pos hc1_pos hL_pos
  have hT1_lt_T : T1 < T := div_lt_div_of_pos_right hc1_lt hL_pos
  have hmono : (∫ t in T1..T, g_cf t) ≤
      ∫ t in T1..T, (1 / (3 * T1 ^ 2)) *
        (t * Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + t * Real.exp (-(t ^ 2 / 2))) := by
    refine intervalIntegral.integral_mono_on hT1_lt_T.le hint_b
      ((by fun_prop : Continuous _).intervalIntegrable T1 T) fun t ht ↦ ?_
    have ht_pos : 0 < t := hT1_pos.trans_le ht.1
    have hinv : 1 / (3 * t) ≤ t / (3 * T1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [ht.1]
    have hnn : 0 ≤ Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2)) := by positivity
    calc g_cf t
        ≤ (1 / (3 * t)) * (Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2))) :=
          houter t ht
      _ ≤ (t / (3 * T1 ^ 2)) *
            (Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_right hinv hnn
      _ = 1 / (3 * T1 ^ 2) *
            (t * Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + t * Real.exp (-(t ^ 2 / 2))) := by
          ring
  have hint_exp (a : ℝ) (ha : 0 < a) :
      (∫ t in T1..T, t * Real.exp (-(a * t ^ 2))) ≤ Real.exp (-(a * T1 ^ 2)) / (2 * a) := by
    have hd : ∀ t ∈ Set.uIcc T1 T,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-(a * s ^ 2)) / (2 * a))
          (t * Real.exp (-(a * t ^ 2))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(a * s ^ 2)) (-(2 * a * t)) t :=
        (((hasDerivAt_pow 2 t).const_mul a).neg).congr_deriv (by ring)
      exact ((h1.exp).neg.div_const (2 * a)).congr_deriv (by field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable T1 T)]
    have hpos : 0 ≤ Real.exp (-(a * T ^ 2)) / (2 * a) := by positivity
    simp only [neg_div, sub_neg_eq_add]
    linarith
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable T1 T)
      ((by fun_prop : Continuous _).intervalIntegrable T1 T)] at hmono
  have hi_a2 := hint_exp (3 / 25 : ℝ) (by norm_num)
  have hi_half :
      (∫ t in T1..T, t * Real.exp (-(t ^ 2 / 2))) ≤ Real.exp (-(T1 ^ 2 / 2)) := by
    have h := hint_exp (1 / 2 : ℝ) (by norm_num)
    have heq : (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) =
        fun t : ℝ ↦ t * Real.exp (-((1 / 2 : ℝ) * t ^ 2)) := by ext t; congr 2; ring
    rw [heq]
    refine h.trans_eq ?_
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
    congr 1; ring
  have hrew : (1 / (3 * T1 ^ 2)) *
      (Real.exp (-((3 / 25 : ℝ) * T1 ^ 2)) / (2 * (3 / 25 : ℝ)) +
        Real.exp (-(T1 ^ 2 / 2))) =
      L * ((L / (3 * c1 ^ 2)) *
        (Real.exp (-((3 / 25 : ℝ) * c1 ^ 2 / L ^ 2)) / (6 / 25 : ℝ) +
          Real.exp (-(c1 ^ 2 / (2 * L ^ 2))))) := by
    have he1 : -((3 / 25 : ℝ) * T1 ^ 2) = -((3 / 25 : ℝ) * c1 ^ 2 / L ^ 2) := by
      dsimp [T1]; ring
    have he2 : -(T1 ^ 2 / 2) = -(c1 ^ 2 / (2 * L ^ 2)) := by
      dsimp [T1]; ring
    rw [he1, he2]; dsimp [T1]; field_simp [hL_pos.ne', hc1_pos.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hi_a2 hi_half)
    (by positivity : 0 ≤ 1 / (3 * T1 ^ 2))
  linarith

private lemma berryEsseen_term1b_rangeB_bound {g_cf : ℝ → ℝ} {L c1 c : ℝ}
    (hL_pos : 0 < L) (hc1_pos : 0 < c1) (hc1_lt : c1 < c)
    (hint_b : IntervalIntegrable g_cf volume (c1 / L) (c / L))
    (houter : ∀ t ∈ Set.Icc (c1 / L) (c / L), g_cf t ≤
      (1 / (3 * t)) * (Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2)))) :
    (∫ t in (c1 / L)..(c / L), g_cf t) ≤
      L * (((c - c1) / (3 * c1)) *
        (L⁻¹ * Real.exp (-((3 / 25 : ℝ) * c1 ^ 2 / L ^ 2)) +
          L⁻¹ * Real.exp (-(c1 ^ 2 / (2 * L ^ 2))))) := by
  let T1 : ℝ := c1 / L
  let T : ℝ := c / L
  have hT1_pos : 0 < T1 := div_pos hc1_pos hL_pos
  have hT1_lt_T : T1 < T := div_lt_div_of_pos_right hc1_lt hL_pos
  let M : ℝ := (1 / (3 * T1)) *
    (Real.exp (-((3 / 25 : ℝ) * T1 ^ 2)) + Real.exp (-(T1 ^ 2 / 2)))
  have hmono : (∫ t in T1..T, g_cf t) ≤ ∫ _t in T1..T, M := by
    refine intervalIntegral.integral_mono_on hT1_lt_T.le hint_b
      intervalIntegrable_const fun t ht ↦ ?_
    have hinv : 1 / (3 * t) ≤ 1 / (3 * T1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [ht.1])
    have hsq : T1 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hT1_pos.le ht.1 2
    have hcf_le : Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2)) ≤
        Real.exp (-((3 / 25 : ℝ) * T1 ^ 2)) + Real.exp (-(T1 ^ 2 / 2)) :=
      add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    exact (houter t ht).trans (mul_le_mul hinv hcf_le (by positivity) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  refine hmono.trans_eq ?_
  dsimp [M, T, T1]; field_simp [hL_pos.ne', hc1_pos.ne']

private lemma berryEsseen_core_normalized {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) {n : ℕ} (hn : 1 ≤ n) {μS : Measure ℝ}
    [IsProbabilityMeasure μS]
    (hsqS : Integrable (fun y : ℝ ↦ y ^ 2) μS) (hmeanS : ∫ y : ℝ, y ∂μS = 0)
    (hvarS : ∫ y : ℝ, y ^ 2 ∂μS = 1)
    (hcfS : ∀ t : ℝ, charFun μS t = (charFun μ (t / √(n : ℝ))) ^ n) (x : ℝ) :
    |μS.real (Set.Iic x) - cdf (gaussianReal 0 1) x| ≤ (∫ y : ℝ, |y| ^ 3 ∂μ) / √(n : ℝ) ∧
      |μS.real (Set.Iio x) - cdf (gaussianReal 0 1) x| ≤ (∫ y : ℝ, |y| ^ 3 ∂μ) / √(n : ℝ) := by
  let ρ : ℝ := ∫ y : ℝ, |y| ^ 3 ∂μ
  have hrho_ge1 : 1 ≤ ρ := one_le_third_abs_moment hint3 hvar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let L : ℝ := ρ / √(n : ℝ)
  have hL_pos : 0 < L := div_pos (by linarith) hsn_pos
  rcases le_or_gt (11 / 20 : ℝ) L with hL_large | hL_small
  · obtain ⟨h1, h2⟩ := berryEsseen_large_L hsqS hmeanS hvarS x
    exact ⟨h1.trans hL_large, h2.trans hL_large⟩
  · have h1S : Integrable (fun y : ℝ ↦ |y|) μS := by
      refine ((integrable_const (1 : ℝ)).add hsqS).mono'
        continuous_abs.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
      nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
    let c1 : ℝ := 7 / 5
    let c : ℝ := 19 / 10
    let T1 : ℝ := c1 / L
    let T : ℝ := c / L
    have hT1_pos : 0 < T1 := by positivity
    have hT_pos : 0 < T := by positivity
    have hT1_lt_T : T1 < T := div_lt_div_of_pos_right (by norm_num) hL_pos
    obtain ⟨hsm_le, hsm_lt⟩ := prawitz_two_sided_smoothing h1S hT_pos x
    let r : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
    have hn_ge4 : 4 ≤ n := by
      by_contra hlt
      have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
      have h1 : 1 < (11 / 20 : ℝ) * √(n : ℝ) := by
        have : 1 / √(n : ℝ) ≤ L := div_le_div_of_nonneg_right hrho_ge1 hsn_pos.le
        have hlt' := this.trans_lt hL_small
        rwa [div_lt_iff₀ hsn_pos] at hlt'
      have hsq : (20 / 11 : ℝ) ^ 2 < √(n : ℝ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rw [Real.sq_sqrt hn_pos.le] at hsq
      norm_num at hsq; linarith
    have hr_ge_34 : (3 / 4 : ℝ) ≤ r := by
      dsimp [r]
      rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub hn, Nat.cast_one]
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
      linarith
    have hcf_inner : ∀ t ∈ Set.Ioc (0 : ℝ) T1,
        ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ ≤
          (121 / 1000 : ℝ) * L * t ^ 3 *
            (Real.exp (-(r / 2) * t ^ 2) + Real.exp (-((4 / 15 : ℝ) * r) * t ^ 2)) := by
      intro t ht
      let s : ℝ := t / √(n : ℝ)
      have hs0 : 0 ≤ s := div_nonneg ht.1.le hsn_pos.le
      have hs_rho : s * ρ ≤ 7 / 5 := by
        have : s * ρ = t * L := by dsimp [s, L]; ring
        rw [this]
        exact (mul_le_mul_of_nonneg_right ht.2 hL_pos.le).trans_eq (div_mul_cancel₀ _ hL_pos.ne')
      have hs1 : s ≤ 7 / 5 := (le_mul_of_one_le_right hs0 hrho_ge1).trans hs_rho
      have hA_eq : Complex.exp (-((t : ℂ) ^ 2 / 2)) = (Complex.exp (-((s : ℂ) ^ 2 / 2))) ^ n := by
        rw [← Complex.exp_nat_mul]; congr 1; dsimp [s]
        have hsq : (√(n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
        have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Complex.ofReal_div, div_pow, hsq]
        field_simp [hn_c]
      rw [hcfS t, hA_eq]
      let A : ℝ := Real.exp (-(s ^ 2 / 2))
      let B : ℝ := Real.exp (-((4 / 15 : ℝ) * s ^ 2))
      have hw : ‖Complex.exp (-((s : ℂ) ^ 2 / 2))‖ ≤ A := by
        rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hz : ‖charFun μ s‖ ≤ B := by
        refine (norm_charFun_le_exp_sixth_of_small hint3 hmean hvar hs0 hs1).trans ?_
        refine Real.exp_le_exp.mpr ?_
        have : s ^ 3 * ρ = s ^ 2 * (s * ρ) := by ring
        nlinarith [sq_nonneg s, hs_rho]
      have hpow := norm_pow_sub_pow_le_of_exp (n := n) (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) hz hw
      have hdiff := norm_charFun_sub_exp_le_121_500 hint3 hmean hvar hs0 hs1
      have hprod_eq : ((121 / 500 : ℝ) * s ^ 3 * ρ) * ((n : ℝ) / 2) =
          (121 / 1000 : ℝ) * L * t ^ 3 := by
        dsimp [s, L]
        field_simp [hsn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring
      have hApow : A ^ (n - 1) = Real.exp (-(r / 2) * t ^ 2) := by
        dsimp [A, r, s]; rw [← Real.exp_nat_mul]; congr 1
        rw [div_pow, Real.sq_sqrt hn_pos.le]; ring
      have hBpow : B ^ (n - 1) = Real.exp (-((4 / 15 : ℝ) * r) * t ^ 2) := by
        dsimp [B, r, s]; rw [← Real.exp_nat_mul]; congr 1
        rw [div_pow, Real.sq_sqrt hn_pos.le]; ring
      refine hpow.trans ?_
      rw [hApow, hBpow]
      have hmul_rhs := mul_le_mul_of_nonneg_right hdiff
        (mul_nonneg (by positivity : 0 ≤ (n : ℝ) / 2)
          (add_nonneg (Real.exp_pos (-(r / 2) * t ^ 2)).le
            (Real.exp_pos (-((4 / 15 : ℝ) * r) * t ^ 2)).le))
      refine hmul_rhs.trans_eq ?_
      rw [← mul_assoc, hprod_eq]
    have hcf_outer : ∀ t ∈ Set.Icc T1 T,
        ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ ≤
          Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2)) := by
      intro t ht
      have ht0 : 0 ≤ t := hT1_pos.le.trans ht.1
      let s : ℝ := t / √(n : ℝ)
      have hs0 : 0 ≤ s := by positivity
      have hs_rho : s * ρ ≤ 19 / 10 := by
        have : s * ρ = t * L := by dsimp [s, L]; ring
        rw [this]
        exact (mul_le_mul_of_nonneg_right ht.2 hL_pos.le).trans_eq (div_mul_cancel₀ _ hL_pos.ne')
      have htri : ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ ≤
          ‖charFun μS t‖ + ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ := norm_sub_le _ _
      have hexp_norm : ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
        rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hcf_bound : ‖charFun μS t‖ ≤ Real.exp (-((3 / 25 : ℝ) * t ^ 2)) := by
        rw [hcfS t, norm_pow]
        have hf := norm_charFun_le_exp_fifth hint3 hmean hvar s
        rw [abs_of_nonneg hs0] at hf
        have hf' : ‖charFun μ s‖ ≤ Real.exp (-((3 / 25 : ℝ) * s ^ 2)) := by
          refine hf.trans (Real.exp_le_exp.mpr ?_)
          have : s ^ 3 * ρ = s ^ 2 * (s * ρ) := by ring
          nlinarith [sq_nonneg s, hs_rho]
        refine (pow_le_pow_left₀ (norm_nonneg _) hf' n).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; dsimp [s]
        rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      linarith
    let g_cf : ℝ → ℝ := fun t ↦ (1 / (3 * t)) * ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖
    have hcf1_bound : ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ‖charFun μS t - Complex.exp (-(t ^ 2 / 2))‖ ≤ (∫ y : ℝ, |y| ∂μS + T / 2) * t := by
      intro t ht
      have h1 := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := 0) (μ := μS)
        (h1S.congr (ae_of_all _ fun y ↦ by simp)) t
      simp only [ProbabilityTheory.charFunTaylorPoly_zero_left, probReal_univ, Complex.ofReal_one,
        zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, abs_of_pos ht.1] at h1
      have hexp1 : ‖(1 : ℂ) - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤ t ^ 2 / 2 := by
        have hreal : (1 : ℂ) - Complex.exp (-((t : ℂ) ^ 2 / 2)) =
            ((1 - Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by push_cast; simp
        have hle1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle1)]
        linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
      have htri := norm_add_le (charFun μS t - 1) ((1 : ℂ) - Complex.exp (-((t : ℂ) ^ 2 / 2)))
      rw [sub_add_sub_cancel] at htri
      nlinarith [ht.1, ht.2]
    have hfin_T : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hfin_1 : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hg_cf_int : IntervalIntegrable g_cf volume 0 T := by
      rw [intervalIntegrable_iff]
      refine Integrable.of_bound
        ((by fun_prop : Measurable fun t : ℝ ↦ 1 / (3 * t)).mul
          (((continuous_charFun (μ := μS)).sub (by fun_prop)).measurable.norm)).aestronglyMeasurable
        ((∫ y : ℝ, |y| ∂μS + T / 2) / 3) ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with t ht
      rw [Set.uIoc_of_le hT_pos.le] at ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      calc (1 / (3 * t)) * ‖charFun μS t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖
          ≤ (1 / (3 * t)) * ((∫ y : ℝ, |y| ∂μS + T / 2) * t) :=
            mul_le_mul_of_nonneg_left (hcf1_bound t ht) (by positivity)
        _ = (∫ y : ℝ, |y| ∂μS + T / 2) / 3 := by field_simp [ht0.ne']
    have hae_Ioo : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
      have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
      filter_upwards [hne] with u hu1 hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    have hae_Icc_Ioo : ∀ᵐ u ∂volume, u ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
      have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
      have hne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
      filter_upwards [hne0, hne1] with u hu0 hu1 hu
      exact ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
    have hT1_mem : T1 ∈ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hT_pos.le]; exact ⟨hT1_pos.le, hT1_lt_T.le⟩
    have hterm1_cov :
        (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) ≤
        (∫ t in (0 : ℝ)..T1, g_cf t) + ∫ t in T1..T, g_cf t := by
      have hcov : (∫ u in (0 : ℝ)..1, (1 / (3 * u)) *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) =
          ∫ t in (0 : ℝ)..T, g_cf t := by
        have h := intervalIntegral.integral_comp_mul_left (f := g_cf) (a := (0 : ℝ)) (b := (1 : ℝ))
          (c := T) hT_pos.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at h
        have hmul : T * (∫ u in (0 : ℝ)..1, g_cf (T * u)) = ∫ t in (0 : ℝ)..T, g_cf t := by
          rw [h, ← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]
        rw [← hmul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae_Ioo] with u hu hmem
        have hu0 : u ≠ 0 := (hu hmem).1.ne'
        dsimp only [g_cf]
        rw [Complex.ofReal_mul]
        field_simp [hT_pos.ne', hu0]
      have hint_mid : IntervalIntegrable (fun u : ℝ ↦ (1 / (3 * u)) *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) volume 0 1 := by
        rw [intervalIntegrable_iff]
        refine Integrable.of_bound
          ((by fun_prop : Measurable fun u : ℝ ↦ 1 / (3 * u)).mul
            (((continuous_charFun (μ := μS)).comp (continuous_const.mul continuous_id)).sub
              (by fun_prop)).measurable.norm).aestronglyMeasurable
          (T * (∫ y : ℝ, |y| ∂μS + T / 2) / 3) ?_
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae_Ioo] with u hu hmem
        have hu' := hu hmem
        have hu0 : 0 < u := hu'.1
        have hTu : T * u ∈ Set.Ioc (0 : ℝ) T := ⟨mul_pos hT_pos hu0, by nlinarith [hu'.2]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        calc (1 / (3 * u)) * ‖charFun μS (T * u) - Complex.exp (-((T * u : ℂ) ^ 2 / 2))‖
            ≤ (1 / (3 * u)) * ((∫ y : ℝ, |y| ∂μS + T / 2) * (T * u)) :=
              mul_le_mul_of_nonneg_left
                (by simpa only [Complex.ofReal_mul] using hcf1_bound (T * u) hTu) (by positivity)
          _ = T * (∫ y : ℝ, |y| ∂μS + T / 2) / 3 := by field_simp [hu0.ne']
      have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ ‖prawitzComplexKernel u‖ *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) volume 0 1 := by
        rw [intervalIntegrable_iff] at hint_mid ⊢
        refine hint_mid.mono'
          (measurable_prawitzComplexKernel.norm.mul (((continuous_charFun (μ := μS)).comp
            (continuous_const.mul continuous_id)).sub
              (by fun_prop)).measurable.norm).aestronglyMeasurable
          ?_
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae_Ioo] with u hu hmem
        have hu' := hu hmem
        have hu0 : 0 < u := hu'.1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hK' : ‖prawitzComplexKernel u‖ ≤ 1 / (3 * u) := by
          rw [le_div_iff₀ (by positivity : 0 < 3 * u)]
          linarith [mul_norm_prawitzComplexKernel_le_one_third hu']
        exact mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
      have hle_mid : (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) ≤
          ∫ u in (0 : ℝ)..1, (1 / (3 * u)) *
            ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖ := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_lhs hint_mid ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hae_Icc_Ioo] with u hu hmem
        have hu' := hu hmem
        have hu0 : 0 < u := hu'.1
        have hK' : ‖prawitzComplexKernel u‖ ≤ 1 / (3 * u) := by
          rw [le_div_iff₀ (by positivity : 0 < 3 * u)]
          linarith [mul_norm_prawitzComplexKernel_le_one_third hu']
        exact mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_cf_int.mono_set (Set.uIcc_subset_uIcc_left hT1_mem))
        (hg_cf_int.mono_set (Set.uIcc_subset_uIcc_right hT1_mem))
      linarith [hle_mid, hcov, hsplit]
    have hterm1a : (∫ t in (0 : ℝ)..T1, g_cf t) ≤
        L * ((121 / 3000 : ℝ) * (√Real.pi / 4) *
          (1 / ((r / 2) * √(r / 2)) + 1 / (((4 / 15 : ℝ) * r) * √((4 / 15 : ℝ) * r)))) :=
      berryEsseen_term1a_bound hL_pos (by linarith) hT1_pos
        (hg_cf_int.mono_set (Set.uIcc_subset_uIcc_left hT1_mem)) fun t ht ↦ by
        dsimp [g_cf]
        have ht_pos : 0 < t := ht.1
        refine (mul_le_mul_of_nonneg_left (hcf_inner t ht) (by positivity)).trans_eq ?_
        field_simp [ht_pos.ne']; ring
    have hterm2 :
        (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2))) ≤
        L * (√(Real.pi / 2) / c -
          (3 / 5 : ℝ) * L / c ^ 2 * (1 - Real.exp (-(c ^ 2 / (2 * L ^ 2))))) :=
      prawitz_term2_bound hL_pos (by norm_num : (0 : ℝ) < c)
    have hterm3_eq : (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) =
        L * (L / (Real.pi * c ^ 2) * Real.exp (-(c ^ 2 / (2 * L ^ 2)))) := by
      dsimp [T]; field_simp [hL_pos.ne', Real.pi_pos.ne']
    have houter_g : ∀ t ∈ Set.Icc (c1 / L) (c / L), g_cf t ≤
        (1 / (3 * t)) * (Real.exp (-((3 / 25 : ℝ) * t ^ 2)) + Real.exp (-(t ^ 2 / 2))) :=
      fun t ht ↦ mul_le_mul_of_nonneg_left (hcf_outer t ht) (by
        have ht_pos : 0 < t := hT1_pos.trans_le ht.1
        positivity)
    have htotal_le_L :
        (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μS (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) +
        (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2))) +
        (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) ≤ L := by
      rcases le_or_gt L (2 / 5 : ℝ) with hL_A | hL_B
      · have hn_ge7 : 7 ≤ n := by
          by_contra hlt
          have hn6 : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
          have h1 : 1 ≤ (2 / 5 : ℝ) * √(n : ℝ) := by
            have : 1 / √(n : ℝ) ≤ L := div_le_div_of_nonneg_right hrho_ge1 hsn_pos.le
            have hle := this.trans hL_A
            rwa [div_le_iff₀ hsn_pos] at hle
          have hsq : (5 / 2 : ℝ) ^ 2 ≤ √(n : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 2
          rw [Real.sq_sqrt hn_pos.le] at hsq
          norm_num at hsq; linarith
        have hr_ge_67 : (6 / 7 : ℝ) ≤ r := by
          dsimp [r]
          rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub hn, Nat.cast_one]
          have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn_ge7
          linarith
        have hterm1b := berryEsseen_term1b_rangeA_bound hL_pos (by norm_num : (0 : ℝ) < c1)
          (by norm_num : c1 < c) (hg_cf_int.mono_set (Set.uIcc_subset_uIcc_right hT1_mem)) houter_g
        have hA := rangeA_const_le_one hr_ge_67 hL_pos hL_A
        have hcomb : (∫ t in (0 : ℝ)..T1, g_cf t) + (∫ t in T1..T, g_cf t) +
            (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
              Real.exp (-((T * u) ^ 2 / 2))) +
            (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) ≤ L * 1 := by
          rw [hterm3_eq]
          have hmul := mul_le_mul_of_nonneg_left hA hL_pos.le
          dsimp only [T1, T, c1, c] at hterm1b hterm2 hterm3_eq ⊢
          linarith
        linarith [hterm1_cov, hcomb]
      · have hterm1b := berryEsseen_term1b_rangeB_bound hL_pos (by norm_num : (0 : ℝ) < c1)
          (by norm_num : c1 < c) (hg_cf_int.mono_set (Set.uIcc_subset_uIcc_right hT1_mem)) houter_g
        have hB := rangeB_const_le_one hr_ge_34 hL_B hL_small
        have hcomb : (∫ t in (0 : ℝ)..T1, g_cf t) + (∫ t in T1..T, g_cf t) +
            (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
              Real.exp (-((T * u) ^ 2 / 2))) +
            (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) ≤ L * 1 := by
          rw [hterm3_eq]
          have hmul := mul_le_mul_of_nonneg_left hB hL_pos.le
          dsimp only [T1, T, c1, c] at hterm1b hterm2 hterm3_eq ⊢
          linarith
        linarith [hterm1_cov, hcomb]
    exact ⟨hsm_le.trans htotal_le_L, hsm_lt.trans htotal_le_L⟩

private lemma abs_sub_pow_three_le_four (x y : ℝ) : |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3,
    mul_nonneg (by positivity : 0 ≤ 3 * (|x| + |y|)) (sq_nonneg (|x| - |y|))]

private lemma berryEsseen_iid_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) (x : ℝ) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) ∧
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) < x} - cdf (gaussianReal 0 1) x| ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  let μ0 : ℝ := P[X 0]
  let σ : ℝ := √Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX0_int1 : Integrable (X 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hX0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |X 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (X 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  let Z : ℕ → Ω → ℝ := fun j ω ↦ σ⁻¹ * (X j ω - μ0)
  have hZ_aem (j : ℕ) : AEMeasurable (Z j) P :=
    ((hident j).aemeasurable_fst.sub_const μ0).const_mul _
  have hZ_ident (j : ℕ) : ProbabilityTheory.IdentDistrib (Z j) (Z 0) P P :=
    (hident j).comp ((measurable_const_mul σ⁻¹).comp (measurable_sub_const μ0))
  have hZ_ind : ProbabilityTheory.iIndepFun Z P :=
    hind.comp (fun _ y ↦ σ⁻¹ * (y - μ0))
      (fun _ ↦ (measurable_const_mul σ⁻¹).comp (measurable_sub_const μ0))
  have hZ0_int3 : Integrable (fun ω ↦ |Z 0 ω| ^ 3) P := by
    have hξ0 : Integrable (fun ω ↦ |X 0 ω - μ0| ^ 3) P :=
      ((hint3.add (integrable_const (|μ0| ^ 3))).const_mul 4).mono'
        ((continuous_abs.pow 3).measurable.comp_aemeasurable
          (hX0_aem.sub_const μ0)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
          exact abs_sub_pow_three_le_four (X 0 ω) μ0)
    have heq : (fun ω ↦ |Z 0 ω| ^ 3) = fun ω ↦ (σ ^ 3)⁻¹ * |X 0 ω - μ0| ^ 3 := by
      ext ω; dsimp [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow, inv_pow]
    rw [heq]; exact hξ0.const_mul _
  let μ : Measure ℝ := P.map (Z 0)
  have : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.map_apply_of_aemeasurable (hZ_aem 0) MeasurableSet.univ]; simp⟩
  have hμ_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ :=
    (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable (hZ_aem 0)).mpr
      hZ0_int3
  have hμ_mean : ∫ y : ℝ, y ∂μ = 0 := by
    dsimp only [μ]
    rw [integral_map (hZ_aem 0) (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
    dsimp [Z]
    rw [integral_const_mul, integral_sub hX0_int1 (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hμ_var : ∫ y : ℝ, y ^ 2 ∂μ = 1 := by
    dsimp only [μ]
    rw [integral_map (hZ_aem 0) (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
    have heq : (fun ω ↦ Z 0 ω ^ 2) = fun ω ↦ (Var[X 0; P])⁻¹ * (X 0 ω - μ0) ^ 2 := by
      ext ω; dsimp [Z, σ]; rw [mul_pow, inv_pow, Real.sq_sqrt hvar.le]
    rw [heq, integral_const_mul, ← variance_eq_integral hX0_aem]
    exact inv_mul_cancel₀ hvar.ne'
  have hμ_cube : ∫ y : ℝ, |y| ^ 3 ∂μ = (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / σ ^ 3 := by
    dsimp only [μ]
    rw [integral_map (hZ_aem 0) (f := fun y : ℝ ↦ |y| ^ 3)
      (continuous_abs.pow 3).measurable.aestronglyMeasurable]
    have heq : (fun ω ↦ |Z 0 ω| ^ 3) = fun ω ↦ (σ ^ 3)⁻¹ * |X 0 ω - μ0| ^ 3 := by
      ext ω; dsimp [Z]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow, inv_pow]
    rw [heq, integral_const_mul, inv_mul_eq_div]
  let S : Ω → ℝ := fun ω ↦ (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, Z j ω
  have hS_eq_sum : S = fun ω ↦ (√(n : ℝ))⁻¹ * (∑ j ∈ Finset.range n, Z j) ω := by
    ext ω; simp [S]
  have hS_aem : AEMeasurable S P := by
    rw [hS_eq_sum]
    exact (Finset.aemeasurable_sum (Finset.range n) fun j _ ↦ hZ_aem j).const_mul _
  let μS : Measure ℝ := P.map S
  have : IsProbabilityMeasure μS := ⟨by
    dsimp only [μS]; rw [Measure.map_apply_of_aemeasurable hS_aem MeasurableSet.univ]; simp⟩
  have hZj_int2 (j : ℕ) : Integrable (fun ω ↦ Z j ω ^ 2) P := by
    have hμ_int2 : Integrable (fun y : ℝ ↦ y ^ 2) (P.map (Z 0)) :=
      ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hμ_int3
    have hZ0_2 : Integrable (fun ω ↦ Z 0 ω ^ 2) P :=
      (integrable_map_measure (g := fun y : ℝ ↦ y ^ 2) (by fun_prop) (hZ_aem 0)).mp hμ_int2
    exact ((hZ_ident j).comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)).integrable_iff.mpr hZ0_2
  have hZj_int1 (j : ℕ) : Integrable (Z j) P := by
    have hμ_int1 : Integrable (fun y : ℝ ↦ y) (P.map (Z 0)) := by
      simpa only [pow_one] using
        ProbabilityTheory.integrable_pow_of_integrable_abs_pow (by omega : 1 ≤ 3) hμ_int3
    have hZ0_1 : Integrable (Z 0) P :=
      (integrable_map_measure (g := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable
        (hZ_aem 0)).mp hμ_int1
    exact (hZ_ident j).integrable_iff.mpr hZ0_1
  have hZj_mem2 (j : ℕ) : MemLp (Z j) 2 P :=
    (memLp_two_iff_integrable_sq (hZ_aem j).aestronglyMeasurable).mpr (hZj_int2 j)
  have hsum_mem2 : ∀ s : Finset ℕ, MemLp (∑ j ∈ s, Z j) 2 P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hZj_mem2 a).add ih
  have hS_mem2 : MemLp S 2 P := by
    rw [hS_eq_sum]
    exact (hsum_mem2 (Finset.range n)).const_mul _
  have hsqS : Integrable (fun y : ℝ ↦ y ^ 2) μS :=
    (integrable_map_measure (by fun_prop) hS_aem).mpr
      ((memLp_two_iff_integrable_sq hS_aem.aestronglyMeasurable).mp hS_mem2)
  have hzero (j : ℕ) : ∫ ω, Z j ω ∂P = 0 := by
    rw [(hZ_ident j).integral_eq,
      ← integral_map (hZ_aem 0) (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
    exact hμ_mean
  have hsum_zero : ∀ s : Finset ℕ,
      Integrable (fun ω ↦ ∑ j ∈ s, Z j ω) P ∧ ∫ ω, (∑ j ∈ s, Z j ω) ∂P = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hZj_int1 a).add ih.1,
        by rw [integral_add (hZj_int1 a) ih.1, hzero a, ih.2, add_zero]⟩
  have hmeanS : ∫ y : ℝ, y ∂μS = 0 := by
    dsimp only [μS]
    rw [integral_map hS_aem (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
    dsimp [S]
    rw [integral_const_mul, (hsum_zero (Finset.range n)).2, mul_zero]
  have hvarS : ∫ y : ℝ, y ^ 2 ∂μS = 1 := by
    dsimp only [μS]
    rw [integral_map hS_aem (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
    have hS_mean0 : P[S] = 0 := by
      rw [← integral_map hS_aem (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
      exact hmeanS
    have hS_sq : ∫ ω, S ω ^ 2 ∂P = Var[S; P] := by
      rw [variance_eq_integral hS_aem, hS_mean0]; simp
    rw [hS_sq]
    have hvar_scale : Var[S; P] = ((√(n : ℝ))⁻¹) ^ 2 * Var[∑ j ∈ Finset.range n, Z j; P] := by
      rw [hS_eq_sum, variance_const_mul]
    rw [hvar_scale, inv_pow, Real.sq_sqrt hn_pos.le,
      IndepFun.variance_sum (fun j _ ↦ hZj_mem2 j)
        (fun i _ j _ hij ↦ hZ_ind.indepFun hij)]
    have hZj_var : ∀ j ∈ Finset.range n, Var[Z j; P] = 1 := fun j _ ↦ by
      rw [(hZ_ident j).variance_eq, variance_eq_integral (hZ_aem 0)]
      have hZ0_m : P[Z 0] = 0 := by
        rw [← integral_map (hZ_aem 0) (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
        exact hμ_mean
      rw [hZ0_m]; simp only [sub_zero]
      rw [← integral_map (hZ_aem 0) (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]; exact hμ_var
    rw [Finset.sum_congr rfl hZj_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn_pos.ne'
  have hcfS : ∀ t : ℝ, charFun μS t = (charFun μ (t / √(n : ℝ))) ^ n := fun t ↦ by
    have hS_eq : S = fun ω ↦ ∑ j ∈ Finset.range n, (√(n : ℝ))⁻¹ * Z j ω := by
      ext ω; simp [S, Finset.mul_sum]
    have hscaled_ind : ProbabilityTheory.iIndepFun (fun j ω ↦ (√(n : ℝ))⁻¹ * Z j ω) P :=
      hZ_ind.comp (fun _ y ↦ (√(n : ℝ))⁻¹ * y) (fun _ ↦ measurable_const_mul _)
    have hprod := (hscaled_ind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ (hZ_aem j).const_mul _)
    change charFun (P.map S) t = _
    rw [hS_eq, congrFun hprod t, Finset.prod_apply]
    have hterm : ∀ j ∈ Finset.range n,
        charFun (P.map fun ω ↦ (√(n : ℝ))⁻¹ * Z j ω) t = charFun μ (t / √(n : ℝ)) := fun j _ ↦ by
      have hmap : P.map (fun ω ↦ (√(n : ℝ))⁻¹ * Z j ω) =
          (P.map (Z j)).map (fun y ↦ (√(n : ℝ))⁻¹ * y) :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable (hZ_aem j)).symm
      rw [hmap, (hZ_ident j).map_eq, charFun_map_mul]
      congr 1; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  obtain ⟨hcore_le, hcore_lt⟩ :=
    berryEsseen_core_normalized hμ_int3 hμ_mean hμ_var hn hsqS hmeanS hvarS hcfS x
  have hS_apply : ∀ ω, S ω =
      (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) := fun ω ↦ by
    dsimp [S, Z, σ, μ0]
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv, mul_comm (√(n : ℝ))⁻¹]
  have hprob_le : μS.real (Set.Iic x) =
      P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} := by
    dsimp only [μS]
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hS_aem measurableSet_Iic,
      ← measureReal_def]
    congr 1; ext ω; simp [hS_apply]
  have hprob_lt : μS.real (Set.Iio x) =
      P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) < x} := by
    dsimp only [μS]
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hS_aem measurableSet_Iio,
      ← measureReal_def]
    congr 1; ext ω; simp [hS_apply]
  have hrhs_eq : (∫ y : ℝ, |y| ^ 3 ∂μ) / √(n : ℝ) =
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
    rw [hμ_cube, div_div]
  rw [hprob_le, hrhs_eq] at hcore_le
  rw [hprob_lt, hrhs_eq] at hcore_lt
  exact ⟨hcore_le, hcore_lt⟩

/-- **Pointwise standardized i.i.d. Berry–Esseen inequality (`≤ x`, constant `1`)**:
for mutually independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with
`Integrable (fun ω ↦ |X 0 ω| ^ 3) P`, positive variance `0 < Var[X 0; P]`, and `1 ≤ n`, every
`x : ℝ` satisfies
`|P.real {(√Var[X 0; P] * √n)⁻¹ * ∑ j < n, (X j ω - P[X 0]) ≤ x} - Φ(x)| ≤`
`E[|X 0 - P[X 0]| ^ 3] / ((√Var[X 0; P]) ^ 3 * √n)`. -/
theorem abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) (x : ℝ) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
  (berryEsseen_iid_pair hind hident hint3 hvar hn x).1

/-- **Pointwise standardized i.i.d. Berry–Esseen inequality (`< x`, constant `1`)**:
strict-inequality counterpart of `abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one`. -/
theorem abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) (x : ℝ) :
    |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) < x} - cdf (gaussianReal 0 1) x| ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
  (berryEsseen_iid_pair hind hident hint3 hvar hn x).2

/-- **Standardized i.i.d. Berry–Esseen inequality (`sSup` form, `≤ x`, constant `1`)**:
uniform Kolmogorov distance bound over `x : ℝ` with universal constant `1`. -/
theorem sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_one hind hident hint3 hvar hn x

/-- **Zero-mean i.i.d. Berry–Esseen theorem (Section 6, Eq. (19) of `arXiv:2401.15677v1`)**:
for mutually independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with zero
mean `P[X 0] = 0`, finite third absolute moment `T = E[|X 0| ^ 3] < ∞`, positive second moment
`σ ^ 2 = E[X 0 ^ 2] > 0`, and `1 ≤ n`,
`sup_{a ∈ ℝ} |P((σ √n)⁻¹ ∑_{j < n} X_j < a) - Φ(a)| ≤ T / (σ ^ 3 √n)`. -/
theorem sSup_abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P)
    (hmean : P[X 0] = 0) (hσ2 : 0 < ∫ ω, X 0 ω ^ 2 ∂P) (hn : 1 ≤ n) :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (√(∫ ω', X 0 ω' ^ 2 ∂P) * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, X j ω < a} - cdf (gaussianReal 0 1) a|) ≤
      (∫ ω, |X 0 ω| ^ 3 ∂P) / ((√(∫ ω, X 0 ω ^ 2 ∂P)) ^ 3 * √(n : ℝ)) := by
  have hvar_eq : Var[X 0; P] = ∫ ω, X 0 ω ^ 2 ∂P := by
    rw [variance_eq_integral (hident 0).aemeasurable_fst, hmean]
    simp
  have hvar : 0 < Var[X 0; P] := hvar_eq.symm ▸ hσ2
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨a, rfl⟩
  have h := abs_measureReal_iid_sum_lt_sub_cdf_gaussianReal_le_one hind hident hint3 hvar hn a
  simpa only [hvar_eq, hmean, sub_zero] using h

end Papers.arxiv_2401_15677
