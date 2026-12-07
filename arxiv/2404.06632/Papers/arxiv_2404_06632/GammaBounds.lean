

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v1, https://arxiv.org/abs/2404.06632v1, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Algebra.Group.ForwardDiff

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Alzer Polygamma Bounds, Falling Gamma Approximations, and Newton Forward-Difference Remainders

This module establishes the special-function, Stirling-ratio, and finite-difference bounds
underlying relative entropy bounds between sampling without replacement and sampling with
replacement: Alzer rational bounds on `Real.digamma` and `Real.polygamma`, double-sided Stirling
bounds on the logarithmic falling-Gamma quantity `gammaFallLog`, Newton forward-difference
expansions with Lagrange remainder (including the degenerate-endpoint boundary guard), and guarded
small-count logarithmic brackets bounded via Topsøe's rational inequalities.

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `neg_polygamma_one_add_inv_lower`, `neg_polygamma_one_add_inv_upper`,
  `neg_polygamma_one_add_inv_bounds`, `integrableOn_neg_polygamma_one_add_inv_Ioi`,
  `digamma_sub_log_eq_integral_Ioi`, `digamma_sub_log_lower`,
  `digamma_sub_log_upper`, `digamma_sub_log_bounds`: tail-integral representation and
  Alzer rational bounds for `-Real.polygamma 1 x + 1 / x` and `Real.digamma y - Real.log y`.
* `neg_polygamma_one_add_one_le_sub`, `neg_inv_add_one_sub_le`,
  `neg_polygamma_one_add_one_le`, `polygamma_two_neg`, `polygamma_three_pos`,
  `strictMonoOn_polygamma_two_Ioi`, `neg_polygamma_two_le`,
  `neg_polygamma_two_add_one_le_add_inv_pow`, `neg_polygamma_two_add_one_le_inv_sq`,
  `neg_log_Gamma_add_log_Gamma_le_cubic`: higher polygamma signs, monotonicity, shifted upper
  bounds, and global cubic Taylor upper bound for `-Real.log ∘ Real.Gamma`.
* `gammaFallLog`, `gammaFallLog_def`, `gammaFallLog_zero_right`,
  `gammaFallLog_one_right`, `gammaFallLog_eq_mul_log_add_log_Gamma_sub`,
  `gammaFallLog_natCast_eq_log_factorial`, `gammaFallLog_natCast_eq_log_descFactorial`,
  `gammaFallLog_natCast_nonneg`, `gammaFallLog_two_two`, `stirlingFallApprox`,
  `stirlingFallApprox_def`, `stirlingFallApprox_zero_right`, `stirlingFallError`,
  `stirlingFallError_def`, `stirlingFallError_zero_right`,
  `stirlingFallError_nonneg`, `stirlingFallApprox_sub_error_le_gammaFallLog`,
  `gammaFallLog_le_stirlingFallApprox`, `gammaFallLog_bounds`,
  `gammaFallLog_bounds_of_le_sub_one`: falling-Gamma logarithm and Stirling error bounds.
* `exists_mem_Ioo_newton_fwdDiff_remainder`, `exists_mem_Icc_newton_fwdDiff_remainder`,
  `le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos`,
  `newton_fwdDiff_remainder_and_le_of_iteratedDeriv_neg`,
  `not_exists_mem_Ioo_newton_fwdDiff_at_eq`: Newton forward-difference expansion, upper bound,
  and degenerate-endpoint counterexample.
* `smallCountBracket1`, `smallCountBracket1_def`, `smallCountBracket1_of_two_le`,
  `smallCountBracket2`, `smallCountBracket2_def`, `smallCountBracket2_of_three_le`,
  `neg_gammaFallLog_natCast_le_of_three_le`, `two_mul_div_two_add_le_log_one_add`,
  `log_one_add_le_mul_two_add_div`, `smallCountBracket1_add_sub_half_nonneg`,
  `smallCountBracket1_add_sub_half_le`, `smallCountBracket1_bounds`,
  `inv_two_mul_sub_one_le_smallCountBracket2_add`,
  `smallCountBracket2_add_sub_one_nonneg`, `smallCountBracket2_add_sub_one_le`,
  `smallCountBracket2_bounds`, `gammaFallLog_three_one_strict_bounds`,
  `not_log_one_add_le_mul_two_add_div_neg_half`, `smallCountBracket_sign_witnesses`:
  guarded small-count brackets, Topsøe inequalities, rational bounds, and sharpness witnesses.

## Source correspondence

* `main.tex`:
  - Definition 2.2 (Equation (27)), Proposition 2.3 (Equation (28)):
    `gammaFallLog`, `stirlingFallApprox`, `stirlingFallError`,
    `gammaFallLog_bounds`, `gammaFallLog_bounds_of_le_sub_one`.
  - Lemma A.1 (Equations (31)–(32)), Lemma A.2, Lemma 2.5, Proposition 1.2:
    `neg_polygamma_one_add_inv_bounds`, `digamma_sub_log_eq_integral_Ioi`,
    `digamma_sub_log_bounds`, `neg_polygamma_one_add_one_le`,
    `strictMonoOn_polygamma_two_Ioi`, `neg_polygamma_two_add_one_le_add_inv_pow`,
    `neg_polygamma_two_add_one_le_inv_sq`, `neg_log_Gamma_add_log_Gamma_le_cubic`.
  - Lemma A.3, Lemma A.4, Remarks A.5–A.6 (Equation (45)):
    `exists_mem_Ioo_newton_fwdDiff_remainder`, `exists_mem_Icc_newton_fwdDiff_remainder`,
    `le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos`,
    `not_exists_mem_Ioo_newton_fwdDiff_at_eq`, `neg_gammaFallLog_natCast_le_of_three_le`,
    `two_mul_div_two_add_le_log_one_add`, `log_one_add_le_mul_two_add_div`,
    `smallCountBracket1_bounds`, `smallCountBracket2_bounds`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Real Set
open scoped ContDiff Topology fwdDiff

namespace Papers.arxiv_2404_06632

/-! ### Section 1: Alzer Digamma and Polygamma Bounds -/

private lemma one_div_one_sub_exp_neg_eq_binetKernel {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) = 1 / t + 1 / 2 + t * binetKernel t := by
  have het : exp t - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr ht)).ne'
  have h1et : 1 - exp (-t) ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hmul : exp (-t) * exp t = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [binetKernel_def]; field_simp [ht.ne', het, h1et]; linear_combination 2 * t * hmul

private lemma neg_binetKernelRem_one_eq {t : ℝ} :
    -binetKernelRem 1 t = 1 / 12 - binetKernel t := by
  rw [binetKernelRem_succ 0 t, binetKernelRem_zero]
  simp only [mul_zero, zero_add, mul_one, pow_zero, bernoulli_two, Nat.factorial_two,
    Rat.cast_inv, Rat.cast_ofNat, Nat.cast_ofNat]; ring

private lemma sub_binetKernel_bounds {t : ℝ} (ht : 0 < t) :
    0 < 1 / 12 - binetKernel t ∧ 1 / 12 - binetKernel t < t ^ 2 / 720 := by
  have hpos := neg_one_pow_mul_binetKernelRem_pos 1 ht
  have hlt := neg_one_pow_mul_binetKernelRem_lt 1 ht
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  rw [pow_one, neg_one_mul, neg_binetKernelRem_one_eq] at hpos hlt
  simp only [Nat.reduceAdd, Nat.reduceMul, hb4, hf4] at hlt; norm_num at hlt
  exact ⟨hpos, by linarith⟩

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi_aux {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-x * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hx).congr_fun
    (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, neg_mul]) measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi_aux {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * exp (-x * t) = (k.factorial : ℝ) / x ^ (k + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hx
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * exp (-x * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * exp (-(x * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, rpow_natCast, neg_mul]
  rw [hcongr, h, Gamma_nat_eq_factorial, one_div, inv_rpow hx.le,
    show x ^ ((k : ℝ) + 1) = x ^ (k + 1) by exact_mod_cast rpow_natCast x (k + 1), div_eq_inv_mul]

private lemma neg_polygamma_one_add_inv_eq_integral {x : ℝ} (hx : 0 < x) :
    -polygamma 1 x + 1 / x = -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) +
      ∫ t in Ioi (0 : ℝ), t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t) ∧
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t)) (Ioi 0) := by
  have hint0 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 0
  have hint1 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 1
  have hint2 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 2
  have hint_pg := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hx
  have hint01 : IntegrableOn
      (fun t : ℝ ↦ t ^ 0 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 1 * exp (-x * t))) (Ioi 0) :=
    hint0.add (hint1.const_mul (1 / 2))
  have hint012 : IntegrableOn
      (fun t : ℝ ↦ (t ^ 0 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 1 * exp (-x * t))) +
        (1 / 12 : ℝ) * (t ^ 2 * exp (-x * t))) (Ioi 0) :=
    hint01.add (hint2.const_mul (1 / 12))
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t) =
        ((t ^ 0 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 1 * exp (-x * t))) +
          (1 / 12 : ℝ) * (t ^ 2 * exp (-x * t))) - t ^ 1 * exp (-x * t) / (1 - exp (-t)) := by
    have hb := one_div_one_sub_exp_neg_eq_binetKernel ht
    have hmul : t * exp (-x * t) / (1 - exp (-t)) = t * (1 / (1 - exp (-t))) * exp (-x * t) := by
      ring
    rw [pow_zero, one_mul, pow_one, hmul, hb]; field_simp [ht.out.ne']; ring
  have hint_rem : IntegrableOn
      (fun t : ℝ ↦ t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t)) (Ioi 0) :=
    (hint012.sub hint_pg).congr_fun (fun t ht ↦ (hpoint t ht).symm) measurableSet_Ioi
  refine ⟨?_, hint_rem⟩
  have hpg := neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hx
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hpg
  have hval : ∫ t in Ioi (0 : ℝ), t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t) =
      1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - polygamma 1 x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_sub hint012 hint_pg,
      integral_add hint01 (hint2.const_mul _), integral_add hint0 (hint1.const_mul _),
      integral_const_mul, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_aux hx 0,
      integral_pow_mul_exp_neg_mul_Ioi_aux hx 1, integral_pow_mul_exp_neg_mul_Ioi_aux hx 2, ← hpg]
    norm_num; ring
  simp only [neg_div] at *; linarith

/-- Alzer rational lower bound `-1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) ≤ -polygamma 1 x + 1 / x`
for `0 < x`. -/
theorem neg_polygamma_one_add_inv_lower {x : ℝ} (hx : 0 < x) :
    -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) ≤ -polygamma 1 x + 1 / x := by
  obtain ⟨heq, _⟩ := neg_polygamma_one_add_inv_eq_integral hx
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have hb := (sub_binetKernel_bounds ht).1; positivity
  linarith

/-- Alzer rational upper bound
`-polygamma 1 x + 1 / x ≤ -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) + 1 / (30 * x ^ 5)` for `0 < x`. -/
theorem neg_polygamma_one_add_inv_upper {x : ℝ} (hx : 0 < x) :
    -polygamma 1 x + 1 / x ≤ -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) + 1 / (30 * x ^ 5) := by
  obtain ⟨heq, hint_rem⟩ := neg_polygamma_one_add_inv_eq_integral hx
  have hint4 := (integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 4).const_mul (1 / 720 : ℝ)
  have hle : ∫ t in Ioi (0 : ℝ), t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), (1 / 720 : ℝ) * (t ^ 4 * exp (-x * t)) := by
    refine setIntegral_mono_on hint_rem hint4 measurableSet_Ioi fun t ht ↦ ?_
    have hb := (sub_binetKernel_bounds ht).2.le
    calc
      t ^ 2 * (1 / 12 - binetKernel t) * exp (-x * t)
        ≤ t ^ 2 * (t ^ 2 / 720) * exp (-x * t) := by gcongr
      _ = (1 / 720 : ℝ) * (t ^ 4 * exp (-x * t)) := by ring
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_aux hx 4, hf4, Nat.cast_ofNat] at hle
  linarith [show (1 / 720 : ℝ) * (24 / x ^ 5) = 1 / (30 * x ^ 5) by ring]

/-- Combined two-sided rational bounds on `-polygamma 1 x + 1 / x` for `0 < x`. -/
theorem neg_polygamma_one_add_inv_bounds {x : ℝ} (hx : 0 < x) :
    -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) ≤ -polygamma 1 x + 1 / x ∧
      -polygamma 1 x + 1 / x ≤ -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) + 1 / (30 * x ^ 5) :=
  ⟨neg_polygamma_one_add_inv_lower hx, neg_polygamma_one_add_inv_upper hx⟩

private lemma neg_polygamma_one_add_inv_nonpos {x : ℝ} (hx : 0 < x) :
    -polygamma 1 x + 1 / x ≤ 0 := by
  have hint0 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 0
  have hint_pg := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hx
  have hpg := neg_one_pow_mul_polygamma_eq_integral (le_refl 1) hx
  rw [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hpg
  have h0 := integral_pow_mul_exp_neg_mul_Ioi_aux hx 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h0
  have hle : ∫ t in Ioi (0 : ℝ), exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), t ^ 1 * exp (-x * t) / (1 - exp (-t)) := by
    refine setIntegral_mono_on (hint0.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi)
      hint_pg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    rw [pow_one, le_div_iff₀ hden]; nlinarith [add_one_le_exp (-t), exp_pos (-x * t)]
  linarith

private lemma hasDerivAt_polygamma_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (polygamma m) (polygamma (m + 1) x) x := by
  rw [polygamma_succ]
  exact (differentiableAt_polygamma m fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt

private lemma hasDerivAt_log_sub_digamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ log u - digamma u) (-polygamma 1 x + 1 / x) x := by
  have hd_dig : HasDerivAt digamma (polygamma 1 x) x := by
    simpa [funext polygamma_zero] using hasDerivAt_polygamma_of_pos 0 hx
  exact ((hasDerivAt_log hx.ne').sub hd_dig).congr_deriv (by ring)

private lemma tendsto_log_sub_digamma_atTop :
    Tendsto (fun x : ℝ ↦ log x - digamma x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_sub_comm]; exact abs_digamma_sub_log_le hx

/-- Integrability of `x ↦ -polygamma 1 x + 1 / x` on `(y, ∞)` for every `0 < y`. -/
theorem integrableOn_neg_polygamma_one_add_inv_Ioi {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ -polygamma 1 x + 1 / x) (Set.Ioi y) :=
  integrableOn_Ioi_deriv_of_nonpos'
    (fun x (hx : y ≤ x) ↦ hasDerivAt_log_sub_digamma (hy.trans_le hx))
    (fun x (hx : y < x) ↦ neg_polygamma_one_add_inv_nonpos (hy.trans hx))
    tendsto_log_sub_digamma_atTop

/-- Tail-integral representation `digamma y - log y = ∫ x in Ioi y, (-polygamma 1 x + 1 / x)`
for `0 < y`. -/
theorem digamma_sub_log_eq_integral_Ioi {y : ℝ} (hy : 0 < y) :
    digamma y - log y = ∫ x in Set.Ioi y, (-polygamma 1 x + 1 / x) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos'
    (fun x (hx : y ≤ x) ↦ hasDerivAt_log_sub_digamma (hy.trans_le hx))
    (fun x (hx : y < x) ↦ neg_polygamma_one_add_inv_nonpos (hy.trans hx))
    tendsto_log_sub_digamma_atTop
  linarith

private lemma integral_Ioi_inv_pow {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ 1 / x ^ (k + 1)) (Ioi y) ∧
      ∫ x in Ioi y, 1 / x ^ (k + 1) = 1 / ((k : ℝ) * y ^ k) := by
  let g : ℝ → ℝ := fun x ↦ -1 / ((k : ℝ) * x ^ k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd (x : ℝ) (hx : x ∈ Ici y) : HasDerivAt g (1 / x ^ (k + 1)) x := by
    have hx0 : 0 < x := hy.trans_le hx
    have hinv := ((hasDerivAt_pow k x).inv (pow_ne_zero k hx0.ne')).const_mul (-1 / (k : ℝ))
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp [g]; ring
    · have hpow : (x ^ k) ^ 2 = x ^ (k - 1) * x ^ (k + 1) := by
        rw [← pow_mul, ← pow_add, show k * 2 = k - 1 + (k + 1) by omega]
      rw [hpow]; field_simp [hx0.ne', hk_pos.ne']
  have hnn (x : ℝ) (hx : x ∈ Ioi y) : 0 ≤ 1 / x ^ (k + 1) := by have := hy.trans hx; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by omega : k ≠ 0)).const_mul_atTop hk_pos)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim, ?_⟩
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
  dsimp [g] at hval; simp only [neg_div] at hval ⊢; linarith

/-- Alzer lower bound `0 ≤ digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2)` for `0 < y`. -/
theorem digamma_sub_log_lower {y : ℝ} (hy : 0 < y) :
    0 ≤ digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2) := by
  obtain ⟨hi1, hv1⟩ := integral_Ioi_inv_pow (by omega : 1 ≤ 1) hy
  obtain ⟨hi2, hv2⟩ := integral_Ioi_inv_pow (by omega : 1 ≤ 2) hy
  have hle : ∫ x in Ioi y, ((-1 / 2 : ℝ) * (1 / x ^ (1 + 1)) + (-1 / 6 : ℝ) * (1 / x ^ (2 + 1))) ≤
      ∫ x in Ioi y, (-polygamma 1 x + 1 / x) := by
    refine setIntegral_mono_on ((hi1.const_mul _).add (hi2.const_mul _))
      (integrableOn_neg_polygamma_one_add_inv_Ioi hy) measurableSet_Ioi fun x (hx : y < x) ↦ ?_
    have h := neg_polygamma_one_add_inv_lower (hy.trans hx)
    linarith [show (-1 / 2 : ℝ) * (1 / x ^ (1 + 1)) + (-1 / 6 : ℝ) * (1 / x ^ (2 + 1)) =
      -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) by ring]
  rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    hv1, hv2, ← digamma_sub_log_eq_integral_Ioi hy, Nat.cast_one, Nat.cast_ofNat, pow_one] at hle
  linarith [show (-1 / 2 : ℝ) * (1 / (1 * y)) + (-1 / 6 : ℝ) * (1 / (2 * y ^ 2)) =
    -(1 / (2 * y)) - 1 / (12 * y ^ 2) by ring]

/-- Alzer fourth-order upper bound
`digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2) ≤ 1 / (120 * y ^ 4)` for `0 < y`. -/
theorem digamma_sub_log_upper {y : ℝ} (hy : 0 < y) :
    digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2) ≤ 1 / (120 * y ^ 4) := by
  obtain ⟨hi1, hv1⟩ := integral_Ioi_inv_pow (by omega : 1 ≤ 1) hy
  obtain ⟨hi2, hv2⟩ := integral_Ioi_inv_pow (by omega : 1 ≤ 2) hy
  obtain ⟨hi4, hv4⟩ := integral_Ioi_inv_pow (by omega : 1 ≤ 4) hy
  have hi12 : IntegrableOn
      (fun x : ℝ ↦ (-1 / 2 : ℝ) * (1 / x ^ (1 + 1)) + (-1 / 6 : ℝ) * (1 / x ^ (2 + 1))) (Ioi y) :=
    (hi1.const_mul (-1 / 2 : ℝ)).add (hi2.const_mul (-1 / 6 : ℝ))
  have hle : ∫ x in Ioi y, (-polygamma 1 x + 1 / x) ≤
      ∫ x in Ioi y, (((-1 / 2 : ℝ) * (1 / x ^ (1 + 1)) + (-1 / 6 : ℝ) * (1 / x ^ (2 + 1))) +
        (1 / 30 : ℝ) * (1 / x ^ (4 + 1))) := by
    refine setIntegral_mono_on (integrableOn_neg_polygamma_one_add_inv_Ioi hy)
      (hi12.add (hi4.const_mul _)) measurableSet_Ioi fun x (hx : y < x) ↦ ?_
    have h := neg_polygamma_one_add_inv_upper (hy.trans hx)
    linarith [show ((-1 / 2 : ℝ) * (1 / x ^ (1 + 1)) + (-1 / 6 : ℝ) * (1 / x ^ (2 + 1))) +
      (1 / 30 : ℝ) * (1 / x ^ (4 + 1)) =
      -1 / (2 * x ^ 2) - 1 / (6 * x ^ 3) + 1 / (30 * x ^ 5) by ring]
  rw [integral_add hi12 (hi4.const_mul _), integral_add (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hv1, hv2, hv4,
    ← digamma_sub_log_eq_integral_Ioi hy, Nat.cast_one, Nat.cast_ofNat, pow_one] at hle
  linarith [show (-1 / 2 : ℝ) * (1 / (1 * y)) + (-1 / 6 : ℝ) * (1 / (2 * y ^ 2)) +
    (1 / 30 : ℝ) * (1 / (4 * y ^ 4)) =
    -(1 / (2 * y)) - 1 / (12 * y ^ 2) + 1 / (120 * y ^ 4) by ring]

/-- Combined two-sided fourth-order Alzer bounds on `digamma y - log y` for `0 < y`. -/
theorem digamma_sub_log_bounds {y : ℝ} (hy : 0 < y) :
    0 ≤ digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2) ∧
      digamma y - log y + 1 / (2 * y) + 1 / (12 * y ^ 2) ≤ 1 / (120 * y ^ 4) :=
  ⟨digamma_sub_log_lower hy, digamma_sub_log_upper hy⟩

/-- Shifted trigamma upper bound `-polygamma 1 (x + 1) ≤ -1 / (x + 1) - 1 / (2 * (x + 1) ^ 2)`
for `0 < x`. -/
theorem neg_polygamma_one_add_one_le_sub {x : ℝ} (hx : 0 < x) :
    -polygamma 1 (x + 1) ≤ -1 / (x + 1) - 1 / (2 * (x + 1) ^ 2) := by
  have hx1 : 0 < x + 1 := by linarith
  have hup := neg_polygamma_one_add_inv_upper hx1
  have htail : 1 / (30 * (x + 1) ^ 5) ≤ 1 / (6 * (x + 1) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : 1 ≤ (x + 1) ^ 2 := by nlinarith
    calc
      1 * (6 * (x + 1) ^ 3) ≤ 5 * (x + 1) ^ 2 * (6 * (x + 1) ^ 3) := by gcongr; linarith
      _ = 1 * (30 * (x + 1) ^ 5) := by ring
  simp only [neg_div] at hup ⊢; linarith

/-- Rational comparison `-1 / (x + 1) - 1 / (2 * (x + 1) ^ 2) ≤ -1 / x + 1 / (2 * x ^ 2)`
for `0 < x`. -/
theorem neg_inv_add_one_sub_le {x : ℝ} (hx : 0 < x) :
    -1 / (x + 1) - 1 / (2 * (x + 1) ^ 2) ≤ -1 / x + 1 / (2 * x ^ 2) := by
  have hx1 : 0 < x + 1 := by linarith
  have hdiff : (-1 / x + 1 / (2 * x ^ 2)) - (-1 / (x + 1) - 1 / (2 * (x + 1) ^ 2)) =
      1 / (2 * x ^ 2 * (x + 1) ^ 2) := by field_simp [hx.ne', hx1.ne']; ring
  linarith [show 0 < 1 / (2 * x ^ 2 * (x + 1) ^ 2) by positivity]

/-- Shifted trigamma upper bound `-polygamma 1 (x + 1) ≤ -1 / x + 1 / (2 * x ^ 2)` for `0 < x`. -/
theorem neg_polygamma_one_add_one_le {x : ℝ} (hx : 0 < x) :
    -polygamma 1 (x + 1) ≤ -1 / x + 1 / (2 * x ^ 2) :=
  (neg_polygamma_one_add_one_le_sub hx).trans (neg_inv_add_one_sub_le hx)

/-- Strict negativity `polygamma 2 x < 0` of the tetragamma function on `(0, ∞)`. -/
theorem polygamma_two_neg {x : ℝ} (hx : 0 < x) : polygamma 2 x < 0 := by
  have h := neg_one_pow_mul_polygamma_pos (m := 2) (by omega) hx; norm_num at h; exact h

/-- Strict positivity `0 < polygamma 3 x` of the pentagamma function on `(0, ∞)`. -/
theorem polygamma_three_pos {x : ℝ} (hx : 0 < x) : 0 < polygamma 3 x := by
  have h := neg_one_pow_mul_polygamma_pos (m := 3) (by omega) hx; norm_num at h; exact h

/-- Strict monotonicity of `polygamma 2` on `(0, ∞)`. -/
theorem strictMonoOn_polygamma_two_Ioi : StrictMonoOn (polygamma 2) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (contDiffOn_polygamma_Ioi 2).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [← polygamma_succ 2 x]; exact polygamma_three_pos hx

/-- Upper bound `-polygamma 2 x ≤ 1 / x ^ 2 + 1 / x ^ 3 + 1 / (2 * x ^ 4)` for `0 < x`. -/
theorem neg_polygamma_two_le {x : ℝ} (hx : 0 < x) :
    -polygamma 2 x ≤ 1 / x ^ 2 + 1 / x ^ 3 + 1 / (2 * x ^ 4) := by
  have hpg := neg_one_pow_mul_polygamma_eq_integral (m := 2) (by omega) hx
  rw [show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, neg_one_mul] at hpg
  have hint_pg := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (m := 2) (by omega) hx
  have hint1 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 1
  have hint2 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 2
  have hint3 := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hx 3
  have hint12 : IntegrableOn
      (fun t : ℝ ↦ t ^ 1 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 2 * exp (-x * t))) (Ioi 0) :=
    hint1.add (hint2.const_mul (1 / 2))
  have hle : ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-x * t) / (1 - exp (-t)) ≤
      ∫ t in Ioi (0 : ℝ), ((t ^ 1 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 2 * exp (-x * t))) +
        (1 / 12 : ℝ) * (t ^ 3 * exp (-x * t))) := by
    refine setIntegral_mono_on hint_pg (hint12.add (hint3.const_mul (1 / 12)))
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hb := one_div_one_sub_exp_neg_eq_binetKernel ht
    have hkl := binetKernel_le ht
    have hrew : t ^ 2 * exp (-x * t) / (1 - exp (-t)) =
        (t ^ 1 * exp (-x * t) + (1 / 2 : ℝ) * (t ^ 2 * exp (-x * t))) +
          binetKernel t * (t ^ 3 * exp (-x * t)) := by
      have hmul : t ^ 2 * exp (-x * t) / (1 - exp (-t)) =
          t ^ 2 * (1 / (1 - exp (-t))) * exp (-x * t) := by ring
      rw [hmul, hb, pow_one]; field_simp [ht.ne']
    rw [hrew]; gcongr
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  rw [← hpg, integral_add hint12 (hint3.const_mul _), integral_add hint1 (hint2.const_mul _),
    integral_const_mul, integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi_aux hx 1,
    integral_pow_mul_exp_neg_mul_Ioi_aux hx 2, integral_pow_mul_exp_neg_mul_Ioi_aux hx 3,
    hf3, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat] at hle
  linarith [show 1 / x ^ (1 + 1) + (1 / 2 : ℝ) * (2 / x ^ (2 + 1)) +
      (1 / 12 : ℝ) * (6 / x ^ (3 + 1)) = 1 / x ^ 2 + 1 / x ^ 3 + 1 / (2 * x ^ 4) by ring]

/-- Shifted tetragamma upper bound
`-polygamma 2 (x + 1) ≤ 1 / (1 + x) ^ 2 + 2 / (1 + x) ^ 3` for `0 < x`. -/
theorem neg_polygamma_two_add_one_le_add_inv_pow {x : ℝ} (hx : 0 < x) :
    -polygamma 2 (x + 1) ≤ 1 / (1 + x) ^ 2 + 2 / (1 + x) ^ 3 := by
  have hx1 : 0 < x + 1 := by linarith
  have hbd := neg_polygamma_two_le hx1
  have htail : 1 / (2 * (x + 1) ^ 4) ≤ 1 / (x + 1) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * (x + 1) ^ 3 ≤ 2 * (x + 1) * (x + 1) ^ 3 := by gcongr; linarith
      _ = 1 * (2 * (x + 1) ^ 4) := by ring
  rw [show 1 + x = x + 1 by ring]
  linarith [show 1 / (x + 1) ^ 3 + 1 / (x + 1) ^ 3 = 2 / (x + 1) ^ 3 by ring]

/-- Shifted tetragamma upper bound `-polygamma 2 (x + 1) ≤ 1 / x ^ 2` for `1 / 2 ≤ x`. -/
theorem neg_polygamma_two_add_one_le_inv_sq {x : ℝ} (hx : 1 / 2 ≤ x) :
    -polygamma 2 (x + 1) ≤ 1 / x ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hshift := polygamma_add_one_of_pos (m := 2) (by omega) hx_pos
  norm_num at hshift
  have hbd := neg_polygamma_two_le hx_pos
  have hrem : 1 / x ^ 3 + 1 / (2 * x ^ 4) - 2 / x ^ 3 ≤ 0 := by
    rw [show 1 / x ^ 3 + 1 / (2 * x ^ 4) - 2 / x ^ 3 = (1 - 2 * x) / (2 * x ^ 4) by
      field_simp [hx_pos.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma nonneg_on_Ici_of_deriv {f f' : ℝ → ℝ} {v : ℝ}
    (hd : ∀ {w : ℝ}, v ≤ w → HasDerivAt f (f' w) w) (hfv : f v = 0)
    (hf' : ∀ w, v < w → 0 ≤ f' w) {u : ℝ} (hvu : v ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Ici v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici v)
      (fun w (hw : v ≤ w) ↦ (hd hw).continuousAt.continuousWithinAt)
      (fun w hw ↦ ?_) fun w hw ↦ ?_
    · rw [interior_Ici] at hw; exact (hd hw.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hw; rw [(hd hw.le).deriv]; exact hf' w hw
  simpa [hfv] using hmono self_mem_Ici hvu hvu

private lemma nonpos_Ioc_of_deriv {f f' : ℝ → ℝ} {v : ℝ}
    (hd : ∀ {w : ℝ}, 0 < w → HasDerivAt f (f' w) w) (hfv : f v = 0)
    (hf' : ∀ w, 0 < w → w < v → 0 ≤ f' w) {u : ℝ} (hu : 0 < u) (huv : u ≤ v) : f u ≤ 0 := by
  have hmono : MonotoneOn f (Ioc 0 v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 v)
      (fun w hw ↦ (hd hw.1).continuousAt.continuousWithinAt)
      (fun w hw ↦ ?_) fun w hw ↦ ?_
    · rw [interior_Ioc] at hw; exact (hd hw.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hw; rw [(hd hw.1).deriv]; exact hf' w hw.1 hw.2
  simpa [hfv] using hmono ⟨hu, huv⟩ ⟨hu.trans_le huv, le_rfl⟩ huv

/-- Global cubic Taylor upper bound for `-log ∘ Gamma` on `(0, ∞)`: for all `0 < u` and `0 < v`,
`-log (Gamma u) + log (Gamma v) ≤ -digamma v * (u - v) - polygamma 1 v * (u - v) ^ 2 / 2 -
polygamma 2 v * (u - v) ^ 3 / 6`. -/
theorem neg_log_Gamma_add_log_Gamma_le_cubic {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    -log (Gamma u) + log (Gamma v) ≤
      -digamma v * (u - v) - polygamma 1 v * (u - v) ^ 2 / 2 -
        polygamma 2 v * (u - v) ^ 3 / 6 := by
  let φ0 : ℝ → ℝ := fun w ↦
    (-digamma v * (w - v) - polygamma 1 v * (w - v) ^ 2 / 2 -
      polygamma 2 v * (w - v) ^ 3 / 6) - (-log (Gamma w) + log (Gamma v))
  let φ1 : ℝ → ℝ := fun w ↦
    -digamma v - polygamma 1 v * (w - v) - polygamma 2 v * (w - v) ^ 2 / 2 + digamma w
  let φ2 : ℝ → ℝ := fun w ↦ -polygamma 1 v - polygamma 2 v * (w - v) + polygamma 1 w
  let φ3 : ℝ → ℝ := fun w ↦ -polygamma 2 v + polygamma 2 w
  have hd0 {w : ℝ} (hw : 0 < w) : HasDerivAt φ0 (φ1 w) w := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - v) 1 w := (hasDerivAt_id w).sub_const v
    have hlg := hasDerivAt_log_Gamma (x := w) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((((hlin.const_mul (-digamma v)).sub (((hlin.pow 2).const_mul (polygamma 1 v)).div_const
      2)).sub (((hlin.pow 3).const_mul (polygamma 2 v)).div_const 6)).sub
      (hlg.neg.add_const (log (Gamma v)))).congr_deriv (by ring)
  have hd1 {w : ℝ} (hw : 0 < w) : HasDerivAt φ1 (φ2 w) w := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - v) 1 w := (hasDerivAt_id w).sub_const v
    have hdig : HasDerivAt digamma (polygamma 1 w) w := by
      simpa [funext polygamma_zero] using hasDerivAt_polygamma_of_pos 0 hw
    exact ((((hasDerivAt_const w (-digamma v)).sub (hlin.const_mul (polygamma 1 v))).sub
      (((hlin.pow 2).const_mul (polygamma 2 v)).div_const 2)).add hdig).congr_deriv (by ring)
  have hd2 {w : ℝ} (hw : 0 < w) : HasDerivAt φ2 (φ3 w) w := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - v) 1 w := (hasDerivAt_id w).sub_const v
    exact (((hasDerivAt_const w (-polygamma 1 v)).sub (hlin.const_mul (polygamma 2 v))).add
      (hasDerivAt_polygamma_of_pos 1 hw)).congr_deriv (by ring)
  have h0 : 0 ≤ φ0 u := by
    rcases le_total v u with hvu | huv
    · refine nonneg_on_Ici_of_deriv (fun hw ↦ hd0 (hv.trans_le hw)) (by simp [φ0]) (fun w hw ↦ ?_)
        hvu
      refine nonneg_on_Ici_of_deriv (fun hw' ↦ hd1 (hv.trans_le hw')) (by simp [φ1])
        (fun y hy ↦ ?_) hw.le
      refine nonneg_on_Ici_of_deriv (fun hy' ↦ hd2 (hv.trans_le hy')) (by simp [φ2])
        (fun z hz ↦ ?_) hy.le
      have := strictMonoOn_polygamma_two_Ioi.monotoneOn hv (hv.trans hz) hz.le
      dsimp [φ3]; linarith
    · have hneg0 : (-φ0) u ≤ 0 := by
        refine nonpos_Ioc_of_deriv (fun hw ↦ (hd0 hw).neg) (by simp [φ0]) (fun w hw1 hw2 ↦ ?_)
          hu huv
        have hneg1 : φ1 w ≤ 0 := by
          refine nonpos_Ioc_of_deriv hd1 (by simp [φ1]) (fun y hy1 hy2 ↦ ?_) hw1 hw2.le
          have hneg2 : (-φ2) y ≤ 0 := by
            refine nonpos_Ioc_of_deriv (fun hy ↦ (hd2 hy).neg) (by simp [φ2])
              (fun z hz1 hz2 ↦ ?_) hy1 hy2.le
            have := strictMonoOn_polygamma_two_Ioi.monotoneOn hz1 hv hz2.le
            dsimp [φ3]; linarith
          simp only [Pi.neg_apply] at hneg2; linarith
        linarith
      simp only [Pi.neg_apply] at hneg0; linarith
  dsimp [φ0] at h0; linarith

/-! ### Section 2: Logarithmic Falling Gamma Ratio and Stirling Bounds -/

/-- The logarithmic falling-Gamma ratio `log (a ^ b * Gamma (a - b + 1) / Gamma (a + 1))`. -/
def gammaFallLog (a b : ℝ) : ℝ := log (a ^ b * Gamma (a - b + 1) / Gamma (a + 1))

/-- Definitional unfolding of `Real.gammaFallLog`. -/
theorem gammaFallLog_def (a b : ℝ) :
    gammaFallLog a b = log (a ^ b * Gamma (a - b + 1) / Gamma (a + 1)) := by rfl

/-- Evaluation `gammaFallLog a 0 = 0` for `0 ≤ a`. -/
@[simp, grind =]
theorem gammaFallLog_zero_right {a : ℝ} (ha : 0 ≤ a) : gammaFallLog a 0 = 0 := by
  rw [gammaFallLog_def, rpow_zero, one_mul, sub_zero,
    div_self (Gamma_pos_of_pos (by linarith)).ne', log_one]

/-- Evaluation `gammaFallLog a 1 = 0` for `0 < a`. -/
@[simp, grind =]
theorem gammaFallLog_one_right {a : ℝ} (ha : 0 < a) : gammaFallLog a 1 = 0 := by
  rw [gammaFallLog_def, rpow_one, sub_add_cancel, Gamma_add_one ha.ne',
    div_self (mul_pos ha (Gamma_pos_of_pos ha)).ne', log_one]

/-- Additive logarithmic decomposition of `Real.gammaFallLog a b` for `0 < a` and `b ≤ a`. -/
theorem gammaFallLog_eq_mul_log_add_log_Gamma_sub {a b : ℝ} (ha : 0 < a) (hba : b ≤ a) :
    gammaFallLog a b = b * log a + log (Gamma (a - b + 1)) - log (Gamma (a + 1)) := by
  have hrpow : 0 < a ^ b := rpow_pos_of_pos ha b
  have hG1 : 0 < Gamma (a - b + 1) := Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Gamma (a + 1) := Gamma_pos_of_pos (by linarith)
  rw [gammaFallLog_def, log_div (mul_pos hrpow hG1).ne' hG2.ne', log_mul hrpow.ne' hG1.ne',
    log_rpow ha]

/-- Factorial form of `Real.gammaFallLog` at natural arguments `1 ≤ a` and `b ≤ a`. -/
theorem gammaFallLog_natCast_eq_log_factorial {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) :
    gammaFallLog a b = log ((a : ℝ) ^ b * ((a - b).factorial : ℝ) / (a.factorial : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hpow : (0 : ℝ) < (a : ℝ) ^ b := pow_pos ha_pos b
  have hf1 : (0 : ℝ) < (a - b).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hf2 : (0 : ℝ) < a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [gammaFallLog_eq_mul_log_add_log_Gamma_sub ha_pos (Nat.cast_le.mpr hba),
    show (a : ℝ) - b + 1 = ((a - b : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hba],
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, log_div (mul_pos hpow hf1).ne' hf2.ne',
    log_mul hpow.ne' hf1.ne', log_pow]

/-- Descending-factorial form of `Real.gammaFallLog` at natural arguments `1 ≤ a` and `b ≤ a`. -/
theorem gammaFallLog_natCast_eq_log_descFactorial {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) :
    gammaFallLog a b = log ((a : ℝ) ^ b / (a.descFactorial b : ℝ)) := by
  rw [gammaFallLog_natCast_eq_log_factorial ha hba]
  have hfac : (a.factorial : ℝ) = ((a - b).factorial : ℝ) * (a.descFactorial b : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hba).symm
  have hf1 : ((a - b).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd : (a.descFactorial b : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hba).ne'
  rw [hfac]; congr 1; field_simp [hf1, hd]

/-- Nonnegativity `0 ≤ gammaFallLog a b` at natural arguments `b ≤ a`. -/
theorem gammaFallLog_natCast_nonneg {a b : ℕ} (hba : b ≤ a) : 0 ≤ gammaFallLog a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hba; simp
  · rw [gammaFallLog_natCast_eq_log_descFactorial ha hba]
    have hd_pos : (0 : ℝ) < a.descFactorial b := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hba)
    exact log_nonneg ((one_le_div hd_pos).mpr (by exact_mod_cast Nat.descFactorial_le_pow a b))

/-- Evaluation `gammaFallLog 2 2 = log 2`. -/
@[simp, grind =]
theorem gammaFallLog_two_two : gammaFallLog 2 2 = log 2 := by
  have h := gammaFallLog_natCast_eq_log_factorial (a := 2) (b := 2) (by omega) le_rfl
  norm_num at h ⊢; exact h

/-- Stirling falling-ratio approximation
`(a - b + 1 / 2) * log ((a - b) / a) + b + 1 / (12 * (a - b)) - 1 / (12 * a)`. -/
def stirlingFallApprox (a b : ℝ) : ℝ :=
  (a - b + 1 / 2) * log ((a - b) / a) + b + 1 / (12 * (a - b)) - 1 / (12 * a)

/-- Definitional unfolding of `Real.stirlingFallApprox`. -/
theorem stirlingFallApprox_def (a b : ℝ) :
    stirlingFallApprox a b =
      (a - b + 1 / 2) * log ((a - b) / a) + b + 1 / (12 * (a - b)) - 1 / (12 * a) := by rfl

/-- Evaluation `stirlingFallApprox a 0 = 0` for `0 < a`. -/
@[simp, grind =]
theorem stirlingFallApprox_zero_right {a : ℝ} (ha : 0 < a) : stirlingFallApprox a 0 = 0 := by
  rw [stirlingFallApprox_def, sub_zero, div_self ha.ne', log_one, mul_zero, zero_add, zero_add,
    sub_self]

/-- Stirling falling-ratio cubic error `(1 / 360) * (1 / (a - b) ^ 3 - 1 / a ^ 3)`. -/
def stirlingFallError (a b : ℝ) : ℝ := (1 / 360) * (1 / (a - b) ^ 3 - 1 / a ^ 3)

/-- Definitional unfolding of `Real.stirlingFallError`. -/
theorem stirlingFallError_def (a b : ℝ) :
    stirlingFallError a b = (1 / 360) * (1 / (a - b) ^ 3 - 1 / a ^ 3) := by rfl

/-- Evaluation `stirlingFallError a 0 = 0`. -/
@[simp, grind =]
theorem stirlingFallError_zero_right (a : ℝ) : stirlingFallError a 0 = 0 := by
  rw [stirlingFallError_def, sub_zero, sub_self, mul_zero]

/-- Nonnegativity `0 ≤ stirlingFallError a b` for `0 ≤ b` and `b < a`. -/
theorem stirlingFallError_nonneg {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    0 ≤ stirlingFallError a b := by
  have hu : 0 < a - b := by linarith
  rw [stirlingFallError_def]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)))

private lemma stirlingFallApprox_sub_gammaFallLog_eq_integral {a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a) :
    stirlingFallApprox a b - gammaFallLog a b =
      ∫ t in Ioi (0 : ℝ), (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t)) ∧
    IntegrableOn
      (fun t : ℝ ↦ (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t))) (Ioi 0) := by
  have hu : 0 < a - b := by linarith
  have ha : 0 < a := by linarith
  have hgu : log (Gamma (a - b + 1)) = log (a - b) + log (Gamma (a - b)) := by
    rw [Gamma_add_one hu.ne', log_mul hu.ne' (Gamma_pos_of_pos hu).ne']
  have hga : log (Gamma (a + 1)) = log a + log (Gamma a) := by
    rw [Gamma_add_one ha.ne', log_mul ha.ne' (Gamma_pos_of_pos ha).ne']
  have hbinet_u := binetMu_sub_sum_eq_integral_binetKernelRem hu 1
  have hbinet_a := binetMu_sub_sum_eq_integral_binetKernelRem ha 1
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, mul_one, pow_one,
    bernoulli_two, Rat.cast_inv, Rat.cast_ofNat] at hbinet_u hbinet_a
  rw [show (6 : ℝ)⁻¹ / (2 * (a - b)) = 1 / (12 * (a - b)) by field_simp [hu.ne']; ring] at hbinet_u
  rw [show (6 : ℝ)⁻¹ / (2 * a) = 1 / (12 * a) by field_simp [ha.ne']; ring] at hbinet_a
  have hint_u := integrableOn_binetKernelRem_mul_exp hu 1
  have hint_a := integrableOn_binetKernelRem_mul_exp ha 1
  have hpoint (t : ℝ) :
      (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t)) =
        binetKernelRem 1 t * exp (-a * t) - binetKernelRem 1 t * exp (-(a - b) * t) := by
    rw [← neg_binetKernelRem_one_eq]; ring
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t))) (Ioi 0) :=
    (hint_a.sub hint_u).congr_fun (fun t _ ↦ (hpoint t).symm) measurableSet_Ioi
  refine ⟨?_, hint_diff⟩
  have hint_val :
      ∫ t in Ioi (0 : ℝ), (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t)) =
        (binetMu a - 1 / (12 * a)) - (binetMu (a - b) - 1 / (12 * (a - b))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpoint t,
      integral_sub hint_a hint_u, ← hbinet_a, ← hbinet_u]
  rw [hint_val, gammaFallLog_eq_mul_log_add_log_Gamma_sub ha hba.le, hgu, hga,
    log_Gamma_eq_binetMu hu, log_Gamma_eq_binetMu ha, stirlingFallApprox_def,
    log_div hu.ne' ha.ne']
  ring

/-- Lower bound `stirlingFallApprox a b - stirlingFallError a b ≤ gammaFallLog a b`
valid for all real `0 ≤ b` and `b < a`. -/
theorem stirlingFallApprox_sub_error_le_gammaFallLog {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    stirlingFallApprox a b - stirlingFallError a b ≤ gammaFallLog a b := by
  have hu : 0 < a - b := by linarith
  have ha : 0 < a := by linarith
  obtain ⟨heq, hint_diff⟩ := stirlingFallApprox_sub_gammaFallLog_eq_integral hb hba
  have hint2_u := integrableOn_pow_mul_exp_neg_mul_Ioi_aux hu 2
  have hint2_a := integrableOn_pow_mul_exp_neg_mul_Ioi_aux ha 2
  have hle : ∫ t in Ioi (0 : ℝ),
        (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t)) ≤
      ∫ t in Ioi (0 : ℝ),
        (1 / 720 : ℝ) * (t ^ 2 * exp (-(a - b) * t) - t ^ 2 * exp (-a * t)) := by
    refine setIntegral_mono_on hint_diff ((hint2_u.sub hint2_a).const_mul _)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hexp_nn : 0 ≤ exp (-(a - b) * t) - exp (-a * t) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    calc
      (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t))
        ≤ (t ^ 2 / 720) * (exp (-(a - b) * t) - exp (-a * t)) :=
          mul_le_mul_of_nonneg_right (sub_binetKernel_bounds ht).2.le hexp_nn
      _ = (1 / 720 : ℝ) * (t ^ 2 * exp (-(a - b) * t) - t ^ 2 * exp (-a * t)) := by ring
  rw [integral_const_mul, integral_sub hint2_u hint2_a, integral_pow_mul_exp_neg_mul_Ioi_aux hu 2,
    integral_pow_mul_exp_neg_mul_Ioi_aux ha 2, Nat.factorial_two, Nat.cast_ofNat] at hle
  rw [stirlingFallError_def]
  linarith [show (1 / 720 : ℝ) * (2 / (a - b) ^ (2 + 1) - 2 / a ^ (2 + 1)) =
      (1 / 360 : ℝ) * (1 / (a - b) ^ 3 - 1 / a ^ 3) by ring]

/-- Upper bound `gammaFallLog a b ≤ stirlingFallApprox a b` valid for all real `0 ≤ b` and
`b < a`. -/
theorem gammaFallLog_le_stirlingFallApprox {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    gammaFallLog a b ≤ stirlingFallApprox a b := by
  obtain ⟨heq, _⟩ := stirlingFallApprox_sub_gammaFallLog_eq_integral hb hba
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ),
      (1 / 12 - binetKernel t) * (exp (-(a - b) * t) - exp (-a * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (sub_binetKernel_bounds ht).1.le (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith)))
  linarith

/-- Two-sided Stirling bounds on `Real.gammaFallLog a b` for all real `0 ≤ b` and `b < a`. -/
theorem gammaFallLog_bounds {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    stirlingFallApprox a b - stirlingFallError a b ≤ gammaFallLog a b ∧
      gammaFallLog a b ≤ stirlingFallApprox a b :=
  ⟨stirlingFallApprox_sub_error_le_gammaFallLog hb hba, gammaFallLog_le_stirlingFallApprox hb hba⟩

/-- Specialization of `Real.gammaFallLog_bounds` to `0 ≤ b` and `b ≤ a - 1`. -/
theorem gammaFallLog_bounds_of_le_sub_one {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a - 1) :
    stirlingFallApprox a b - stirlingFallError a b ≤ gammaFallLog a b ∧
      gammaFallLog a b ≤ stirlingFallApprox a b :=
  gammaFallLog_bounds hb (by linarith)

/-! ### Section 3: Newton Forward-Difference Series and Remainder -/

private lemma exists_iteratedDeriv_eq_zero_of_strictMono {N : ℕ} (hN : 1 ≤ N)
    {H : ℝ → ℝ} {s : Fin (N + 1) → ℝ} (hs : StrictMono s)
    (hcont : ∀ j < N, ∀ z ∈ Icc (s 0) (s (Fin.last N)), ContinuousAt (iteratedDeriv j H) z)
    (hzero : ∀ i, H (s i) = 0) :
    ∃ ξ ∈ Ioo (s 0) (s (Fin.last N)), iteratedDeriv N H ξ = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN; clear hN
  induction d generalizing H with
  | zero =>
    have hc : ContinuousOn H (Icc (s 0) (s 1)) := fun z hz ↦ by
      simpa [iteratedDeriv_zero] using (hcont 0 (by omega) z hz).continuousWithinAt
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero (hs (by decide : (0 : Fin 2) < 1)) hc
      (by rw [hzero 0, hzero 1])
    exact ⟨ξ, hξ, by rwa [iteratedDeriv_one]⟩
  | succ d ih =>
    have hstep (i : Fin (d + 2)) : ∃ u ∈ Ioo (s i.castSucc) (s i.succ), deriv H u = 0 := by
      have hsub : Icc (s i.castSucc) (s i.succ) ⊆ Icc (s 0) (s (Fin.last (d + 2))) :=
        Icc_subset_Icc (hs.monotone (Fin.zero_le _)) (hs.monotone (Fin.le_last _))
      have hc : ContinuousOn H (Icc (s i.castSucc) (s i.succ)) := fun z hz ↦ by
        simpa [iteratedDeriv_zero] using (hcont 0 (by omega) z (hsub hz)).continuousWithinAt
      exact exists_deriv_eq_zero (hs i.castSucc_lt_succ) hc (by rw [hzero i.castSucc, hzero i.succ])
    choose s' hs'_mem hs'_zero using hstep
    have hs'_mono : StrictMono s' := fun i j hij ↦
      ((hs'_mem i).2.trans_le (hs.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hs'_mem j).1
    have hsub' : Icc (s' 0) (s' (Fin.last (d + 1))) ⊆ Icc (s 0) (s (Fin.last (d + 2))) :=
      Icc_subset_Icc (hs'_mem 0).1.le ((hs'_mem (Fin.last (d + 1))).2.le.trans
        (hs.monotone (Fin.le_last _)))
    obtain ⟨ξ, hξ, hd⟩ := ih hs'_mono (fun j hj z hz ↦ by
      rw [← iteratedDeriv_succ']; exact hcont (j + 1) (by omega) z (hsub' hz)) hs'_zero
    exact ⟨ξ, ⟨(hs'_mem 0).1.trans hξ.1, hξ.2.trans ((hs'_mem (Fin.last (d + 1))).2.trans_le
      (hs.monotone (Fin.le_last _)))⟩, by rwa [iteratedDeriv_succ']⟩

private lemma contDiff_eval_poly (p : ℝ[X]) (n : ℕ∞ω) : ContDiff ℝ n (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ j ∈ range (p.natDegree + 1), p.coeff j * t ^ j from
    funext p.eval_eq_sum_range]
  fun_prop

private lemma iteratedDeriv_eval_eq_zero_of_natDegree_lt {p : ℝ[X]} {d : ℕ}
    (hp : p.natDegree < d) (ξ : ℝ) : iteratedDeriv d (fun t : ℝ ↦ p.eval t) ξ = 0 := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ j ∈ range (p.natDegree + 1), p.coeff j * t ^ j from
    funext p.eval_eq_sum_range, iteratedDeriv_fun_sum fun j _ ↦ (by fun_prop)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjd : j < d := by have := Finset.mem_range.mp hj; omega
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hjd,
    Nat.cast_zero, zero_mul, mul_zero]

private lemma iteratedDeriv_monic_eval_eq_factorial {p : ℝ[X]} {d : ℕ}
    (hmonic : p.Monic) (hdeg : p.natDegree = d) (ξ : ℝ) :
    iteratedDeriv d (fun t : ℝ ↦ p.eval t) ξ = (d.factorial : ℝ) := by
  have heval : (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ j ∈ range (d + 1), p.coeff j * t ^ j := by
    ext t; rw [← hdeg, p.eval_eq_sum_range]
  rw [heval, iteratedDeriv_fun_sum fun j _ ↦ (by fun_prop), Finset.sum_range_succ,
    Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
  · have hlead : p.coeff d = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
    simp only [hlead, one_mul, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero,
      mul_one]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hj), Nat.cast_zero, zero_mul,
      mul_zero]

private lemma gregory_newton_descFactorial (f : ℝ → ℝ) (k j : ℕ) (m : ℝ) (hjk : j ≤ k) :
    f (m + j) = ∑ r ∈ range (k + 1),
      Δ_[1]^[r] f m / (r.factorial : ℝ) * (j.descFactorial r : ℝ) := by
  have hgn := shift_eq_sum_fwdDiff_iter (1 : ℝ) f j m
  rw [nsmul_one] at hgn; rw [hgn]
  have hsplit : ∑ r ∈ range (k + 1), Δ_[1]^[r] f m / (r.factorial : ℝ) * (j.descFactorial r : ℝ) =
      ∑ r ∈ range (j + 1), Δ_[1]^[r] f m / (r.factorial : ℝ) * (j.descFactorial r : ℝ) := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
    have hjr : j < r := by simp only [Finset.mem_range, not_lt] at hr; omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjr, Nat.cast_zero, mul_zero]
  rw [hsplit]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  push_cast; field_simp [hfac]

/-- **Newton forward-difference expansion with open-interval Lagrange remainder**: for integers
`m < y` and `m ≤ x ≤ y`, if `f` is `C^{k+1}` at every point of `[m, y]`, there exists
`ξ ∈ (m, y)` such that `f x` equals the `k`-th Newton forward-difference polynomial at `m` plus the
Lagrange remainder `f^{(k+1)}(ξ) / (k + 1)! * (x - m)_{k + 1}`. -/
theorem exists_mem_Ioo_newton_fwdDiff_remainder {f : ℝ → ℝ} {k : ℕ} {m y x : ℤ}
    (hmy : m < y) (hmx : m ≤ x) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc (m : ℝ) y, ContDiffAt ℝ (k + 1) f z) :
    ∃ ξ ∈ Set.Ioo (m : ℝ) y,
      f x = (∑ r ∈ Finset.range (k + 1),
          Δ_[1]^[r] f m / (r.factorial : ℝ) * ((x - m).toNat.descFactorial r : ℝ)) +
        iteratedDeriv (k + 1) f ξ / ((k + 1).factorial : ℝ) *
          ((x - m).toNat.descFactorial (k + 1) : ℝ) := by
  let n : ℕ := (x - m).toNat
  have hxn : (x : ℝ) = (m : ℝ) + n := by
    have h1 : (m : ℤ) + n = x := by dsimp [n]; omega
    exact_mod_cast h1.symm
  have hmy_r : (m : ℝ) < y := by exact_mod_cast hmy
  by_cases hnk : n < k + 1
  · refine ⟨((m : ℝ) + y) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hxn, gregory_newton_descFactorial f k n m (by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr hnk, Nat.cast_zero, mul_zero, add_zero]
  · have hkn : k + 1 ≤ n := le_of_not_gt hnk
    have hxy_r : (x : ℝ) ≤ y := by exact_mod_cast hxy
    let q : ℕ → ℝ[X] := fun r ↦ (descPochhammer ℝ r).comp (X - C (m : ℝ))
    have hq_eval_nat (r j : ℕ) : (q r).eval ((m : ℝ) + j) = (j.descFactorial r : ℝ) := by
      simp [q, eval_comp, add_sub_cancel_left, descPochhammer_eval_eq_descFactorial]
    have hq_monic (r : ℕ) : (q r).Monic :=
      (TauCeti.monic_descPochhammer r).comp (monic_X_sub_C (m : ℝ))
        (by rw [natDegree_X_sub_C]; exact one_ne_zero)
    have hq_deg (r : ℕ) : (q r).natDegree = r := by
      rw [natDegree_comp, TauCeti.descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
    let P_poly : ℝ[X] := ∑ r ∈ range (k + 1), C (Δ_[1]^[r] f m / (r.factorial : ℝ)) * q r
    let W_poly : ℝ[X] := q (k + 1)
    have hWn_pos : (0 : ℝ) < (n.descFactorial (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
    have hWx : W_poly.eval (x : ℝ) = (n.descFactorial (k + 1) : ℝ) := by
      rw [hxn]; exact hq_eval_nat (k + 1) n
    let c : ℝ := (f x - P_poly.eval (x : ℝ)) / W_poly.eval (x : ℝ)
    let Q_poly : ℝ[X] := P_poly + C c * W_poly
    let G : ℝ → ℝ := fun t ↦ f t - Q_poly.eval t
    let s : Fin (k + 2) → ℝ := fun i ↦ if (i : ℕ) < k + 1 then (m : ℝ) + (i : ℕ) else x
    have hs0 : s 0 = m := by simp [s]
    have hslast : s (Fin.last (k + 1)) = x := by simp [s]
    have hs_mono : StrictMono s := by
      intro i j hij; have hij_nat : (i : ℕ) < (j : ℕ) := hij; dsimp only [s]
      split_ifs with hi hj hj
      · linarith [show ((i : ℕ) : ℝ) < (j : ℕ) by exact_mod_cast hij_nat]
      · rw [hxn]; linarith [show ((i : ℕ) : ℝ) < n by exact_mod_cast lt_of_lt_of_le hi hkn]
      · omega
      · omega
    have hG_zero (i : Fin (k + 2)) : G (s i) = 0 := by
      dsimp only [s]; split_ifs with hi
      · have hPj : P_poly.eval ((m : ℝ) + (i : ℕ)) = f ((m : ℝ) + (i : ℕ)) := by
          simp only [P_poly, eval_finsetSum, eval_mul, eval_C, hq_eval_nat]
          exact (gregory_newton_descFactorial f k i m (Nat.le_of_lt_succ hi)).symm
        have hWi : W_poly.eval ((m : ℝ) + (i : ℕ)) = 0 := by
          rw [show W_poly = q (k + 1) from rfl, hq_eval_nat,
            Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero]
        simp [G, Q_poly, hPj, hWi]
      · have hW_ne : W_poly.eval (x : ℝ) ≠ 0 := by rw [hWx]; exact hWn_pos.ne'
        simp only [G, Q_poly, eval_add, eval_mul, eval_C, c]; field_simp [hW_ne]; ring
    have hQ_cd : ContDiff ℝ (k + 1) (fun t : ℝ ↦ Q_poly.eval t) := contDiff_eval_poly Q_poly (k + 1)
    have hG_cont : ∀ j < k + 1, ∀ z ∈ Icc (s 0) (s (Fin.last (k + 1))),
        ContinuousAt (iteratedDeriv j G) z := by
      rw [hs0, hslast]; intro j hj z hz
      have hG_cd : ContDiffAt ℝ (k + 1) G z :=
        (hf z ⟨hz.1, hz.2.trans hxy_r⟩).sub hQ_cd.contDiffAt
      have hdiff : DifferentiableAt ℝ (iteratedDeriv j G) z := by
        simpa only [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
          (contDiffWithinAt_univ.mpr hG_cd).differentiableWithinAt_iteratedDerivWithin
            (by exact_mod_cast hj) (by simp [uniqueDiffOn_univ])
      exact hdiff.continuousAt
    obtain ⟨ξ, hξ, hdG⟩ :=
      exists_iteratedDeriv_eq_zero_of_strictMono (by omega : 1 ≤ k + 1) hs_mono hG_cont hG_zero
    rw [hs0, hslast] at hξ
    have hdeg_P : P_poly.natDegree < k + 1 := by
      refine (natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨by omega, fun r hr ↦
        (natDegree_C_mul_le _ _).trans_lt (by rw [hq_deg]; exact Finset.mem_range.mp hr)⟩
    have hiter_Q : iteratedDeriv (k + 1) (fun t : ℝ ↦ Q_poly.eval t) ξ =
        c * ((k + 1).factorial : ℝ) := by
      have hQ_eq : (fun t : ℝ ↦ Q_poly.eval t) =
          (fun t : ℝ ↦ P_poly.eval t) + fun t : ℝ ↦ c * W_poly.eval t := by ext t; simp [Q_poly]
      have hP_cd : ContDiffAt ℝ (k + 1) (fun t ↦ P_poly.eval t) ξ :=
        (contDiff_eval_poly P_poly (k + 1)).contDiffAt
      have hW_cd : ContDiffAt ℝ (k + 1) (fun t ↦ W_poly.eval t) ξ :=
        (contDiff_eval_poly W_poly (k + 1)).contDiffAt
      rw [hQ_eq, iteratedDeriv_add hP_cd (contDiff_const.contDiffAt.mul hW_cd),
        iteratedDeriv_eval_eq_zero_of_natDegree_lt hdeg_P ξ, zero_add,
        iteratedDeriv_const_mul_field,
        iteratedDeriv_monic_eval_eq_factorial (hq_monic (k + 1)) (hq_deg (k + 1)) ξ]
    have hdG_split : iteratedDeriv (k + 1) G ξ =
        iteratedDeriv (k + 1) f ξ - iteratedDeriv (k + 1) (fun t : ℝ ↦ Q_poly.eval t) ξ :=
      iteratedDeriv_sub (hf ξ ⟨hξ.1.le, hξ.2.le.trans hxy_r⟩) hQ_cd.contDiffAt
    rw [hdG_split, hiter_Q] at hdG
    have hc_eq : c = iteratedDeriv (k + 1) f ξ / ((k + 1).factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero)]; linarith
    have hPx : P_poly.eval (x : ℝ) = ∑ r ∈ range (k + 1),
        Δ_[1]^[r] f m / (r.factorial : ℝ) * (n.descFactorial r : ℝ) := by
      rw [hxn]; simp [P_poly, eval_finsetSum, eval_mul, eval_C, hq_eval_nat]
    have hW_ne : W_poly.eval (x : ℝ) ≠ 0 := by rw [hWx]; exact hWn_pos.ne'
    have hfx : f x = P_poly.eval (x : ℝ) + c * W_poly.eval (x : ℝ) := by
      dsimp [c]; field_simp [hW_ne]; ring
    exact ⟨ξ, ⟨hξ.1, hξ.2.trans_le hxy_r⟩, by rw [hfx, hPx, hc_eq, hWx]⟩

/-- **Newton forward-difference expansion with closed-interval Lagrange remainder**: holds for all
integers `m ≤ x ≤ y` without requiring `m < y`. -/
theorem exists_mem_Icc_newton_fwdDiff_remainder {f : ℝ → ℝ} {k : ℕ} {m y x : ℤ}
    (hmx : m ≤ x) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc (m : ℝ) y, ContDiffAt ℝ (k + 1) f z) :
    ∃ ξ ∈ Set.Icc (m : ℝ) y,
      f x = (∑ r ∈ Finset.range (k + 1),
          Δ_[1]^[r] f m / (r.factorial : ℝ) * ((x - m).toNat.descFactorial r : ℝ)) +
        iteratedDeriv (k + 1) f ξ / ((k + 1).factorial : ℝ) *
          ((x - m).toNat.descFactorial (k + 1) : ℝ) := by
  rcases (hmx.trans hxy).lt_or_eq with hmy | hmy
  · obtain ⟨ξ, hξ, heq⟩ := exists_mem_Ioo_newton_fwdDiff_remainder hmy hmx hxy hf
    exact ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, heq⟩
  · have hxm : x = m := by omega
    rw [← hmy, hxm]; refine ⟨m, ⟨le_rfl, le_rfl⟩, ?_⟩
    simp only [sub_self, Int.toNat_zero, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero,
      add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0; simp
    · simp

/-- **Newton forward-difference upper bound** for functions with nonpositive `(k + 1)`-st
derivative on `[m, y]`, valid for all integers `m ≤ x ≤ y` (including `m = y` and `m ≤ 0`). -/
theorem le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos {f : ℝ → ℝ} {k : ℕ} {m y x : ℤ}
    (hmx : m ≤ x) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc (m : ℝ) y, ContDiffAt ℝ (k + 1) f z)
    (hderiv : ∀ z ∈ Set.Icc (m : ℝ) y, iteratedDeriv (k + 1) f z ≤ 0) :
    f x ≤ ∑ r ∈ Finset.range (k + 1),
      Δ_[1]^[r] f m / (r.factorial : ℝ) * ((x - m).toNat.descFactorial r : ℝ) := by
  obtain ⟨ξ, hξ, heq⟩ := exists_mem_Icc_newton_fwdDiff_remainder hmx hxy hf
  have hrem : iteratedDeriv (k + 1) f ξ / ((k + 1).factorial : ℝ) *
      ((x - m).toNat.descFactorial (k + 1) : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (hderiv ξ hξ) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- Combined open-interval remainder and upper bound when `m < y` and `iteratedDeriv (k + 1) f < 0`
on `[m, y]`. -/
theorem newton_fwdDiff_remainder_and_le_of_iteratedDeriv_neg {f : ℝ → ℝ} {k : ℕ} {m y x : ℤ}
    (hmy : m < y) (hmx : m ≤ x) (hxy : x ≤ y)
    (hf : ∀ z ∈ Set.Icc (m : ℝ) y, ContDiffAt ℝ (k + 1) f z)
    (hderiv : ∀ z ∈ Set.Icc (m : ℝ) y, iteratedDeriv (k + 1) f z < 0) :
    (∃ ξ ∈ Set.Ioo (m : ℝ) y,
      f x = (∑ r ∈ Finset.range (k + 1),
          Δ_[1]^[r] f m / (r.factorial : ℝ) * ((x - m).toNat.descFactorial r : ℝ)) +
        iteratedDeriv (k + 1) f ξ / ((k + 1).factorial : ℝ) *
          ((x - m).toNat.descFactorial (k + 1) : ℝ)) ∧
    f x ≤ ∑ r ∈ Finset.range (k + 1),
      Δ_[1]^[r] f m / (r.factorial : ℝ) * ((x - m).toNat.descFactorial r : ℝ) :=
  ⟨exists_mem_Ioo_newton_fwdDiff_remainder hmy hmx hxy hf,
    le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos hmx hxy hf fun z hz ↦ (hderiv z hz).le⟩

/-- Counterexample at `m = y = x = 1`, `k = 1`, `f z = -z ^ 2` showing that the unguarded
open-interval claim `∃ ξ ∈ Set.Ioo (m : ℝ) y, ...` fails at `m = y` even though `0 < 1 / 2 < m`,
`f` is smooth on `ℝ`, and `iteratedDeriv (k + 1) f z = -2 < 0` on `[m, y]`. -/
theorem not_exists_mem_Ioo_newton_fwdDiff_at_eq :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < ((1 : ℤ) : ℝ) ∧ ContDiff ℝ ∞ (fun z : ℝ ↦ -z ^ 2) ∧
      (∀ z ∈ Set.Icc ((1 : ℤ) : ℝ) (1 : ℤ),
        iteratedDeriv (1 + 1) (fun u : ℝ ↦ -u ^ 2) z < 0) ∧
      ¬ ∃ ξ ∈ Set.Ioo ((1 : ℤ) : ℝ) (1 : ℤ),
        (fun u : ℝ ↦ -u ^ 2) ((1 : ℤ) : ℝ) =
          (∑ r ∈ Finset.range (1 + 1),
              Δ_[1]^[r] (fun u : ℝ ↦ -u ^ 2) ((1 : ℤ) : ℝ) / (r.factorial : ℝ) *
                (((1 : ℤ) - 1).toNat.descFactorial r : ℝ)) +
            iteratedDeriv (1 + 1) (fun u : ℝ ↦ -u ^ 2) ξ / ((1 + 1).factorial : ℝ) *
              (((1 : ℤ) - 1).toNat.descFactorial (1 + 1) : ℝ) := by
  refine ⟨by norm_num, by norm_num, by fun_prop, fun z _ ↦ ?_, fun ⟨ξ, hξ, _⟩ ↦
    lt_irrefl _ (hξ.1.trans hξ.2)⟩
  rw [iteratedDeriv_fun_neg, iteratedDeriv_pow]; norm_num

/-! ### Section 4: Guarded Small-Count Brackets, Topsøe's Inequalities, and Witnesses -/

/-- Guarded first small-count bracket `if 2 ≤ ℓ then -ℓ * (ℓ - 1) * log (ℓ / (ℓ - 1)) else 0`. -/
def smallCountBracket1 (ℓ : ℕ) : ℝ :=
  if 2 ≤ ℓ then -(ℓ : ℝ) * (ℓ - 1) * log ((ℓ : ℝ) / (ℓ - 1)) else 0

/-- Definitional unfolding of `Real.smallCountBracket1`. -/
theorem smallCountBracket1_def (ℓ : ℕ) :
    smallCountBracket1 ℓ =
      if 2 ≤ ℓ then -(ℓ : ℝ) * (ℓ - 1) * log ((ℓ : ℝ) / (ℓ - 1)) else 0 := by rfl

/-- Evaluation `smallCountBracket1 0 = 0`. -/
@[simp, grind =]
theorem smallCountBracket1_zero : smallCountBracket1 0 = 0 := by simp [smallCountBracket1_def]

/-- Evaluation `smallCountBracket1 1 = 0`. -/
@[simp, grind =]
theorem smallCountBracket1_one : smallCountBracket1 1 = 0 := by simp [smallCountBracket1_def]

/-- Evaluation `smallCountBracket1 2 = -2 * log 2`. -/
@[simp, grind =]
theorem smallCountBracket1_two : smallCountBracket1 2 = -2 * log 2 := by
  simp only [smallCountBracket1_def, show (2 : ℕ) ≤ 2 from le_rfl, ↓reduceIte]; norm_num

/-- Formula for `Real.smallCountBracket1 ℓ` when `2 ≤ ℓ`. -/
theorem smallCountBracket1_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    smallCountBracket1 ℓ = -(ℓ : ℝ) * (ℓ - 1) * log ((ℓ : ℝ) / (ℓ - 1)) := by
  simp only [smallCountBracket1_def, hℓ, ↓reduceIte]

/-- Guarded second small-count bracket
`if 3 ≤ ℓ then -ℓ * (ℓ - 1) * (ℓ - 2) * log ((ℓ - 1) ^ 2 / (ℓ * (ℓ - 2))) else 0`. -/
def smallCountBracket2 (ℓ : ℕ) : ℝ :=
  if 3 ≤ ℓ then
    -(ℓ : ℝ) * (ℓ - 1) * (ℓ - 2) * log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2)))
  else 0

/-- Definitional unfolding of `Real.smallCountBracket2`. -/
theorem smallCountBracket2_def (ℓ : ℕ) :
    smallCountBracket2 ℓ =
      if 3 ≤ ℓ then
        -(ℓ : ℝ) * (ℓ - 1) * (ℓ - 2) * log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2)))
      else 0 := by rfl

/-- Evaluation `smallCountBracket2 0 = 0`. -/
@[simp, grind =]
theorem smallCountBracket2_zero : smallCountBracket2 0 = 0 := by simp [smallCountBracket2_def]

/-- Evaluation `smallCountBracket2 1 = 0`. -/
@[simp, grind =]
theorem smallCountBracket2_one : smallCountBracket2 1 = 0 := by simp [smallCountBracket2_def]

/-- Evaluation `smallCountBracket2 2 = 0`. -/
@[simp, grind =]
theorem smallCountBracket2_two : smallCountBracket2 2 = 0 := by simp [smallCountBracket2_def]

/-- Formula for `Real.smallCountBracket2 ℓ` when `3 ≤ ℓ`. -/
theorem smallCountBracket2_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    smallCountBracket2 ℓ =
      -(ℓ : ℝ) * (ℓ - 1) * (ℓ - 2) * log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2))) := by
  simp only [smallCountBracket2_def, hℓ, ↓reduceIte]

private lemma contDiffAt_log_Gamma_of_pos {w : ℝ} (hw : 0 < w) :
    ContDiffAt ℝ ∞ (fun u : ℝ ↦ log (Gamma u)) w := by
  have hΓC : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hzr : 0 < z.re := hz
    exact (Complex.differentiableAt_Gamma z fun m hm ↦ by
      have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m])
      |>.differentiableWithinAt
  have hΓR : ContDiffAt ℝ ∞ Gamma w := by
    refine ((hΓC w (by simpa using hw)).contDiffAt.real_of_complex).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  exact hΓR.log (Gamma_pos_of_pos hw).ne'

/-- Pointwise Newton forward-difference upper bound on `-gammaFallLog ℓ s` for `3 ≤ ℓ` and
`s ≤ ℓ`. -/
theorem neg_gammaFallLog_natCast_le_of_three_le {ℓ s : ℕ} (hℓ : 3 ≤ ℓ) (hs : s ≤ ℓ) :
    -gammaFallLog ℓ s ≤
      -(s.descFactorial 2 : ℝ) / 2 * log ((ℓ : ℝ) / (ℓ - 1)) -
        (s.descFactorial 3 : ℝ) / 6 * log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2))) := by
  let f : ℝ → ℝ := fun z ↦ -log (Gamma (((ℓ : ℝ) + 1) - z))
  have hf_cd : ∀ z ∈ Icc ((0 : ℤ) : ℝ) (ℓ : ℤ), ContDiffAt ℝ 4 f z := fun z hz ↦ by
    have hpos : 0 < ((ℓ : ℝ) + 1) - z := by simp only [Int.cast_natCast] at hz; linarith [hz.2]
    have haff : ContDiffAt ℝ ∞ (fun u : ℝ ↦ ((ℓ : ℝ) + 1) - u) z := by fun_prop
    exact (((contDiffAt_log_Gamma_of_pos hpos).comp z haff).neg).of_le (by simp)
  have hf_neg : ∀ z ∈ Icc ((0 : ℤ) : ℝ) (ℓ : ℤ), iteratedDeriv 4 f z ≤ 0 := fun z hz ↦ by
    have hpos : 0 < ((ℓ : ℝ) + 1) - z := by simp only [Int.cast_natCast] at hz; linarith [hz.2]
    have hev : deriv (fun w : ℝ ↦ log (Gamma w)) =ᶠ[𝓝 (((ℓ : ℝ) + 1) - z)] digamma := by
      filter_upwards [Ioi_mem_nhds hpos] with w (hw : 0 < w)
      exact (digamma_eq_deriv_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).symm
    have hlg4 : iteratedDeriv 4 (fun w : ℝ ↦ log (Gamma w)) (((ℓ : ℝ) + 1) - z) =
        polygamma 3 (((ℓ : ℝ) + 1) - z) := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ', hev.iteratedDeriv_eq 3, polygamma_def]
    rw [iteratedDeriv_fun_neg,
      congrFun (iteratedDeriv_comp_const_sub 4 (fun w : ℝ ↦ log (Gamma w)) ((ℓ : ℝ) + 1)) z, hlg4]
    norm_num; linarith [polygamma_three_pos hpos]
  have hnewt := le_sum_fwdDiff_descFactorial_of_iteratedDeriv_nonpos (k := 3)
    (m := 0) (y := ℓ) (x := s) (by omega) (by exact_mod_cast hs) hf_cd hf_neg
  simp only [Int.cast_zero, Int.cast_natCast, sub_zero, Int.toNat_natCast] at hnewt
  have hℓ_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hℓ2 : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
  have hstep {w : ℝ} (hw : 0 < w) : -log (Gamma w) - -log (Gamma (w + 1)) = log w := by
    rw [Gamma_add_one hw.ne', log_mul hw.ne' (Gamma_pos_of_pos hw).ne']; ring
  have hf0_1 : f 1 - f 0 = log ℓ := by
    dsimp [f]; rw [show (ℓ : ℝ) + 1 - 1 = ℓ by ring, show (ℓ : ℝ) + 1 - 0 = ℓ + 1 by ring]
    exact hstep hℓ0
  have hf1_2 : f 2 - f 1 = log ((ℓ : ℝ) - 1) := by
    dsimp [f]; rw [show (ℓ : ℝ) + 1 - 2 = (ℓ : ℝ) - 1 by ring,
      show (ℓ : ℝ) + 1 - 1 = ((ℓ : ℝ) - 1) + 1 by ring]; exact hstep hℓ1
  have hf2_3 : f 3 - f 2 = log ((ℓ : ℝ) - 2) := by
    dsimp [f]; rw [show (ℓ : ℝ) + 1 - 3 = (ℓ : ℝ) - 2 by ring,
      show (ℓ : ℝ) + 1 - 2 = ((ℓ : ℝ) - 2) + 1 by ring]; exact hstep hℓ2
  have hd_0 : Δ_[1]^[0] f 0 = f 0 := rfl
  have hd_1 : Δ_[1]^[1] f 0 = log ℓ := by simp [fwdDiff, hf0_1]
  have hd_2 : Δ_[1]^[2] f 0 = -log ((ℓ : ℝ) / (ℓ - 1)) := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num; linarith [hf0_1, hf1_2, log_div hℓ0.ne' hℓ1.ne']
  have hd_3 : Δ_[1]^[3] f 0 = -log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2))) := by
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
    have hlog3 : log (((ℓ - 1 : ℝ) ^ 2) / ((ℓ : ℝ) * (ℓ - 2))) =
        2 * log ((ℓ : ℝ) - 1) - (log ℓ + log ((ℓ : ℝ) - 2)) := by
      rw [log_div (pow_pos hℓ1 2).ne' (mul_pos hℓ0 hℓ2).ne', log_pow, log_mul hℓ0.ne' hℓ2.ne']
      push_cast; ring
    linarith [hf0_1, hf1_2, hf2_3, hlog3]
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hd_0, hd_1, hd_2,
    hd_3, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, hf3, Nat.descFactorial_zero,
    Nat.descFactorial_one, Nat.cast_one, Nat.cast_ofNat, div_one, mul_one] at hnewt
  have hU : -gammaFallLog ℓ s = f s - f 0 - (s : ℝ) * log ℓ := by
    rw [gammaFallLog_eq_mul_log_add_log_Gamma_sub hℓ0 (by exact_mod_cast hs)]
    dsimp [f]; rw [show (ℓ : ℝ) - s + 1 = (ℓ : ℝ) + 1 - s by ring, sub_zero]; ring
  rw [hU]; simp only [neg_div] at hnewt ⊢; linarith

/-- Topsøe's rational lower bound `2 * x / (2 + x) ≤ log (1 + x)` for `0 ≤ x`. -/
theorem two_mul_div_two_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ log (1 + x) := by
  let g : ℝ → ℝ := fun u ↦ log (1 + u) - 2 * u / (2 + u)
  have hd {u : ℝ} (hu : 0 ≤ u) : HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := by
    have h1 : 0 < 1 + u := by linarith
    have h2 : 0 < 2 + u := by linarith
    have hlg : HasDerivAt (fun t : ℝ ↦ log (1 + t)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1.ne'
    have hrat : HasDerivAt (fun t : ℝ ↦ 2 * t / (2 + t))
        ((2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2) u :=
      (((hasDerivAt_id u).const_mul 2).congr_deriv (by ring)).div
        ((hasDerivAt_id u).const_add 2) h2.ne'
    exact (hlg.sub hrat).congr_deriv (by field_simp [h1.ne', h2.ne']; ring)
  have h0 := nonneg_on_Ici_of_deriv hd (by simp [g]) (fun u hu ↦ by
    have : 0 < 1 + u := by linarith
    have : 0 < 2 + u := by linarith
    positivity) hx
  dsimp [g] at h0; linarith

/-- Topsøe's rational upper bound `log (1 + x) ≤ x * (2 + x) / (2 * (1 + x))` for `0 ≤ x`. -/
theorem log_one_add_le_mul_two_add_div {x : ℝ} (hx : 0 ≤ x) :
    log (1 + x) ≤ x * (2 + x) / (2 * (1 + x)) := by
  let h : ℝ → ℝ := fun u ↦ u * (2 + u) / (2 * (1 + u)) - log (1 + u)
  have hd {u : ℝ} (hu : 0 ≤ u) : HasDerivAt h (u ^ 2 / (2 * (1 + u) ^ 2)) u := by
    have h1 : 0 < 1 + u := by linarith
    have hnum : HasDerivAt (fun t : ℝ ↦ t * (2 + t)) (2 + 2 * u) u :=
      (((hasDerivAt_id u).mul ((hasDerivAt_id u).const_add 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [id]; ring)
    have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 u :=
      (((hasDerivAt_id u).const_add 1).const_mul 2).congr_deriv (by ring)
    have hlg : HasDerivAt (fun t : ℝ ↦ log (1 + t)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1.ne'
    exact ((hnum.div hden (by positivity)).sub hlg).congr_deriv (by field_simp [h1.ne']; ring)
  have h0 := nonneg_on_Ici_of_deriv hd (by simp [h]) (fun u hu ↦ by
    have : 0 < 1 + u := by linarith
    positivity) hx
  dsimp [h] at h0; linarith

/-- Lower bound `0 ≤ smallCountBracket1 ℓ + ℓ - 1 / 2` for `2 ≤ ℓ`. -/
theorem smallCountBracket1_add_sub_half_nonneg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 ≤ smallCountBracket1 ℓ + ℓ - 1 / 2 := by
  have hℓ_r : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
  have htop := log_one_add_le_mul_two_add_div (x := 1 / ((ℓ : ℝ) - 1)) (by positivity)
  rw [show 1 + 1 / ((ℓ : ℝ) - 1) = (ℓ : ℝ) / ((ℓ : ℝ) - 1) by field_simp [hm1.ne']; ring] at htop
  rw [smallCountBracket1_of_two_le hℓ]
  have hmul := mul_le_mul_of_nonpos_left htop (show -(ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ 0 by nlinarith)
  have hrhs : -(ℓ : ℝ) * ((ℓ : ℝ) - 1) *
      (1 / ((ℓ : ℝ) - 1) * (2 + 1 / ((ℓ : ℝ) - 1)) / (2 * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)))) =
      -(ℓ : ℝ) + 1 / 2 := by field_simp [hm1.ne', (by positivity : (ℓ : ℝ) ≠ 0)]; ring
  linarith

/-- Upper bound `smallCountBracket1 ℓ + ℓ - 1 / 2 ≤ 1 / (2 * (2 * ℓ - 1))` for `2 ≤ ℓ`. -/
theorem smallCountBracket1_add_sub_half_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    smallCountBracket1 ℓ + ℓ - 1 / 2 ≤ 1 / (2 * (2 * (ℓ : ℝ) - 1)) := by
  have hℓ_r : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
  have h2m1 : 0 < 2 * (ℓ : ℝ) - 1 := by linarith
  have htop := two_mul_div_two_add_le_log_one_add (x := 1 / ((ℓ : ℝ) - 1)) (by positivity)
  have harg : 1 + 1 / ((ℓ : ℝ) - 1) = (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by field_simp [hm1.ne']; ring
  have hrat : 2 * (1 / ((ℓ : ℝ) - 1)) / (2 + 1 / ((ℓ : ℝ) - 1)) = 2 / (2 * (ℓ : ℝ) - 1) := by
    rw [div_eq_div_iff (by positivity) h2m1.ne']
    linear_combination 4 * one_div_mul_cancel hm1.ne'
  rw [harg, hrat] at htop; rw [smallCountBracket1_of_two_le hℓ]
  have hmul := mul_le_mul_of_nonpos_left htop (show -(ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ 0 by nlinarith)
  have hrhs : -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * (2 / (2 * (ℓ : ℝ) - 1)) + (ℓ : ℝ) - 1 / 2 =
      1 / (2 * (2 * (ℓ : ℝ) - 1)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -2 * (ℓ : ℝ) * ((ℓ : ℝ) - 1) * div_mul_cancel₀ 2 h2m1.ne'
  linarith

/-- Combined rational bounds on `Real.smallCountBracket1 ℓ` for `2 ≤ ℓ`. -/
theorem smallCountBracket1_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 ≤ smallCountBracket1 ℓ + ℓ - 1 / 2 ∧
      smallCountBracket1 ℓ + ℓ - 1 / 2 ≤ 1 / (2 * (2 * (ℓ : ℝ) - 1)) :=
  ⟨smallCountBracket1_add_sub_half_nonneg hℓ, smallCountBracket1_add_sub_half_le hℓ⟩

/-- Positive rational lower bound `1 / (2 * (ℓ - 1)) ≤ smallCountBracket2 ℓ + ℓ - 1` for `3 ≤ ℓ`.
-/
theorem inv_two_mul_sub_one_le_smallCountBracket2_add {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    1 / (2 * ((ℓ : ℝ) - 1)) ≤ smallCountBracket2 ℓ + ℓ - 1 := by
  have hℓ_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
  have hm2 : 0 < (ℓ : ℝ) - 2 := by linarith
  have hprod : 0 < (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by positivity
  have htop := log_one_add_le_mul_two_add_div (x := 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) (by positivity)
  rw [show 1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) = ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) by
    field_simp [hprod.ne']; ring] at htop
  rw [smallCountBracket2_of_three_le hℓ]
  have hmul := mul_le_mul_of_nonpos_left htop
    (show -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) ≤ 0 by nlinarith)
  have hrhs : -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) *
      (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) * (2 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) /
        (2 * (((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))))) + (ℓ : ℝ) - 1 =
      1 / (2 * ((ℓ : ℝ) - 1)) := by field_simp [hprod.ne', hm1.ne', (pow_pos hm1 2).ne']; ring
  linarith

/-- Nonnegativity `0 ≤ smallCountBracket2 ℓ + ℓ - 1` for `3 ≤ ℓ`. -/
theorem smallCountBracket2_add_sub_one_nonneg {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    0 ≤ smallCountBracket2 ℓ + ℓ - 1 := by
  have hℓ_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
  exact (by positivity : (0 : ℝ) ≤ 1 / (2 * ((ℓ : ℝ) - 1))).trans
    (inv_two_mul_sub_one_le_smallCountBracket2_add hℓ)

/-- Rational upper bound
`smallCountBracket2 ℓ + ℓ - 1 ≤ (ℓ - 1) / (2 * ℓ ^ 2 - 4 * ℓ + 1)` for `3 ≤ ℓ`. -/
theorem smallCountBracket2_add_sub_one_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    smallCountBracket2 ℓ + ℓ - 1 ≤ ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1) := by
  have hℓ_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm2 : 0 < (ℓ : ℝ) - 2 := by linarith
  have hprod : 0 < (ℓ : ℝ) * ((ℓ : ℝ) - 2) := by positivity
  have hden : 0 < 2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1 := by nlinarith
  have htop := two_mul_div_two_add_le_log_one_add
    (x := 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) (by positivity)
  have harg : 1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) =
      ((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by field_simp [hprod.ne']; ring
  have hrat : 2 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) / (2 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) =
      2 / (2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1) := by
    rw [div_eq_div_iff (by positivity) hden.ne']
    linear_combination 4 * one_div_mul_cancel hprod.ne'
  rw [harg, hrat] at htop; rw [smallCountBracket2_of_three_le hℓ]
  have hmul := mul_le_mul_of_nonpos_left htop
    (show -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) ≤ 0 by nlinarith)
  have hrhs : -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) *
      (2 / (2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1)) + (ℓ : ℝ) - 1 =
      ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1) := by
    rw [eq_div_iff hden.ne']
    linear_combination -(ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) * div_mul_cancel₀ 2 hden.ne'
  linarith

/-- Full rational bracket chain for `Real.smallCountBracket2 ℓ` when `3 ≤ ℓ`. -/
theorem smallCountBracket2_bounds {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    0 ≤ 1 / (2 * ((ℓ : ℝ) - 1)) ∧
      1 / (2 * ((ℓ : ℝ) - 1)) ≤ smallCountBracket2 ℓ + ℓ - 1 ∧
      smallCountBracket2 ℓ + ℓ - 1 ≤
        ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) ^ 2 - 4 * (ℓ : ℝ) + 1) := by
  have hℓ_r : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm1 : 0 < (ℓ : ℝ) - 1 := by linarith
  exact ⟨by positivity, inv_two_mul_sub_one_le_smallCountBracket2_add hℓ,
    smallCountBracket2_add_sub_one_le hℓ⟩

/-! ### Section 5: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Active non-vacuity witness at `(a, b) = (3, 2)` (`0 ≤ b ≤ a - 1`): `gammaFallLog 3 2` is
strictly positive (`log (3 / 2)`) and satisfies both Stirling bounds with a strictly positive error
term `stirlingFallError 3 2`. -/
theorem gammaFallLog_three_one_strict_bounds :
    0 < gammaFallLog 3 2 ∧ 0 < stirlingFallError 3 2 ∧
      stirlingFallApprox 3 2 - stirlingFallError 3 2 ≤ gammaFallLog 3 2 ∧
      gammaFallLog 3 2 ≤ stirlingFallApprox 3 2 := by
  have hval : gammaFallLog 3 2 = log (3 / 2 : ℝ) := by
    have h := gammaFallLog_natCast_eq_log_descFactorial (a := 3) (b := 2) (by omega) (by omega)
    have hd : (3 : ℕ).descFactorial 2 = 6 := by decide
    norm_num [hd] at h ⊢; exact h
  obtain ⟨hlow, hup⟩ := gammaFallLog_bounds_of_le_sub_one (a := 3) (b := 2) (by norm_num)
    (by norm_num)
  exact ⟨by rw [hval]; exact log_pos (by norm_num), by rw [stirlingFallError_def]; norm_num, hlow,
    hup⟩

/-- Hypothesis-sharpness witness for `Real.log_one_add_le_mul_two_add_div`: at `x = -1 / 2 < 0`
(where `1 + x = 1 / 2 > 0` avoids any totalized logarithm value), Topsøe's upper bound fails. -/
theorem not_log_one_add_le_mul_two_add_div_neg_half :
    0 < (1 : ℝ) + (-1 / 2) ∧
      ¬ log (1 + (-1 / 2 : ℝ)) ≤
        (-1 / 2 : ℝ) * (2 + (-1 / 2 : ℝ)) / (2 * (1 + (-1 / 2 : ℝ))) := by
  refine ⟨by norm_num, ?_⟩
  have hsum := sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 5
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, hf3, hf4] at hsum
  norm_num at hsum
  have hexp3 : (2 : ℝ) ^ 4 < exp (3 / 4) ^ 4 := by rw [← exp_nat_mul]; norm_num; linarith
  have hlt2 : (2 : ℝ) < exp (3 / 4) := by
    by_contra hge; push Not at hge
    have hp : exp (3 / 4) ^ 4 ≤ (2 : ℝ) ^ 4 := by gcongr
    linarith
  have hlog : log 2 < 3 / 4 := (log_lt_iff_lt_exp (by norm_num)).mpr hlt2
  rw [show (1 : ℝ) + (-1 / 2) = (2 : ℝ)⁻¹ by norm_num, log_inv,
    show (-1 / 2 : ℝ) * (2 + (-1 / 2 : ℝ)) / (2 * (2 : ℝ)⁻¹) = -3 / 4 by norm_num]
  linarith

/-- Non-tautology sign witnesses for `Real.smallCountBracket1` and `Real.smallCountBracket2`:
both vanish below their combinatorial thresholds (`ℓ = 1` and `ℓ = 2` respectively) and are
strictly negative at and above their thresholds (`ℓ = 2` and `ℓ = 3`). -/
theorem smallCountBracket_sign_witnesses :
    smallCountBracket1 1 = 0 ∧ smallCountBracket1 2 < 0 ∧
      smallCountBracket2 2 = 0 ∧ smallCountBracket2 3 < 0 := by
  refine ⟨smallCountBracket1_one, ?_, smallCountBracket2_two, ?_⟩
  · rw [smallCountBracket1_two]; linarith [log_pos (by norm_num : (1 : ℝ) < 2)]
  · have h3 := smallCountBracket2_add_sub_one_le (ℓ := 3) le_rfl; norm_num at h3; linarith

end Papers.arxiv_2404_06632
