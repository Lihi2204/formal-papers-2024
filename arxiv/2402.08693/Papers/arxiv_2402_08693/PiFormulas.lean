module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.BetaAcceleration

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-!
# Infinite Series for $\pi$ via Beta Integral Acceleration

This module formalizes Section 2.1 ("Deriving Formulas for Pi") of
`main.tex` (equations (2.7), (2.8), (1.1), (2.9), repaired (2.10),
(2.11), (2.12), and (2.13)).

## Main declarations

- `arcsin_integral` and `arcsin_hypergeometric_integral`: equation (2.7), expressing
  ${}_2 F_1(1, 1/2; 3/2; w^2/(w^2-1))$ and its Euler integral in terms of $\arcsin(w)$.
- `integral_pi_324_seed`: equation (2.8), the seed integral for the 324-rate $\pi$ formula.
- `pi_eq_tsum_324`: equation (1.1), the 324-rate series for $\pi$.
- `eq_2_10_counterexample`, `rational_identity_arcsin_accel_repaired`, and
  `arcsin_accelerated_series`: counterexample and repair for equation (2.10), together with the
  generalized accelerated arcsine series in equation (2.9).
- `integral_pi_five_digits_seed` and `pi_eq_tsum_five_digits`: equations (2.11) and (2.12), the
  five-digit-per-term series for $\pi$.
- `pi_mul_pow_two_sqrt_three_eq_tsum`: equation (2.13), the central-binomial series for
  $2^{10}\sqrt{3}\,\pi$.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): equations (2.7),
  (2.8), (1.1), (2.9), (2.10), (2.11), (2.12), and (2.13).

## Formalization Notes

In equation (2.10) (`main.tex`, line 231), the printed rational
identity contains sign and degree misprints (failing, for instance, at $w = 1/2, x = 0$, where the
printed left-hand side equals $1/4$ while the printed right-hand side equals $-1/4$). See
`eq_2_10_counterexample`, `rational_identity_arcsin_accel_repaired`, and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Polynomial Set
open scoped Topology Nat

/-! ### Arcsine Hypergeometric Integral (Equation 2.7) -/

private lemma sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  have h := mul_self_lt_mul_self (abs_nonneg x) hx
  rw [← sq, sq_abs, mul_one] at h
  exact h

private lemma abs_lt_one_of_sq_lt_one {x : ℝ} (hx : x ^ 2 < 1) : |x| < 1 := by
  have habs : |x| ^ 2 < 1 := by simpa [sq_abs] using hx
  nlinarith [abs_nonneg x]

private lemma arcsin_sqrt_ratio_hasDerivAt {w x : ℝ}
    (hw0 : w ≠ 0) (hw1 : |w| < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ ↦
        (Real.arcsin (w * Real.sqrt y / Real.sqrt (1 - w ^ 2 + w ^ 2 * y)) / w) *
          Real.sqrt (1 - w ^ 2))
      ((1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)))) x := by
  have hx0 : 0 < x := hx.1
  have hw2_lt : w ^ 2 < 1 := sq_lt_one_of_abs_lt_one hw1
  have h1w2_pos : 0 < 1 - w ^ 2 := sub_pos.mpr hw2_lt
  have hw2_sub_ne : w ^ 2 - 1 ≠ 0 := by linarith
  have hD_pos : 0 < 1 - w ^ 2 + w ^ 2 * x := by
    have : 0 ≤ w ^ 2 * x := mul_nonneg (sq_nonneg w) hx0.le
    linarith
  have hsqrtD_pos : 0 < Real.sqrt (1 - w ^ 2 + w ^ 2 * x) := Real.sqrt_pos.mpr hD_pos
  have hsqrt_x : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
    Real.hasDerivAt_sqrt hx0.ne'
  have hD : HasDerivAt (fun y : ℝ ↦ 1 - w ^ 2 + w ^ 2 * y) (w ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (w ^ 2)).const_add (1 - w ^ 2)
  have hsqrt_D : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - w ^ 2 + w ^ 2 * y))
      (w ^ 2 / (2 * Real.sqrt (1 - w ^ 2 + w ^ 2 * x))) x := by
    refine ((Real.hasDerivAt_sqrt hD_pos.ne').comp x hD).congr_deriv ?_
    ring
  have hu : HasDerivAt (fun y : ℝ ↦ w * Real.sqrt y / Real.sqrt (1 - w ^ 2 + w ^ 2 * y))
      ((w * (1 / (2 * Real.sqrt x)) * Real.sqrt (1 - w ^ 2 + w ^ 2 * x) -
          w * Real.sqrt x * (w ^ 2 / (2 * Real.sqrt (1 - w ^ 2 + w ^ 2 * x)))) /
        (Real.sqrt (1 - w ^ 2 + w ^ 2 * x)) ^ 2) x :=
    (hsqrt_x.const_mul w).div hsqrt_D hsqrtD_pos.ne'
  set u := w * Real.sqrt x / Real.sqrt (1 - w ^ 2 + w ^ 2 * x)
  have hu_sq : 1 - u ^ 2 = (1 - w ^ 2) / (1 - w ^ 2 + w ^ 2 * x) := by
    simp only [u, div_pow, mul_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hD_pos.le]
    field_simp [hD_pos.ne']
    ring
  have hu_sq_lt : u ^ 2 < 1 := by
    have hpos : 0 < 1 - u ^ 2 := by rw [hu_sq]; positivity
    linarith
  have hu_abs : |u| < 1 := abs_lt_one_of_sq_lt_one hu_sq_lt
  have hu_ne_neg1 : u ≠ -1 := by
    intro h; rw [h, abs_neg, abs_one] at hu_abs; linarith
  have hu_ne_one : u ≠ 1 := by
    intro h; rw [h, abs_one] at hu_abs; linarith
  have harcsin := (Real.hasDerivAt_arcsin hu_ne_neg1 hu_ne_one).comp x hu
  have hfinal := (harcsin.div_const w).mul_const (Real.sqrt (1 - w ^ 2))
  refine hfinal.congr_deriv ?_
  have hsqrt_1u2 : Real.sqrt (1 - u ^ 2) =
      Real.sqrt (1 - w ^ 2) / Real.sqrt (1 - w ^ 2 + w ^ 2 * x) := by
    rw [hu_sq, Real.sqrt_div h1w2_pos.le]
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt1w2_pos : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr h1w2_pos
  have hrpow_half : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx0.le]
  have hden_eq : 1 - x * w ^ 2 / (w ^ 2 - 1) =
      (1 - w ^ 2 + w ^ 2 * x) / (1 - w ^ 2) := by
    field_simp [hw2_sub_ne, h1w2_pos.ne']
    ring
  rw [hsqrt_1u2, hrpow_half, hden_eq]
  have hsqD : Real.sqrt (1 - w ^ 2 + w ^ 2 * x) ^ 2 = 1 - w ^ 2 + w ^ 2 * x :=
    Real.sq_sqrt hD_pos.le
  field_simp [hw0, hsqrtx_pos.ne', hsqrtD_pos.ne', hsqrt1w2_pos.ne', hD_pos.ne', h1w2_pos.ne']
  rw [hsqD, Real.sq_sqrt hx0.le]
  ring

/-- Integral evaluation in equation (2.7): for `0 < |w| < 1`,
$$\frac{1}{2} \int_0^1 \frac{x^{-1/2}}{1 - \frac{x w^2}{w^2 - 1}}\,dx =
\frac{\arcsin w}{w}\sqrt{1 - w^2}.$$ -/
theorem arcsin_integral {w : ℝ} (hw0 : w ≠ 0) (hw1 : |w| < 1) :
    (1 / 2 : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)) =
      (Real.arcsin w / w) * Real.sqrt (1 - w ^ 2) := by
  have hw2_lt : w ^ 2 < 1 := sq_lt_one_of_abs_lt_one hw1
  have h1w2_pos : 0 < 1 - w ^ 2 := sub_pos.mpr hw2_lt
  have hw2_sub_ne : w ^ 2 - 1 ≠ 0 := by linarith
  let G : ℝ → ℝ := fun y ↦
    (Real.arcsin (w * Real.sqrt y / Real.sqrt (1 - w ^ 2 + w ^ 2 * y)) / w) *
      Real.sqrt (1 - w ^ 2)
  have hcont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    refine ((Real.continuous_arcsin.comp_continuousOn ?_).div_const w).mul_const _
    refine (Continuous.mul continuous_const Real.continuous_sqrt).continuousOn.div
      (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun y hy ↦ ?_
    have : 0 < 1 - w ^ 2 + w ^ 2 * y := by
      have : 0 ≤ w ^ 2 * y := mul_nonneg (sq_nonneg w) hy.1
      linarith
    exact (Real.sqrt_pos.mpr this).ne'
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1))))
      volume 0 1 := by
    have hbase := realBetaIntegral_convergent (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbase ⊢
    have hbase' : Integrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioc 0 1)) := by
      have hsimp : (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) =
          fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) := by
        ext x; norm_num
      simpa only [IntegrableOn, hsimp] using hbase
    refine (hbase'.const_mul (1 / 2 : ℝ)).mono' ?_ ?_
    · have hmeas : Measurable fun x : ℝ ↦ 1 - x * w ^ 2 / (w ^ 2 - 1) := by fun_prop
      exact ((hbase'.aestronglyMeasurable.mul hmeas.inv.aestronglyMeasurable).const_mul _)
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hden_ge : 1 ≤ 1 - x * w ^ 2 / (w ^ 2 - 1) := by
        have hrew : 1 - x * w ^ 2 / (w ^ 2 - 1) =
            1 + x * w ^ 2 / (1 - w ^ 2) := by
          field_simp [hw2_sub_ne, h1w2_pos.ne']
          ring
        rw [hrew]
        have : 0 ≤ x * w ^ 2 / (1 - w ^ 2) := by positivity
        linarith
      have hden_pos : 0 < 1 - x * w ^ 2 / (w ^ 2 - 1) := by linarith
      have hrpow_pos : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_div, abs_of_pos hrpow_pos, abs_of_pos hden_pos]
      have hdiv_le : x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)) ≤
          x ^ (-(1 / 2 : ℝ)) := div_le_self hrpow_pos.le hden_ge
      nlinarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun x hx ↦ arcsin_sqrt_ratio_hasDerivAt hw0 hw1 hx) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = (Real.arcsin w / w) * Real.sqrt (1 - w ^ 2) := by simp [G]
  rw [hftc, hG1, hG0, sub_zero]

/-- Equation (2.7): for `0 < |w| < 1` and `|w^2 / (w^2 - 1)| < 1`,
$${}_2 F_1\left(1, \frac{1}{2}; \frac{3}{2}; \frac{w^2}{w^2 - 1}\right) =
\frac{\arcsin w}{w}\sqrt{1 - w^2} =
\frac{1}{2}\int_0^1 \frac{x^{-1/2}}{1 - \frac{x w^2}{w^2 - 1}}\,dx.$$ -/
theorem arcsin_hypergeometric_integral {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : |w| < 1) (hwz : |w ^ 2 / (w ^ 2 - 1)| < 1) :
    ₂F₁ (1 : ℝ) (1 / 2) (3 / 2) (w ^ 2 / (w ^ 2 - 1)) =
      (Real.arcsin w / w) * Real.sqrt (1 - w ^ 2) ∧
    (1 / 2 : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)) =
      (Real.arcsin w / w) * Real.sqrt (1 - w ^ 2) := by
  have hint := arcsin_integral hw0 hw1
  refine ⟨?_, hint⟩
  rw [ordinaryHypergeometric_one_eq_euler_integral (by norm_num) (by norm_num) hwz]
  have hg32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num)]
  have hg12_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpref : Real.Gamma (3 / 2 : ℝ) / (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (3 / 2 - 1 / 2)) =
      1 / 2 := by
    have hsub : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
    rw [hsub, Real.Gamma_one, hg32]
    field_simp [hg12_ne]
  rw [hpref]
  have hcongr : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ ((3 / 2 : ℝ) - 1 / 2 - 1) /
        (1 - (w ^ 2 / (w ^ 2 - 1)) * x)) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have he1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    have he2 : (3 / 2 : ℝ) - 1 / 2 - 1 = 0 := by norm_num
    rw [he1, he2, Real.rpow_zero, mul_one]
    ring
  rw [hcongr, hint]

/-! ### Seed Integral and the 324 Formula for Pi (Equations 2.8 and 1.1) -/

private lemma integral_rpow_neg_half_div_one_add_div_three :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) = Real.pi * Real.sqrt 3 / 3 := by
  have h := arcsin_integral (w := 1 / 2) (by norm_num) (by norm_num)
  have harc : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
    rw [h34, Real.sqrt_div (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hcongr : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 2 : ℝ)) / (1 - x * (1 / 2 : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 - 1))) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    ring
  rw [hcongr, harc, hsqrt] at h
  linarith

private lemma integral_rpow_neg_half_eval_one_add_div_three :
    (∫ x : ℝ in (0 : ℝ)..1,
        x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (0 : ℝ) /
          (C (1 : ℝ) + C (1 / 3 : ℝ) * X).eval x) =
      Real.pi * Real.sqrt 3 / 3 := by
  have hcongr : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (0 : ℝ) /
        (C (1 : ℝ) + C (1 / 3 : ℝ) * X).eval x) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
    ring
  rw [hcongr, integral_rpow_neg_half_div_one_add_div_three]

/-- Equation (2.8): seed integral for the 324-rate formula for $\pi$,
$$\int_0^1 \frac{x^{-1/2}(x^2 - 5x + 16)}{-48 - x(1-x)^2}\,dx =
-\frac{1}{3}\int_0^1 \frac{x^{-1/2}}{1 + x/3}\,dx = -\frac{\pi\sqrt{3}}{9}.$$ -/
theorem integral_pi_324_seed :
    (∫ x : ℝ in (0 : ℝ)..1,
        x ^ (-(1 / 2 : ℝ)) * (x ^ 2 - 5 * x + 16) / (-48 - x * (1 - x) ^ 2)) =
      -(1 / 3 : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) ∧
    (∫ x : ℝ in (0 : ℝ)..1,
        x ^ (-(1 / 2 : ℝ)) * (x ^ 2 - 5 * x + 16) / (-48 - x * (1 - x) ^ 2)) =
      -(Real.pi * Real.sqrt 3 / 9) := by
  have heq : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 2 : ℝ)) * (x ^ 2 - 5 * x + 16) / (-48 - x * (1 - x) ^ 2)) =
      -(1 / 3 : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hq_pos : 0 < x ^ 2 - 5 * x + 16 := by nlinarith [sq_nonneg (x - 5 / 2)]
    have h13 : 1 + x / 3 ≠ 0 := by linarith [hx.1]
    have hfac : -48 - x * (1 - x) ^ 2 = (-3 * (1 + x / 3)) * (x ^ 2 - 5 * x + 16) := by ring
    rw [hfac, mul_div_mul_right _ _ hq_pos.ne']
    field_simp [h13]
  refine ⟨heq, ?_⟩
  rw [heq, integral_rpow_neg_half_div_one_add_div_three]
  ring

private lemma ascPochhammer_half_mul_two (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval (1 / 2) =
      ((4 * n)! : ℝ) / (((2 * n)! : ℝ) * (16 : ℝ) ^ n) := by
  have hmul := ascPochhammer_eval_mul_nat (1 : ℝ) (2 * n) 2 (by norm_num)
  have h4n : (2 * n) * 2 = 4 * n := by ring
  rw [h4n, ascPochhammer_eval_one_eq_factorial, Finset.prod_range_succ,
    Finset.prod_range_one] at hmul
  have ha0 : ((1 : ℝ) + ((0 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have ha1 : ((1 : ℝ) + ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [ha0, ha1, ascPochhammer_eval_one_eq_factorial] at hmul
  have hpow : ((2 : ℕ) : ℝ) ^ (2 * (2 * n)) = (16 : ℝ) ^ n := by
    push_cast
    calc
      (2 : ℝ) ^ (2 * (2 * n)) = ((2 : ℝ) ^ 4) ^ n := by rw [← pow_mul]; congr 1; ring
      _ = (16 : ℝ) ^ n := by norm_num
  rw [hpow] at hmul
  have hden : ((2 * n)! : ℝ) * (16 : ℝ) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by positivity)
  rw [eq_div_iff hden]
  linarith

private lemma ascPochhammer_three_halves_mul_two (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval (3 / 2) =
      (4 * (n : ℝ) + 1) * (ascPochhammer ℝ (2 * n)).eval (1 / 2) := by
  have h1 : (ascPochhammer ℝ (1 + 2 * n)).eval (1 / 2) =
      (1 / 2 : ℝ) * (ascPochhammer ℝ (2 * n)).eval (3 / 2) := by
    rw [ascPochhammer_eval_add_nat]
    simp [ascPochhammer_one]
    norm_num
  have h2 : (ascPochhammer ℝ (2 * n + 1)).eval (1 / 2) =
      (ascPochhammer ℝ (2 * n)).eval (1 / 2) * (1 / 2 + ((2 * n : ℕ) : ℝ)) :=
    ascPochhammer_succ_eval (2 * n) (1 / 2 : ℝ)
  rw [Nat.add_comm] at h1
  rw [h1] at h2
  push_cast at h2
  linarith

private lemma ascPochhammer_three_halves_mul_three (n : ℕ) :
    (ascPochhammer ℝ (3 * n)).eval (3 / 2) =
      (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (5 / 6) *
        (ascPochhammer ℝ n).eval (7 / 6) * (27 : ℝ) ^ n := by
  have hmul := ascPochhammer_eval_mul_nat (3 / 2 : ℝ) n 3 (by norm_num)
  rw [Nat.mul_comm n 3, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at hmul
  have ha0 : ((3 / 2 : ℝ) + ((0 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have ha1 : ((3 / 2 : ℝ) + ((1 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 5 / 6 := by norm_num
  have ha2 : ((3 / 2 : ℝ) + ((2 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) = 7 / 6 := by norm_num
  rw [ha0, ha1, ha2] at hmul
  have hpow : ((3 : ℕ) : ℝ) ^ (3 * n) = (27 : ℝ) ^ n := by
    push_cast; rw [pow_mul]; norm_num
  rw [hpow] at hmul
  exact hmul

private lemma ascPochhammer_five_sixths_mul_linear (n : ℕ) :
    (ascPochhammer ℝ n).eval (5 / 6) * (6 * (n : ℝ) + 5) =
      5 * (ascPochhammer ℝ n).eval (11 / 6) := by
  have h1 : (ascPochhammer ℝ (1 + n)).eval (5 / 6) =
      (5 / 6 : ℝ) * (ascPochhammer ℝ n).eval (11 / 6) := by
    rw [ascPochhammer_eval_add_nat]
    simp [ascPochhammer_one]
    norm_num
  have h2 : (ascPochhammer ℝ (n + 1)).eval (5 / 6) =
      (ascPochhammer ℝ n).eval (5 / 6) * (5 / 6 + (n : ℝ)) :=
    ascPochhammer_succ_eval n (5 / 6 : ℝ)
  rw [Nat.add_comm] at h1
  rw [h1] at h2
  linarith

private lemma ascPochhammer_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  rw [ascPochhammer_eval_eq_prod_range]
  exact Finset.prod_pos fun j _ ↦ by positivity

private lemma gamma_prefactor_half (c : ℝ) :
    Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
      (c * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2)) = 2 / c := by
  have hg32 : Real.Gamma (-(1 / 2 : ℝ) + 0 + 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    have h1 : -(1 / 2 : ℝ) + 0 + 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num)]
  have hg12_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have ha1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [ha1, hb1, Real.Gamma_one, hg32]
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp [hg12_ne, hc]

private lemma term_324_eq (n : ℕ) :
    -(1 / 24 : ℝ) *
        ((ascPochhammer ℝ n).eval (1 / 2) * ((2 * n)! : ℝ) /
          ((ascPochhammer ℝ (3 * n)).eval (3 / 2) * (-48 : ℝ) ^ n)) *
        (-(2 * (130 * (n : ℝ) + 109) / (6 * (n : ℝ) + 5))) =
      (1 / 60 : ℝ) *
        (((2 * n)! : ℝ) * (130 * (n : ℝ) + 109) /
          ((ascPochhammer ℝ n).eval (7 / 6) * (ascPochhammer ℝ n).eval (11 / 6) *
            (-1296 : ℝ) ^ n)) := by
  rw [ascPochhammer_three_halves_mul_three]
  have hp12 : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp56 : (ascPochhammer ℝ n).eval (5 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp76 : (ascPochhammer ℝ n).eval (7 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp116 : (ascPochhammer ℝ n).eval (11 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have h6n5 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  have h1296 : (-1296 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (27 : ℝ) ^ n * (-48 : ℝ) ^ n = (-1296 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have hlin : (ascPochhammer ℝ n).eval (11 / 6) =
      (ascPochhammer ℝ n).eval (5 / 6) * (6 * (n : ℝ) + 5) / 5 := by
    linarith [ascPochhammer_five_sixths_mul_linear n]
  rw [hlin]
  field_simp [hp12, hp56, hp76, hp116, h6n5, h1296]
  calc
    2 * 60 * (-1296 : ℝ) ^ n = 120 * ((27 : ℝ) ^ n * (-48 : ℝ) ^ n) := by rw [← hpow]; ring
    _ = _ := by ring

/-- Equation (1.1), the "324 formula" for $\pi$:
$$\pi = \frac{\sqrt{3}}{60} \sum_{n=0}^{\infty}
\frac{(2n)!\,(130n + 109)}{(7/6)_n (11/6)_n (-1296)^n}.$$ -/
theorem pi_eq_tsum_324 :
    Real.pi =
      (Real.sqrt 3 / 60) *
        ∑' n : ℕ,
          ((2 * n)! : ℝ) * (130 * n + 109) /
            ((ascPochhammer ℝ n).eval (7 / 6) * (ascPochhammer ℝ n).eval (11 / 6) *
              (-1296 : ℝ) ^ n) := by
  let P : ℝ[X] := C 1 + C (1 / 3) * X
  let Q : ℝ[X] := C (-48) + C 15 * X + C (-3) * X ^ 2
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = (-48 : ℝ) - x ^ 1 * (1 - x) ^ 2 := by
    intro x _
    simp [P, Q]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_C, eval_mul, eval_X]
    linarith [hx.1]
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 2 ≤ (1 / 48 : ℝ) * |(-48 : ℝ)| := by
    intro x hx
    have h1 : x ^ 1 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
    have h2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
    have habs : |(-48 : ℝ)| = 48 := by norm_num
    rw [habs]
    nlinarith [pow_nonneg hx.1.le 1]
  have hacc := beta_polynomial_acceleration (a := -(1 / 2)) (b := 0) (z := -48) (r := 1 / 48)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 2 hbound P Q hPQ hP_ne
  rw [show P = C (1 : ℝ) + C (1 / 3 : ℝ) * X from rfl,
    integral_rpow_neg_half_eval_one_add_div_three] at hacc
  have hpref : Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
      ((-48 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2)) = -(1 / 24 : ℝ) := by
    rw [gamma_prefactor_half]; norm_num
  have hdegQ : Q.natDegree = 2 := by
    have hQeq : Q = Polynomial.C (-3) * X ^ 2 + (C (-48) + C 15 * X) := by
      simp [Q]; ring
    rw [hQeq, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · compute_degree!
  have hweight : ∀ n : ℕ, betaAccelWeight Q (-(1 / 2)) 0 1 2 n =
      -(2 * (130 * (n : ℝ) + 109) / (6 * (n : ℝ) + 5)) := by
    intro n
    rw [betaAccelWeight_def, hdegQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : Q.coeff 0 = -48 := by simp [Q]
    have hc1 : Q.coeff 1 = 15 := by simp [Q]
    have hc2 : Q.coeff 2 = -3 := by simp [Q]
    have hp1 : ∏ g ∈ Finset.Icc (1 : ℕ) 1,
        (-(1 / 2 : ℝ) + g + (1 : ℕ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * n) = 1 / 3 := by
      rw [Finset.Icc_self, Finset.prod_singleton]
      push_cast
      have hden : -(1 / 2 : ℝ) + 0 + 1 + 1 + (1 + 2) * (n : ℝ) ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hp2 : ∏ g ∈ Finset.Icc (1 : ℕ) 2,
        (-(1 / 2 : ℝ) + g + (1 : ℕ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * n) =
        (1 / 3 : ℝ) * ((2 * (n : ℝ) + 3) / (6 * (n : ℝ) + 5)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp1]
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 2 + 1 + (1 + 2) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
      field_simp [hd1, hd2]
      ring
    rw [hc0, hc1, hc2, hp1, hp2]
    simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one]
    have hd3 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hd3]
    ring
  have hterm : ∀ n : ℕ,
      (Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
          ((-48 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2))) *
        ((ascPochhammer ℝ (1 * n)).eval (-(1 / 2 : ℝ) + 1) *
            (ascPochhammer ℝ (2 * n)).eval ((0 : ℝ) + 1) /
          ((ascPochhammer ℝ ((1 + 2) * n)).eval (-(1 / 2 : ℝ) + 0 + 2) * (-48 : ℝ) ^ n)) *
        betaAccelWeight Q (-(1 / 2)) 0 1 2 n =
      (1 / 60 : ℝ) *
        (((2 * n)! : ℝ) * (130 * n + 109) /
          ((ascPochhammer ℝ n).eval (7 / 6) * (ascPochhammer ℝ n).eval (11 / 6) *
            (-1296 : ℝ) ^ n)) := by
    intro n
    rw [hpref, hweight]
    have ha1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
    have hab2 : -(1 / 2 : ℝ) + 0 + 2 = 3 / 2 := by norm_num
    have h1n : 1 * n = n := one_mul n
    have h3n : (1 + 2) * n = 3 * n := by ring
    rw [ha1, hb1, hab2, h1n, h3n, ascPochhammer_eval_one_eq_factorial]
    exact term_324_eq n
  simp_rw [hterm, tsum_mul_left] at hacc
  have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.pi = Real.sqrt 3 * (Real.pi * Real.sqrt 3 / 3) := by
      have : Real.sqrt 3 * (Real.pi * Real.sqrt 3 / 3) =
          Real.pi * (Real.sqrt 3 * Real.sqrt 3) / 3 := by ring
      rw [this, hsqrt3]; ring
    _ = Real.sqrt 3 * ((1 / 60 : ℝ) *
          ∑' n : ℕ, ((2 * n)! : ℝ) * (130 * n + 109) /
            ((ascPochhammer ℝ n).eval (7 / 6) * (ascPochhammer ℝ n).eval (11 / 6) *
              (-1296 : ℝ) ^ n)) := by rw [hacc]
    _ = _ := by ring

/-! ### Generalized Arcsine Series and Equation (2.10) Erratum Repair (Equations 2.9, 2.10) -/

/-- Counterexample showing that the printed rational identity in equation (2.10) of
`main.tex` fails at `w = 1 / 2`, `x = 0` (`1 / 4 ≠ -1 / 4`). -/
theorem eq_2_10_counterexample :
    let w : ℝ := 1 / 2
    let x : ℝ := 0
    w ^ 2 / (1 - w ^ 2 * x) ≠
      (x ^ 2 + x * (1 / w ^ 2 - 1) + (1 - w ^ 2) / w ^ 4) /
        ((w ^ 2 - 1) / w ^ 6 - x ^ 2 * (1 - x)) := by
  norm_num

/-- Repaired rational identity for equation (2.10) underlying the polynomial acceleration of
equation (2.7) into equation (2.9):
$$\frac{w^2}{w^2 - 1 - w^2 x} =
\frac{x^2 - \left(\frac{1}{w^2} + 1\right) x + \frac{1}{w^4}}
{\frac{w^2 - 1}{w^6} - x(1 - x)^2}.$$ -/
theorem rational_identity_arcsin_accel_repaired {w x : ℝ}
    (hw : w ≠ 0) (hP : w ^ 2 - 1 - w ^ 2 * x ≠ 0)
    (hD : (w ^ 2 - 1) / w ^ 6 - x * (1 - x) ^ 2 ≠ 0) :
    w ^ 2 / (w ^ 2 - 1 - w ^ 2 * x) =
      (x ^ 2 - (1 / w ^ 2 + 1) * x + 1 / w ^ 4) /
        ((w ^ 2 - 1) / w ^ 6 - x * (1 - x) ^ 2) := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw
  have hw6 : w ^ 6 ≠ 0 := pow_ne_zero 6 hw
  rw [div_eq_div_iff hP hD]
  field_simp [hw2, hw4, hw6]
  ring

private lemma x_mul_one_sub_sq_le_four_div_twentyseven {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) ^ 2 ≤ 4 / 27 := by
  have h43 : 0 ≤ 4 - 3 * x := by linarith [hx.2]
  have hsq : 0 ≤ (1 - 3 * x) ^ 2 := sq_nonneg _
  nlinarith

private lemma term_arcsin_eq {w : ℝ} (hw0 : w ≠ 0) (hw2_sub_ne : w ^ 2 - 1 ≠ 0) (n : ℕ) :
    (2 * w ^ 6 / (w ^ 2 - 1)) *
        ((ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ (2 * n)).eval 1 /
          ((ascPochhammer ℝ (3 * n)).eval (3 / 2) * ((w ^ 2 - 1) / w ^ 6) ^ n)) *
        (-((w ^ 2 - 1) *
            ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
          (3 * w ^ 6 * (6 * (n : ℝ) + 5)))) =
      -(2 / 15 : ℝ) *
        ((4 * w ^ 6 / (27 * (w ^ 2 - 1))) ^ n *
          ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) *
              ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
            ((ascPochhammer ℝ n).eval (11 / 6) * (ascPochhammer ℝ n).eval (7 / 6)))) := by
  have hpoch2n : (ascPochhammer ℝ (2 * n)).eval 1 =
      (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) := by
    have hmul := ascPochhammer_eval_mul_nat (1 : ℝ) n 2 (by norm_num)
    rw [Nat.mul_comm n 2, Finset.prod_range_succ, Finset.prod_range_one] at hmul
    have ha0 : ((1 : ℝ) + ((0 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have ha1 : ((1 : ℝ) + ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) = 1 := by norm_num
    rw [ha0, ha1] at hmul
    have hpow : ((2 : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by push_cast; rw [pow_mul]; norm_num
    rw [hpow] at hmul
    linarith
  rw [hpoch2n, ascPochhammer_three_halves_mul_three]
  have hp12 : (ascPochhammer ℝ n).eval (1 / 2) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp56 : (ascPochhammer ℝ n).eval (5 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp76 : (ascPochhammer ℝ n).eval (7 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have hp116 : (ascPochhammer ℝ n).eval (11 / 6) ≠ 0 :=
    (ascPochhammer_pos_of_pos (by norm_num) n).ne'
  have h6n5 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  have hlin : (ascPochhammer ℝ n).eval (11 / 6) =
      (ascPochhammer ℝ n).eval (5 / 6) * (6 * (n : ℝ) + 5) / 5 := by
    linarith [ascPochhammer_five_sixths_mul_linear n]
  have h27 : (27 * (w ^ 2 - 1)) ^ n = (27 : ℝ) ^ n * (w ^ 2 - 1) ^ n :=
    mul_pow 27 (w ^ 2 - 1) n
  rw [hlin, div_pow, div_pow, h27]
  field_simp [hw0, hw2_sub_ne, hp12, hp56, hp76, hp116, h6n5]
  ring

/-- Equation (2.9): generalized accelerated series for $\arcsin(w)$,
$$\sum_{n=0}^{\infty} \left(\frac{4w^6}{27(w^2 - 1)}\right)^n
\frac{(1)_n (1/2)_n \bigl(n(4w^4 + 6w^2 - 18) + 2w^4 + 5w^2 - 15\bigr)}
{(11/6)_n (7/6)_n} =
\left(-\frac{15\arcsin w}{w}\right)\sqrt{1 - w^2}.$$ -/
theorem arcsin_accelerated_series {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : |w| < 1) (hconv : 4 * w ^ 6 < 27 * (1 - w ^ 2)) :
    ∑' n : ℕ,
      (4 * w ^ 6 / (27 * (w ^ 2 - 1))) ^ n *
        ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) *
            ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
          ((ascPochhammer ℝ n).eval (11 / 6) * (ascPochhammer ℝ n).eval (7 / 6))) =
      (-(15 * Real.arcsin w / w)) * Real.sqrt (1 - w ^ 2) := by
  have hw2_lt : w ^ 2 < 1 := sq_lt_one_of_abs_lt_one hw1
  have h1w2_pos : 0 < 1 - w ^ 2 := sub_pos.mpr hw2_lt
  have hw2_sub_ne : w ^ 2 - 1 ≠ 0 := by linarith
  have hw6_pos : 0 < w ^ 6 := by
    have : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
    calc
      (0 : ℝ) < (w ^ 2) ^ 3 := pow_pos this 3
      _ = w ^ 6 := by ring
  let z : ℝ := (w ^ 2 - 1) / w ^ 6
  have hz_neg : z < 0 := div_neg_of_neg_of_pos (by linarith) hw6_pos
  have hz_ne : z ≠ 0 := hz_neg.ne
  have hz_abs : |z| = (1 - w ^ 2) / w ^ 6 := by
    rw [abs_of_neg hz_neg]
    simp only [z]
    ring
  let r : ℝ := 4 * w ^ 6 / (27 * (1 - w ^ 2))
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr hconv
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 2 ≤ r * |z| := by
    intro x hx
    rw [pow_one, hz_abs]
    have hprod : r * ((1 - w ^ 2) / w ^ 6) = 4 / 27 := by
      simp only [r]
      field_simp [hw6_pos.ne', h1w2_pos.ne']
    rw [hprod]
    exact x_mul_one_sub_sq_le_four_div_twentyseven hx
  let P : ℝ[X] := C 1 + C (-(w ^ 2 / (w ^ 2 - 1))) * X
  let Q : ℝ[X] :=
    C ((w ^ 2 - 1) / w ^ 6) + C ((1 - w ^ 4) / w ^ 4) * X + C ((w ^ 2 - 1) / w ^ 2) * X ^ 2
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = z - x ^ 1 * (1 - x) ^ 2 := by
    intro x _
    simp only [P, Q, z, eval_add, eval_C, eval_mul, eval_X, eval_pow, pow_one]
    field_simp [hw0, hw2_sub_ne]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_C, eval_mul, eval_X]
    have hrew : 1 + -(w ^ 2 / (w ^ 2 - 1)) * x = (1 - w ^ 2 + w ^ 2 * x) / (1 - w ^ 2) := by
      field_simp [hw2_sub_ne, h1w2_pos.ne']
      ring
    rw [hrew]
    have hnum_pos : 0 < 1 - w ^ 2 + w ^ 2 * x := by
      have : 0 ≤ w ^ 2 * x := mul_nonneg (sq_nonneg w) hx.1.le
      linarith
    exact div_ne_zero hnum_pos.ne' h1w2_pos.ne'
  have hacc := beta_polynomial_acceleration (a := -(1 / 2)) (b := 0) (z := z) (r := r)
    (by norm_num) (by norm_num) hz_ne hr_lt 1 2 hbound P Q hPQ hP_ne
  have hint_eq : (∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (0 : ℝ) / P.eval x) =
      2 * ((Real.arcsin w / w) * Real.sqrt (1 - w ^ 2)) := by
    have hcongr : (∫ x : ℝ in (0 : ℝ)..1,
        x ^ (-(1 / 2 : ℝ)) * (1 - x) ^ (0 : ℝ) / P.eval x) =
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 - x * w ^ 2 / (w ^ 2 - 1)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [P, eval_add, eval_C, eval_mul, eval_X, Real.rpow_zero, mul_one]
      congr 1
      ring
    rw [hcongr]
    linarith [arcsin_integral hw0 hw1]
  rw [hint_eq] at hacc
  have hpref : Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
      (z * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2)) = 2 * w ^ 6 / (w ^ 2 - 1) := by
    rw [gamma_prefactor_half]
    simp only [z]
    field_simp [hw2_sub_ne, hw6_pos.ne']
  have hdegQ : Q.natDegree = 2 := by
    have hQeq : Q = Polynomial.C ((w ^ 2 - 1) / w ^ 2) * X ^ 2 +
        (C ((w ^ 2 - 1) / w ^ 6) + C ((1 - w ^ 4) / w ^ 4) * X) := by
      simp [Q]; ring
    have hlc : (w ^ 2 - 1) / w ^ 2 ≠ 0 := div_ne_zero hw2_sub_ne (pow_ne_zero 2 hw0)
    rw [hQeq, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul hlc, natDegree_X_pow]
    · rw [natDegree_C_mul hlc, natDegree_X_pow]
      compute_degree!
  have hweight : ∀ n : ℕ, betaAccelWeight Q (-(1 / 2)) 0 1 2 n =
      -((w ^ 2 - 1) * ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
        (3 * w ^ 6 * (6 * (n : ℝ) + 5))) := by
    intro n
    rw [betaAccelWeight_def, hdegQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hc0 : Q.coeff 0 = (w ^ 2 - 1) / w ^ 6 := by simp [Q]
    have hc1 : Q.coeff 1 = (1 - w ^ 4) / w ^ 4 := by simp [Q]
    have hc2 : Q.coeff 2 = (w ^ 2 - 1) / w ^ 2 := by simp [Q]
    have hp1 : ∏ g ∈ Finset.Icc (1 : ℕ) 1,
        (-(1 / 2 : ℝ) + g + (1 : ℕ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * n) = 1 / 3 := by
      rw [Finset.Icc_self, Finset.prod_singleton]
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 1 + 1 + (1 + 2) * (n : ℝ) ≠ 0 := by positivity
      field_simp [hd1]
      ring
    have hp2 : ∏ g ∈ Finset.Icc (1 : ℕ) 2,
        (-(1 / 2 : ℝ) + g + (1 : ℕ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * n) =
        (1 / 3 : ℝ) * ((2 * (n : ℝ) + 3) / (6 * (n : ℝ) + 5)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp1]
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 2 + 1 + (1 + 2) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
      field_simp [hd1, hd2]
      ring
    rw [hc0, hc1, hc2, hp1, hp2]
    simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one]
    have hd3 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hw0, hw6_pos.ne', hd3]
    ring
  have hterm : ∀ n : ℕ,
      (Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
          (z * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2))) *
        ((ascPochhammer ℝ (1 * n)).eval (-(1 / 2 : ℝ) + 1) *
            (ascPochhammer ℝ (2 * n)).eval ((0 : ℝ) + 1) /
          ((ascPochhammer ℝ ((1 + 2) * n)).eval (-(1 / 2 : ℝ) + 0 + 2) * z ^ n)) *
        betaAccelWeight Q (-(1 / 2)) 0 1 2 n =
      -(2 / 15 : ℝ) *
        ((4 * w ^ 6 / (27 * (w ^ 2 - 1))) ^ n *
          ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) *
              ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
            ((ascPochhammer ℝ n).eval (11 / 6) * (ascPochhammer ℝ n).eval (7 / 6)))) := by
    intro n
    rw [hpref, hweight]
    have ha1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
    have hab2 : -(1 / 2 : ℝ) + 0 + 2 = 3 / 2 := by norm_num
    have h1n : 1 * n = n := one_mul n
    have h3n : (1 + 2) * n = 3 * n := by ring
    rw [ha1, hb1, hab2, h1n, h3n]
    exact term_arcsin_eq hw0 hw2_sub_ne n
  simp_rw [hterm, tsum_mul_left] at hacc
  calc
    ∑' n : ℕ,
        (4 * w ^ 6 / (27 * (w ^ 2 - 1))) ^ n *
          ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2) *
              ((n : ℝ) * (4 * w ^ 4 + 6 * w ^ 2 - 18) + 2 * w ^ 4 + 5 * w ^ 2 - 15) /
            ((ascPochhammer ℝ n).eval (11 / 6) * (ascPochhammer ℝ n).eval (7 / 6)))
      = -(15 / 2 : ℝ) * (-(2 / 15 : ℝ) * _) := by ring
    _ = -(15 / 2 : ℝ) * (2 * ((Real.arcsin w / w) * Real.sqrt (1 - w ^ 2))) := by rw [← hacc]
    _ = _ := by ring

/-! ### Five-Digit-Per-Term and Central Binomial Series for Pi (Equations 2.11, 2.12, 2.13) -/

/-- Equation (2.11): seed integral for the five-digit-per-term series for $\pi$,
$$\int_0^1 \frac{x^{-1/2}(-x^5 + 7x^4 - 27x^3 + 85x^2 - 256x + 768)}{2304 - x^2(1-x)^4}\,dx =
\frac{\pi\sqrt{3}}{9}.$$ -/
theorem integral_pi_five_digits_seed :
    ∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 2 : ℝ)) * (-x ^ 5 + 7 * x ^ 4 - 27 * x ^ 3 + 85 * x ^ 2 - 256 * x + 768) /
        (2304 - x ^ 2 * (1 - x) ^ 4) =
      Real.pi * Real.sqrt 3 / 9 := by
  have heq : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 2 : ℝ)) * (-x ^ 5 + 7 * x ^ 4 - 27 * x ^ 3 + 85 * x ^ 2 - 256 * x + 768) /
        (2304 - x ^ 2 * (1 - x) ^ 4)) =
      (1 / 3 : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 2 : ℝ)) / (1 + x / 3) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hle : x ^ 2 * (1 - x) ^ 4 ≤ 1 := by
      calc
        x ^ 2 * (1 - x) ^ 4 ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hx.1 hx.2)
            (pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
            (by positivity) zero_le_one
        _ = 1 := mul_one 1
    have h13 : 1 + x / 3 ≠ 0 := by linarith [hx.1]
    have hfac : 2304 - x ^ 2 * (1 - x) ^ 4 =
        (3 * (1 + x / 3)) * (-x ^ 5 + 7 * x ^ 4 - 27 * x ^ 3 + 85 * x ^ 2 - 256 * x + 768) := by
      ring
    have hq_ne : -x ^ 5 + 7 * x ^ 4 - 27 * x ^ 3 + 85 * x ^ 2 - 256 * x + 768 ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hfac
      linarith
    rw [hfac, mul_div_mul_right _ _ hq_ne]
    field_simp [h13]
  rw [heq, integral_rpow_neg_half_div_one_add_div_three]
  ring

private lemma weight_five_digits_partfrac (n : ℕ) :
    (1 / 1152 : ℝ) *
        (2304 - 768 * (1 / 3 : ℝ) +
          255 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5))) -
          81 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7))) +
          21 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
            ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9))) -
          3 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
            ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) *
            ((4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11)))) /
      (12 * (n : ℝ) + 1) =
    (1 / ((6 : ℝ) ^ 5 * 9)) *
      (127169 / (12 * (n : ℝ) + 1) - 1070 / (12 * (n : ℝ) + 5) -
        131 / (12 * (n : ℝ) + 7) + 2 / (12 * (n : ℝ) + 11)) := by
  have hd1 : 12 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hd5 : 12 * (n : ℝ) + 5 ≠ 0 := by positivity
  have hd7 : 12 * (n : ℝ) + 7 ≠ 0 := by positivity
  have hd9 : 12 * (n : ℝ) + 9 ≠ 0 := by positivity
  have hd11 : 12 * (n : ℝ) + 11 ≠ 0 := by positivity
  field_simp [hd1, hd5, hd7, hd9, hd11]
  ring

private lemma term_five_digits_eq (n : ℕ) :
    (1 / 1152 : ℝ) *
        ((ascPochhammer ℝ (2 * n)).eval (1 / 2) * ((4 * n)! : ℝ) /
          ((ascPochhammer ℝ (2 * (3 * n))).eval (3 / 2) * (2304 : ℝ) ^ n)) *
        (2304 - 768 * (1 / 3 : ℝ) +
          255 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5))) -
          81 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7))) +
          21 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
            ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9))) -
          3 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
            ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
            ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) *
            ((4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11)))) =
      (1 / (6 : ℝ) ^ 5) *
        (((((4 * n)! : ℝ) ^ 2 * ((6 * n)! : ℝ)) /
            (((2 * n)! : ℝ) * ((12 * n)! : ℝ) * (9 : ℝ) ^ (n + 1))) *
          (127169 / (12 * (n : ℝ) + 1) - 1070 / (12 * (n : ℝ) + 5) -
            131 / (12 * (n : ℝ) + 7) + 2 / (12 * (n : ℝ) + 11))) := by
  rw [ascPochhammer_three_halves_mul_two, ascPochhammer_half_mul_two n,
    ascPochhammer_half_mul_two (3 * n)]
  have h43 : 4 * (3 * n) = 12 * n := by ring
  have h23 : 2 * (3 * n) = 6 * n := by ring
  have h3n_cast : ((3 * n : ℕ) : ℝ) = 3 * (n : ℝ) := by push_cast; ring
  rw [h43, h23, h3n_cast]
  have hf2 : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : ((6 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf12 : ((12 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1 : 12 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h16n : (16 : ℝ) ^ n ≠ 0 := by positivity
  have h163n : (16 : ℝ) ^ (3 * n) ≠ 0 := by positivity
  have h2304n : (2304 : ℝ) ^ n ≠ 0 := by positivity
  have hpow_rel : (16 : ℝ) ^ (3 * n) * (9 : ℝ) ^ n = (16 : ℝ) ^ n * (2304 : ℝ) ^ n := by
    calc
      (16 : ℝ) ^ (3 * n) * (9 : ℝ) ^ n = ((16 : ℝ) ^ 3 * 9) ^ n := by rw [pow_mul, ← mul_pow]
      _ = (16 * 2304 : ℝ) ^ n := by norm_num
      _ = (16 : ℝ) ^ n * (2304 : ℝ) ^ n := by rw [mul_pow]
  have hpf := weight_five_digits_partfrac n
  have hlin1 : 4 * (3 * (n : ℝ)) + 1 = 12 * (n : ℝ) + 1 := by ring
  rw [hlin1, pow_succ]
  set W :=
    2304 - 768 * (1 / 3 : ℝ) +
      255 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5))) -
      81 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
        ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7))) +
      21 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
        ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
        ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9))) -
      3 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
        ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
        ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) *
        ((4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11)))
  have hrat : (1 / 1152 : ℝ) *
      ((((4 * n)! : ℝ) / (((2 * n)! : ℝ) * (16 : ℝ) ^ n) * ((4 * n)! : ℝ)) /
        ((12 * (n : ℝ) + 1) *
            (((12 * n)! : ℝ) / (((6 * n)! : ℝ) * (16 : ℝ) ^ (3 * n))) * (2304 : ℝ) ^ n)) * W =
      (((4 * n)! : ℝ) ^ 2 * ((6 * n)! : ℝ)) /
        (((2 * n)! : ℝ) * ((12 * n)! : ℝ) * (9 : ℝ) ^ n) *
      ((1 / 1152 : ℝ) * W / (12 * (n : ℝ) + 1)) := by
    field_simp [hf2, hf6, hf12, hd1, h16n, h163n, h2304n]
    calc
      (16 : ℝ) ^ (3 * n) * W * (9 : ℝ) ^ n
        = ((16 : ℝ) ^ (3 * n) * (9 : ℝ) ^ n) * W := by ring
      _ = ((16 : ℝ) ^ n * (2304 : ℝ) ^ n) * W := by rw [hpow_rel]
      _ = _ := by ring
  rw [hrat, hpf]
  ring

/-- Equation (2.12): five-digit-per-term series for $\pi$,
$$\pi = \frac{\sqrt{3}}{6^5} \sum_{n=0}^{\infty}
\frac{[(4n)!]^2 (6n)!}{(2n)!\,(12n)!\,9^{n+1}}
\left(\frac{127169}{12n+1} - \frac{1070}{12n+5} - \frac{131}{12n+7} + \frac{2}{12n+11}\right).$$ -/
theorem pi_eq_tsum_five_digits :
    Real.pi =
      (Real.sqrt 3 / 6 ^ 5) *
        ∑' n : ℕ,
          ((((4 * n)! : ℝ) ^ 2 * ((6 * n)! : ℝ)) /
              (((2 * n)! : ℝ) * ((12 * n)! : ℝ) * (9 : ℝ) ^ (n + 1))) *
            (127169 / (12 * (n : ℝ) + 1) - 1070 / (12 * n + 5) -
              131 / (12 * n + 7) + 2 / (12 * n + 11)) := by
  let P : ℝ[X] := C 1 + C (1 / 3) * X
  let Q : ℝ[X] :=
    C 2304 + C (-768) * X + C 255 * X ^ 2 + C (-81) * X ^ 3 + C 21 * X ^ 4 + C (-3) * X ^ 5
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = (2304 : ℝ) - x ^ 2 * (1 - x) ^ 4 := by
    intro x _
    simp [P, Q]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_C, eval_mul, eval_X]
    linarith [hx.1]
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 * (1 - x) ^ 4 ≤ (1 / 2304 : ℝ) * |(2304 : ℝ)| := by
    intro x hx
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
    have h2 : (1 - x) ^ 4 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
    have habs : |(2304 : ℝ)| = 2304 := by norm_num
    rw [habs]
    nlinarith [pow_nonneg hx.1.le 2]
  have hacc := beta_polynomial_acceleration (a := -(1 / 2)) (b := 0) (z := 2304) (r := 1 / 2304)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 4 hbound P Q hPQ hP_ne
  rw [show P = C (1 : ℝ) + C (1 / 3 : ℝ) * X from rfl,
    integral_rpow_neg_half_eval_one_add_div_three] at hacc
  have hpref : Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
      ((2304 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2)) = 1 / 1152 := by
    rw [gamma_prefactor_half]; norm_num
  have hdegQ : Q.natDegree = 5 := by
    have hQeq : Q = Polynomial.C (-3) * X ^ 5 +
        (C 2304 + C (-768) * X + C 255 * X ^ 2 + C (-81) * X ^ 3 + C 21 * X ^ 4) := by
      simp [Q]; ring
    rw [hQeq, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · compute_degree!
  have hweight : ∀ n : ℕ, betaAccelWeight Q (-(1 / 2)) 0 2 4 n =
      2304 - 768 * (1 / 3 : ℝ) +
        255 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5))) -
        81 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7))) +
        21 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
          ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9))) -
        3 * ((1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
          ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) *
          ((4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11))) := by
    intro n
    rw [betaAccelWeight_def, hdegQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    have hc0 : Q.coeff 0 = 2304 := by simp [Q]
    have hc1 : Q.coeff 1 = -768 := by simp [Q]
    have hc2 : Q.coeff 2 = 255 := by simp [Q]
    have hc3 : Q.coeff 3 = -81 := by simp [Q]
    have hc4 : Q.coeff 4 = 21 := by simp [Q]
    have hc5 : Q.coeff 5 = -3 := by simp [Q]
    have hg1 : (-(1 / 2 : ℝ) + (1 : ℕ) + (2 : ℝ) * n) /
        (-(1 / 2 : ℝ) + 0 + (1 : ℕ) + 1 + ((2 : ℝ) + (4 : ℝ)) * n) = 1 / 3 := by
      push_cast
      have hd : -(1 / 2 : ℝ) + 0 + 1 + 1 + (2 + 4) * (n : ℝ) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hg2 : (-(1 / 2 : ℝ) + (2 : ℕ) + (2 : ℝ) * n) /
        (-(1 / 2 : ℝ) + 0 + (2 : ℕ) + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 2 + 1 + (2 + 4) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 12 * (n : ℝ) + 5 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hg3 : (-(1 / 2 : ℝ) + (3 : ℕ) + (2 : ℝ) * n) /
        (-(1 / 2 : ℝ) + 0 + (3 : ℕ) + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 3 + 1 + (2 + 4) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 12 * (n : ℝ) + 7 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hg4 : (-(1 / 2 : ℝ) + (4 : ℕ) + (2 : ℝ) * n) /
        (-(1 / 2 : ℝ) + 0 + (4 : ℕ) + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 4 + 1 + (2 + 4) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 12 * (n : ℝ) + 9 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hg5 : (-(1 / 2 : ℝ) + (5 : ℕ) + (2 : ℝ) * n) /
        (-(1 / 2 : ℝ) + 0 + (5 : ℕ) + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 5 + 1 + (2 + 4) * (n : ℝ) ≠ 0 := by positivity
      have hd2 : 12 * (n : ℝ) + 11 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hp1 : ∏ g ∈ Finset.Icc (1 : ℕ) 1,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (4 : ℝ)) * n) = 1 / 3 := by
      rw [Finset.Icc_self, Finset.prod_singleton]; exact hg1
    have hp2 : ∏ g ∈ Finset.Icc (1 : ℕ) 2,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp1, hg2]
    have hp3 : ∏ g ∈ Finset.Icc (1 : ℕ) 3,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp2, hg3]
    have hp4 : ∏ g ∈ Finset.Icc (1 : ℕ) 4,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
          ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp3, hg4]
    have hp5 : ∏ g ∈ Finset.Icc (1 : ℕ) 5,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * n) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (4 : ℝ)) * n) =
        (1 / 3 : ℝ) * ((4 * (n : ℝ) + 3) / (12 * (n : ℝ) + 5)) *
          ((4 * (n : ℝ) + 5) / (12 * (n : ℝ) + 7)) *
          ((4 * (n : ℝ) + 7) / (12 * (n : ℝ) + 9)) *
          ((4 * (n : ℝ) + 9) / (12 * (n : ℝ) + 11)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp4, hg5]
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hp1, hp2, hp3, hp4, hp5]
    simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one]
    ring
  have hterm : ∀ n : ℕ,
      (Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
          ((2304 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2))) *
        ((ascPochhammer ℝ (2 * n)).eval (-(1 / 2 : ℝ) + 1) *
            (ascPochhammer ℝ (4 * n)).eval ((0 : ℝ) + 1) /
          ((ascPochhammer ℝ ((2 + 4) * n)).eval (-(1 / 2 : ℝ) + 0 + 2) * (2304 : ℝ) ^ n)) *
        betaAccelWeight Q (-(1 / 2)) 0 2 4 n =
      (1 / (6 : ℝ) ^ 5) *
        (((((4 * n)! : ℝ) ^ 2 * ((6 * n)! : ℝ)) /
            (((2 * n)! : ℝ) * ((12 * n)! : ℝ) * (9 : ℝ) ^ (n + 1))) *
          (127169 / (12 * (n : ℝ) + 1) - 1070 / (12 * n + 5) -
            131 / (12 * n + 7) + 2 / (12 * n + 11))) := by
    intro n
    rw [hpref, hweight]
    have ha1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
    have hab2 : -(1 / 2 : ℝ) + 0 + 2 = 3 / 2 := by norm_num
    have h6n : (2 + 4) * n = 2 * (3 * n) := by ring
    rw [ha1, hb1, hab2, ascPochhammer_eval_one_eq_factorial]
    conv_lhs => rw [h6n]
    exact term_five_digits_eq n
  simp_rw [hterm, tsum_mul_left] at hacc
  have hsqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    Real.pi = Real.sqrt 3 * (Real.pi * Real.sqrt 3 / 3) := by
      have : Real.sqrt 3 * (Real.pi * Real.sqrt 3 / 3) =
          Real.pi * (Real.sqrt 3 * Real.sqrt 3) / 3 := by ring
      rw [this, hsqrt3]; ring
    _ = Real.sqrt 3 * ((1 / (6 : ℝ) ^ 5) * _) := by rw [hacc]
    _ = _ := by ring

private lemma centralBinom_four_mul_cast (k : ℕ) :
    (Nat.centralBinom (4 * k) : ℝ) = ((8 * k)! : ℝ) / (((4 * k)! : ℝ) ^ 2) := by
  have hcb : Nat.centralBinom (4 * k) * (4 * k)! * (4 * k)! = (8 * k)! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h8 : 2 * (4 * k) = 8 * k := by ring
    rw [h8]
    have hch := Nat.choose_mul_factorial_mul_factorial (show 4 * k ≤ 8 * k by omega)
    have hsub : 8 * k - 4 * k = 4 * k := by omega
    rw [hsub] at hch
    exact hch
  have hcb_r :
      (Nat.centralBinom (4 * k) : ℝ) * (((4 * k)! : ℝ) ^ 2) = ((8 * k)! : ℝ) := by
    exact_mod_cast (by simpa [sq, mul_assoc] using hcb)
  have hf4 : ((4 * k)! : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact eq_div_of_mul_eq hf4 hcb_r

private lemma weight_centralBinom_partfrac (k : ℕ) :
    (128 / 3 : ℝ) *
        (144 - 48 * ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) +
          15 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
            ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5))) -
          3 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
            ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) *
            ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7)))) /
      (8 * (k : ℝ) + 1) =
    5717 / (8 * (k : ℝ) + 1) - 413 / (8 * (k : ℝ) + 3) -
      45 / (8 * (k : ℝ) + 5) + 5 / (8 * (k : ℝ) + 7) := by
  have hd1 : 8 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hd3 : 8 * (k : ℝ) + 3 ≠ 0 := by positivity
  have hd5 : 8 * (k : ℝ) + 5 ≠ 0 := by positivity
  have hd7 : 8 * (k : ℝ) + 7 ≠ 0 := by positivity
  field_simp [hd1, hd3, hd5, hd7]
  ring

private lemma term_centralBinom_eq (k : ℕ) :
    (3 * (2 : ℝ) ^ 10) *
        ((1 / 72 : ℝ) *
          ((ascPochhammer ℝ (2 * k)).eval (1 / 2) * ((2 * k)! : ℝ) /
            ((ascPochhammer ℝ (2 * (2 * k))).eval (3 / 2) * (144 : ℝ) ^ k)) *
          (144 - 48 * ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) +
            15 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
              ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5))) -
            3 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
              ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) *
              ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7))))) =
      (1 / ((9 : ℝ) ^ k * (Nat.centralBinom (4 * k) : ℝ))) *
        (5717 / (8 * (k : ℝ) + 1) - 413 / (8 * (k : ℝ) + 3) -
          45 / (8 * (k : ℝ) + 5) + 5 / (8 * (k : ℝ) + 7)) := by
  rw [centralBinom_four_mul_cast, ascPochhammer_three_halves_mul_two,
    ascPochhammer_half_mul_two k, ascPochhammer_half_mul_two (2 * k)]
  have h42 : 4 * (2 * k) = 8 * k := by ring
  have h22 : 2 * (2 * k) = 4 * k := by ring
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [h42, h22, h2k_cast]
  have hf2 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : ((4 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf8 : ((8 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1 : 8 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h16k : (16 : ℝ) ^ k ≠ 0 := by positivity
  have h162k : (16 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have h144k : (144 : ℝ) ^ k ≠ 0 := by positivity
  have h9k : (9 : ℝ) ^ k ≠ 0 := by positivity
  have hpow_rel : (16 : ℝ) ^ (2 * k) * (9 : ℝ) ^ k = (16 : ℝ) ^ k * (144 : ℝ) ^ k := by
    calc
      (16 : ℝ) ^ (2 * k) * (9 : ℝ) ^ k = ((16 : ℝ) ^ 2 * 9) ^ k := by rw [pow_mul, ← mul_pow]
      _ = (16 * 144 : ℝ) ^ k := by norm_num
      _ = (16 : ℝ) ^ k * (144 : ℝ) ^ k := by rw [mul_pow]
  have hpf := weight_centralBinom_partfrac k
  have hlin1 : 4 * (2 * (k : ℝ)) + 1 = 8 * (k : ℝ) + 1 := by ring
  rw [hlin1]
  set W :=
    144 - 48 * ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) +
      15 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
        ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5))) -
      3 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
        ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) *
        ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7)))
  have hrat : (3 * (2 : ℝ) ^ 10) * ((1 / 72 : ℝ) *
      ((((4 * k)! : ℝ) / (((2 * k)! : ℝ) * (16 : ℝ) ^ k) * ((2 * k)! : ℝ)) /
        ((8 * (k : ℝ) + 1) *
            (((8 * k)! : ℝ) / (((4 * k)! : ℝ) * (16 : ℝ) ^ (2 * k))) * (144 : ℝ) ^ k)) * W) =
      (1 / ((9 : ℝ) ^ k * (((8 * k)! : ℝ) / ((4 * k)! : ℝ) ^ 2))) *
        ((128 / 3 : ℝ) * W / (8 * (k : ℝ) + 1)) := by
    field_simp [hf2, hf4, hf8, hd1, h16k, h162k, h144k, h9k]
    calc
      3 ^ 2 * (2 : ℝ) ^ 10 * (16 : ℝ) ^ (2 * k) * W * (9 : ℝ) ^ k
        = 3 ^ 2 * (2 : ℝ) ^ 10 * ((16 : ℝ) ^ (2 * k) * (9 : ℝ) ^ k) * W := by ring
      _ = 3 ^ 2 * (2 : ℝ) ^ 10 * ((16 : ℝ) ^ k * (144 : ℝ) ^ k) * W := by rw [hpow_rel]
      _ = _ := by ring
  rw [hrat, hpf]

/-- Equation (2.13): central-binomial series for $\pi$,
$$\pi \cdot 2^{10} \sqrt{3} = \sum_{k=0}^{\infty}
\frac{1}{9^k \binom{8k}{4k}}
\left(\frac{5717}{8k+1} - \frac{413}{8k+3} - \frac{45}{8k+5} + \frac{5}{8k+7}\right).$$ -/
theorem pi_mul_pow_two_sqrt_three_eq_tsum :
    Real.pi * (2 : ℝ) ^ 10 * Real.sqrt 3 =
      ∑' k : ℕ,
        (1 / ((9 : ℝ) ^ k * (Nat.centralBinom (4 * k) : ℝ))) *
          (5717 / (8 * (k : ℝ) + 1) - 413 / (8 * k + 3) -
            45 / (8 * k + 5) + 5 / (8 * k + 7)) := by
  let P : ℝ[X] := C 1 + C (1 / 3) * X
  let Q : ℝ[X] := C 144 + C (-48) * X + C 15 * X ^ 2 + C (-3) * X ^ 3
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = (144 : ℝ) - x ^ 2 * (1 - x) ^ 2 := by
    intro x _
    simp [P, Q]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_C, eval_mul, eval_X]
    linarith [hx.1]
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 * (1 - x) ^ 2 ≤ (1 / 144 : ℝ) * |(144 : ℝ)| := by
    intro x hx
    have h1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
    have h2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1])
    have habs : |(144 : ℝ)| = 144 := by norm_num
    rw [habs]
    nlinarith [pow_nonneg hx.1.le 2]
  have hacc := beta_polynomial_acceleration (a := -(1 / 2)) (b := 0) (z := 144) (r := 1 / 144)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 hbound P Q hPQ hP_ne
  rw [show P = C (1 : ℝ) + C (1 / 3 : ℝ) * X from rfl,
    integral_rpow_neg_half_eval_one_add_div_three] at hacc
  have hpref : Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
      ((144 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2)) = 1 / 72 := by
    rw [gamma_prefactor_half]; norm_num
  have hdegQ : Q.natDegree = 3 := by
    have hQeq : Q = Polynomial.C (-3) * X ^ 3 +
        (C 144 + C (-48) * X + C 15 * X ^ 2) := by
      simp [Q]; ring
    rw [hQeq, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · compute_degree!
  have hweight : ∀ k : ℕ, betaAccelWeight Q (-(1 / 2)) 0 2 2 k =
      144 - 48 * ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) +
        15 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
          ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5))) -
        3 * (((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) *
          ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) *
          ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7))) := by
    intro k
    rw [betaAccelWeight_def, hdegQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    have hc0 : Q.coeff 0 = 144 := by simp [Q]
    have hc1 : Q.coeff 1 = -48 := by simp [Q]
    have hc2 : Q.coeff 2 = 15 := by simp [Q]
    have hc3 : Q.coeff 3 = -3 := by simp [Q]
    have hg1 : (-(1 / 2 : ℝ) + (1 : ℕ) + (2 : ℝ) * k) /
        (-(1 / 2 : ℝ) + 0 + (1 : ℕ) + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        (4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 1 + 1 + (2 + 2) * (k : ℝ) ≠ 0 := by positivity
      have hd2 : 8 * (k : ℝ) + 3 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hg2 : (-(1 / 2 : ℝ) + (2 : ℕ) + (2 : ℝ) * k) /
        (-(1 / 2 : ℝ) + 0 + (2 : ℕ) + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        (4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 2 + 1 + (2 + 2) * (k : ℝ) ≠ 0 := by positivity
      have hd2 : 8 * (k : ℝ) + 5 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hg3 : (-(1 / 2 : ℝ) + (3 : ℕ) + (2 : ℝ) * k) /
        (-(1 / 2 : ℝ) + 0 + (3 : ℕ) + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        (4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7) := by
      push_cast
      have hd1 : -(1 / 2 : ℝ) + 0 + 3 + 1 + (2 + 2) * (k : ℝ) ≠ 0 := by positivity
      have hd2 : 8 * (k : ℝ) + 7 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hp1 : ∏ g ∈ Finset.Icc (1 : ℕ) 1,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * k) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        (4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3) := by
      rw [Finset.Icc_self, Finset.prod_singleton]; exact hg1
    have hp2 : ∏ g ∈ Finset.Icc (1 : ℕ) 2,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * k) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) * ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp1, hg2]
    have hp3 : ∏ g ∈ Finset.Icc (1 : ℕ) 3,
        (-(1 / 2 : ℝ) + g + (2 : ℝ) * k) /
          (-(1 / 2 : ℝ) + 0 + g + 1 + ((2 : ℝ) + (2 : ℝ)) * k) =
        ((4 * (k : ℝ) + 1) / (8 * (k : ℝ) + 3)) * ((4 * (k : ℝ) + 3) / (8 * (k : ℝ) + 5)) *
          ((4 * (k : ℝ) + 5) / (8 * (k : ℝ) + 7)) := by
      rw [Finset.prod_Icc_succ_top (by norm_num), hp2, hg3]
    rw [hc0, hc1, hc2, hc3, hp1, hp2, hp3]
    simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one]
    ring
  have hterm : ∀ k : ℕ,
      (3 * (2 : ℝ) ^ 10) *
        ((Real.Gamma (-(1 / 2 : ℝ) + 1) * Real.Gamma ((0 : ℝ) + 1) /
            ((144 : ℝ) * Real.Gamma (-(1 / 2 : ℝ) + 0 + 2))) *
          ((ascPochhammer ℝ (2 * k)).eval (-(1 / 2 : ℝ) + 1) *
              (ascPochhammer ℝ (2 * k)).eval ((0 : ℝ) + 1) /
            ((ascPochhammer ℝ ((2 + 2) * k)).eval (-(1 / 2 : ℝ) + 0 + 2) * (144 : ℝ) ^ k)) *
          betaAccelWeight Q (-(1 / 2)) 0 2 2 k) =
      (1 / ((9 : ℝ) ^ k * (Nat.centralBinom (4 * k) : ℝ))) *
        (5717 / (8 * (k : ℝ) + 1) - 413 / (8 * k + 3) -
          45 / (8 * k + 5) + 5 / (8 * k + 7)) := by
    intro k
    rw [hpref, hweight]
    have ha1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have hb1 : (0 : ℝ) + 1 = 1 := by norm_num
    have hab2 : -(1 / 2 : ℝ) + 0 + 2 = 3 / 2 := by norm_num
    have h4k : (2 + 2) * k = 2 * (2 * k) := by ring
    rw [ha1, hb1, hab2, ascPochhammer_eval_one_eq_factorial]
    conv_lhs => rw [h4k]
    exact term_centralBinom_eq k
  have hacc_scaled := congrArg ((3 * (2 : ℝ) ^ 10) * ·) hacc
  rw [← tsum_mul_left] at hacc_scaled
  simp_rw [hterm] at hacc_scaled
  calc
    Real.pi * (2 : ℝ) ^ 10 * Real.sqrt 3
      = (3 * (2 : ℝ) ^ 10) * (Real.pi * Real.sqrt 3 / 3) := by ring
    _ = _ := hacc_scaled

end Papers.arxiv_2402_08693
