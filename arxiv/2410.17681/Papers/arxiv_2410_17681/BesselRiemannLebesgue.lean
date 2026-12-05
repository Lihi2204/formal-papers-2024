module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17681.BesselCoefficients

import Papers.arxiv_2410_17681.BesselZeros
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Bessel--Fourier Riemann--Lebesgue Lemma

Formalization of the order-zero Bessel--Fourier Riemann--Lebesgue lemma
and its endpoint cases (`s = 0` and `s = 1 / 2`) from Section 1 (`intro.tex`) of Acosta Babb,
*A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero*
(`arXiv:2410.17681v1`), proved under standard Lean axioms.

## Main declarations (`Papers.arxiv_2410_17681`)

* `besselJ_zero_asymptotic_error`: Hankel large-argument asymptotic error bound for `J_0`.
* `exists_two_div_besselJ_one_sq_le`: `2 / J_1(j_m)^2 ≤ C * j_m` for all `m ≥ 1`.
* `tendsto_besselFourierCoeff_div_rpow_zero`: `f_m / j_m^{1/2 + s} → 0` for `0 ≤ s ≤ 1 / 2`
  when `x^{1/2 + s} f ∈ L¹([0, 1])`.
* `tendsto_besselFourierCoeff_div_sqrt_zero`: `s = 0` specialization (`√x f ∈ L¹`).
* `tendsto_besselFourierCoeff_div_zero`: `s = 1 / 2` specialization (`x f ∈ L¹`).

## Source correspondence

From `intro.tex` (`arXiv:2410.17681v1`):
* `\label{thm:RLforBF}` — `Papers.arxiv_2410_17681.tendsto_besselFourierCoeff_div_rpow_zero`.
* Special cases (lines 80–81) —
  `Papers.arxiv_2410_17681.tendsto_besselFourierCoeff_div_sqrt_zero`,
  `Papers.arxiv_2410_17681.tendsto_besselFourierCoeff_div_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_17681

open Filter MeasureTheory Set Real
open scoped ENNReal Topology Real

/-! ### Hankel asymptotics and normalization factor bounds -/

private lemma continuous_besselJ_zero : Continuous (besselJ 0) := by
  simpa using continuous_besselJ_natCast 0

private lemma abs_besselJ_zero_le_one (x : ℝ) : |besselJ 0 x| ≤ 1 := by
  simpa using abs_besselJ_natCast_le_one 0 x

/-- Hankel large-argument asymptotic error bound for `J_0`: there exists `C ≥ 0` such that
`|J_0(x) - √(2 / (π x)) cos(x - π / 4)| ≤ C x^{-3/2}` for all `x ≥ 1`. -/
theorem besselJ_zero_asymptotic_error :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ 0 x - √(2 / (π * x)) * cos (x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 0) (by norm_num) 1
  refine ⟨C₀ + √(2 / π) * |hankelCoeff 0 1|, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcos_eq : hankelCosApprox 0 1 x =
      √(2 / (π * x)) * cos (x - π / 4) -
        √(2 / (π * x)) * sin (x - π / 4) * (hankelCoeff 0 1 * x⁻¹) := by
    rw [hankelCosApprox_def, hankelEvenPoly_succ, hankelEvenPoly_zero, hankelCoeff_zero,
      hankelOddPoly_succ, hankelOddPoly_zero, hankelPhase_def]
    simp [mul_assoc]
    ring
  have h1 : |besselJ 0 x - hankelCosApprox 0 1 x| ≤ C₀ * x ^ (-(3 / 2 : ℝ)) := by
    refine (hbd x hx).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : |√(2 / (π * x)) * sin (x - π / 4) * (hankelCoeff 0 1 * x⁻¹)| ≤
      √(2 / π) * |hankelCoeff 0 1| * x ^ (-(3 / 2 : ℝ)) := by
    have hsqrt : √(2 / (π * x)) = √(2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
        rpow_neg hx0.le, ← sqrt_eq_rpow]
    have hxp : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_neg_one x, ← rpow_add hx0]; congr 1; norm_num
    rw [hsqrt, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (rpow_nonneg hx0.le _), abs_of_pos (inv_pos.mpr hx0)]
    calc √(2 / π) * x ^ (-(1 / 2 : ℝ)) * |sin (x - π / 4)| * (|hankelCoeff 0 1| * x⁻¹)
        ≤ √(2 / π) * x ^ (-(1 / 2 : ℝ)) * 1 * (|hankelCoeff 0 1| * x⁻¹) := by
          gcongr; exact abs_sin_le_one _
      _ = √(2 / π) * |hankelCoeff 0 1| * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by ring
      _ = √(2 / π) * |hankelCoeff 0 1| * x ^ (-(3 / 2 : ℝ)) := by rw [hxp]
  rw [show besselJ 0 x - √(2 / (π * x)) * cos (x - π / 4) =
      (besselJ 0 x - hankelCosApprox 0 1 x) -
        √(2 / (π * x)) * sin (x - π / 4) * (hankelCoeff 0 1 * x⁻¹) by linarith [hcos_eq]]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma besselJ_one_asymptotic_error :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ 1 x - √(2 / (π * x)) * sin (x - π / 4)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (ν := 1) (by norm_num) 1
  refine ⟨C₁ + √(2 / π) * |hankelCoeff 1 1|, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hcos_eq : hankelCosApprox 1 1 x =
      √(2 / (π * x)) * sin (x - π / 4) -
        √(2 / (π * x)) * sin (hankelPhase 1 x) * (hankelCoeff 1 1 * x⁻¹) := by
    rw [hankelCosApprox_def, hankelEvenPoly_succ, hankelEvenPoly_zero, hankelCoeff_zero,
      hankelOddPoly_succ, hankelOddPoly_zero]
    have hph : hankelPhase 1 x = (x - π / 4) - π / 2 := by rw [hankelPhase_def]; ring
    simp only [pow_zero, one_mul, mul_zero, inv_one, zero_add, pow_one, mul_one]
    rw [hph, cos_sub_pi_div_two]
    ring
  have h1 : |besselJ 1 x - hankelCosApprox 1 1 x| ≤ C₁ * x ^ (-(3 / 2 : ℝ)) := by
    refine (hbd x hx).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h2 : |√(2 / (π * x)) * sin (hankelPhase 1 x) * (hankelCoeff 1 1 * x⁻¹)| ≤
      √(2 / π) * |hankelCoeff 1 1| * x ^ (-(3 / 2 : ℝ)) := by
    have hsqrt : √(2 / (π * x)) = √(2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
        rpow_neg hx0.le, ← sqrt_eq_rpow]
    have hxp : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_neg_one x, ← rpow_add hx0]; congr 1; norm_num
    rw [hsqrt, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (rpow_nonneg hx0.le _), abs_of_pos (inv_pos.mpr hx0)]
    calc √(2 / π) * x ^ (-(1 / 2 : ℝ)) * |sin (hankelPhase 1 x)| * (|hankelCoeff 1 1| * x⁻¹)
        ≤ √(2 / π) * x ^ (-(1 / 2 : ℝ)) * 1 * (|hankelCoeff 1 1| * x⁻¹) := by
          gcongr; exact abs_sin_le_one _
      _ = √(2 / π) * |hankelCoeff 1 1| * (x ^ (-(1 / 2 : ℝ)) * x⁻¹) := by ring
      _ = √(2 / π) * |hankelCoeff 1 1| * x ^ (-(3 / 2 : ℝ)) := by rw [hxp]
  rw [show besselJ 1 x - √(2 / (π * x)) * sin (x - π / 4) =
      (besselJ 1 x - hankelCosApprox 1 1 x) -
        √(2 / (π * x)) * sin (hankelPhase 1 x) * (hankelCoeff 1 1 * x⁻¹) by linarith [hcos_eq]]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma tendsto_besselJZero_mul_besselJ_one_sq :
    Tendsto (fun m : ℕ ↦ besselJZero m * besselJ 1 (besselJZero m) ^ 2) atTop (𝓝 (2 / π)) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := besselJ_zero_asymptotic_error
  obtain ⟨C₁, hC₁, hbd₁⟩ := besselJ_one_asymptotic_error
  have hinv_tend : Tendsto (fun m : ℕ ↦ (besselJZero m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_besselJZero_atTop
  have hm_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 1 ≤ besselJZero m :=
    (eventually_ge_atTop 1).and (tendsto_besselJZero_atTop.eventually (eventually_ge_atTop 1))
  have hcos_zero : Tendsto (fun m : ℕ ↦ cos (besselJZero m - π / 4)) atTop (𝓝 0) := by
    have hcoeff : 0 < √(2 / π) := sqrt_pos.mpr (by positivity)
    refine squeeze_zero_norm' (a := fun m : ℕ ↦ (C₀ / √(2 / π)) * (besselJZero m)⁻¹) ?_
      (by simpa using hinv_tend.const_mul (C₀ / √(2 / π)))
    filter_upwards [hm_ge1] with m ⟨hm1, hjm⟩
    have hj_pos : 0 < besselJZero m := zero_lt_one.trans_le hjm
    have h0 := hbd₀ (besselJZero m) hjm
    rw [besselJ_besselJZero hm1, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h0
    have hsqrt : √(2 / (π * besselJZero m)) = √(2 / π) * (√(besselJZero m))⁻¹ := by
      rw [show 2 / (π * besselJZero m) = (2 / π) / besselJZero m by ring,
        sqrt_div (by positivity), div_eq_mul_inv]
    have hxp : √(besselJZero m) * (besselJZero m) ^ (-(3 / 2 : ℝ)) = (besselJZero m)⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_add hj_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
        rpow_neg_one]
    have hsqrt_ne : √(besselJZero m) ≠ 0 := (sqrt_pos.mpr hj_pos).ne'
    have hmul2 : √(2 / π) * |cos (besselJZero m - π / 4)| ≤ C₀ * (besselJZero m)⁻¹ := by
      calc √(2 / π) * |cos (besselJZero m - π / 4)|
          = √(besselJZero m) *
              (√(2 / (π * besselJZero m)) * |cos (besselJZero m - π / 4)|) := by
            rw [hsqrt]; field_simp [hsqrt_ne]
        _ ≤ √(besselJZero m) * (C₀ * besselJZero m ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h0 (sqrt_nonneg _)
        _ = C₀ * (besselJZero m)⁻¹ := by rw [← hxp]; ring
    rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀' hcoeff]
    linarith
  have hsin_sq : Tendsto (fun m : ℕ ↦ sin (besselJZero m - π / 4) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - cos (besselJZero m - π / 4) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcos_zero.pow 2)
    refine h1.congr fun m ↦ ?_
    linear_combination -sin_sq_add_cos_sq (besselJZero m - π / 4)
  have hJ1_diff : Tendsto (fun m : ℕ ↦
      √(besselJZero m) * besselJ 1 (besselJZero m) -
        √(2 / π) * sin (besselJZero m - π / 4)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun m : ℕ ↦ C₁ * (besselJZero m)⁻¹) ?_
      (by simpa using hinv_tend.const_mul C₁)
    filter_upwards [hm_ge1] with m ⟨_, hjm⟩
    have hj_pos : 0 < besselJZero m := zero_lt_one.trans_le hjm
    have h1 := hbd₁ (besselJZero m) hjm
    have hsqrt : √(besselJZero m) * √(2 / (π * besselJZero m)) = √(2 / π) := by
      rw [show 2 / (π * besselJZero m) = (2 / π) / besselJZero m by ring,
        sqrt_div (by positivity), mul_div_cancel₀ _ (sqrt_pos.mpr hj_pos).ne']
    have hxp : √(besselJZero m) * (besselJZero m) ^ (-(3 / 2 : ℝ)) = (besselJZero m)⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_add hj_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
        rpow_neg_one]
    have hrew : √(besselJZero m) * |besselJ 1 (besselJZero m) -
          √(2 / (π * besselJZero m)) * sin (besselJZero m - π / 4)| =
        |√(besselJZero m) * besselJ 1 (besselJZero m) -
          √(2 / π) * sin (besselJZero m - π / 4)| := by
      nth_rw 1 [← abs_of_nonneg (sqrt_nonneg (besselJZero m))]
      rw [← abs_mul, mul_sub, ← mul_assoc, hsqrt]
    rw [Real.norm_eq_abs, ← hrew]
    calc √(besselJZero m) * |besselJ 1 (besselJZero m) -
            √(2 / (π * besselJZero m)) * sin (besselJZero m - π / 4)|
        ≤ √(besselJZero m) * (C₁ * (besselJZero m) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
      _ = C₁ * (besselJZero m)⁻¹ := by rw [← hxp]; ring
  have hJ1_sq_diff : Tendsto (fun m : ℕ ↦
      (√(besselJZero m) * besselJ 1 (besselJZero m)) ^ 2 -
        (√(2 / π) * sin (besselJZero m - π / 4)) ^ 2) atTop (𝓝 0) := by
    have hbdd_sum : ∀ᶠ m : ℕ in atTop,
        |√(besselJZero m) * besselJ 1 (besselJZero m) +
            √(2 / π) * sin (besselJZero m - π / 4)| ≤
          2 * √(2 / π) + 1 := by
      filter_upwards [hJ1_diff.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with m hm
      rw [Real.dist_eq, sub_zero] at hm
      have hs : |√(2 / π) * sin (besselJZero m - π / 4)| ≤ √(2 / π) := by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
      have ha : |√(besselJZero m) * besselJ 1 (besselJZero m)| ≤ √(2 / π) + 1 := by
        have h1 := abs_lt.mp hm
        have h2 := abs_le.mp hs
        rw [abs_le]; constructor <;> linarith
      exact (abs_add_le _ _).trans (add_le_add ha hs |>.trans_eq (by ring))
    have hprod_bound : ∀ᶠ m : ℕ in atTop,
        ‖(√(besselJZero m) * besselJ 1 (besselJZero m)) ^ 2 -
          (√(2 / π) * sin (besselJZero m - π / 4)) ^ 2‖ ≤
          (2 * √(2 / π) + 1) *
            ‖√(besselJZero m) * besselJ 1 (besselJZero m) -
              √(2 / π) * sin (besselJZero m - π / 4)‖ := by
      filter_upwards [hbdd_sum] with m hm
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_sub_sq, abs_mul]
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    refine squeeze_zero_norm' hprod_bound ?_
    simpa using hJ1_diff.norm.const_mul (2 * √(2 / π) + 1)
  have hmain_lim : Tendsto (fun m : ℕ ↦
      (√(2 / π) * sin (besselJZero m - π / 4)) ^ 2) atTop (𝓝 (2 / π)) := by
    have h : Tendsto (fun m : ℕ ↦ (2 / π) * sin (besselJZero m - π / 4) ^ 2) atTop (𝓝 (2 / π)) := by
      simpa using hsin_sq.const_mul (2 / π)
    refine h.congr fun m ↦ ?_
    rw [mul_pow, sq_sqrt (by positivity)]
  have hcomb : Tendsto (fun m : ℕ ↦ (√(besselJZero m) * besselJ 1 (besselJZero m)) ^ 2)
      atTop (𝓝 (2 / π)) := by
    simpa only [zero_add, sub_add_cancel] using hJ1_sq_diff.add hmain_lim
  refine hcomb.congr' ?_
  filter_upwards [hm_ge1] with m ⟨_, hjm⟩
  rw [mul_pow, sq_sqrt (zero_lt_one.trans_le hjm).le]

private lemma tendsto_two_div_besselJ_one_sq_mul_besselJZero :
    Tendsto (fun m : ℕ ↦ 2 / (besselJ 1 (besselJZero m) ^ 2 * besselJZero m)) atTop (𝓝 π) := by
  have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div tendsto_besselJZero_mul_besselJ_one_sq
    (by positivity)
  rw [show (2 : ℝ) / (2 / π) = π by field_simp] at hdiv
  exact hdiv.congr fun m ↦ by dsimp only [Pi.div_apply]; rw [mul_comm]

/-- Asymptotic upper bound on the Bessel--Fourier normalization factor: there exists `C > 0`
such that `2 / J_1(j_m)^2 ≤ C * j_m` for all `m ≥ 1`. -/
theorem exists_two_div_besselJ_one_sq_le :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → 2 / besselJ 1 (besselJZero m) ^ 2 ≤ C * besselJZero m := by
  have hlim := tendsto_two_div_besselJ_one_sq_mul_besselJZero
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  let K : ℝ := ∑ k ∈ Finset.Ico 1 M, 2 / (besselJ 1 (besselJZero k) ^ 2 * besselJZero k)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun k hk ↦
    div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (besselJZero_pos (Finset.mem_Ico.mp hk).1).le)
  refine ⟨max (π + 1) (K + 1), lt_max_of_lt_left (by positivity), fun m hm ↦ ?_⟩
  have hj_pos : 0 < besselJZero m := besselJZero_pos hm
  have hratio_le : 2 / (besselJ 1 (besselJZero m) ^ 2 * besselJZero m) ≤ max (π + 1) (K + 1) := by
    by_cases hmM : M ≤ m
    · have hdist := hM m hmM
      rw [Real.dist_eq, abs_lt] at hdist
      exact le_max_of_le_left (by linarith [hdist.2])
    · push Not at hmM
      have hmem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm, hmM⟩
      have hle_K := Finset.single_le_sum (f := fun k ↦
        2 / (besselJ 1 (besselJZero k) ^ 2 * besselJZero k)) (fun k hk ↦
          div_nonneg zero_le_two
            (mul_nonneg (sq_nonneg _) (besselJZero_pos (Finset.mem_Ico.mp hk).1).le)) hmem
      exact le_max_of_le_right (hle_K.trans (by linarith))
  calc 2 / besselJ 1 (besselJZero m) ^ 2
      = (2 / (besselJ 1 (besselJZero m) ^ 2 * besselJZero m)) * besselJZero m := by
        field_simp [hj_pos.ne']
    _ ≤ max (π + 1) (K + 1) * besselJZero m :=
        mul_le_mul_of_nonneg_right hratio_le hj_pos.le

/-! ### Bessel--Fourier Riemann--Lebesgue lemma -/

private lemma tendsto_integral_rpow_sub_mul_besselJ_zero_of_pos {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1 / 2) {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) :
    Tendsto (fun m : ℕ ↦ ∫ x in (0 : ℝ)..1,
        g x * ((besselJZero m * x) ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 0) (by norm_num)
  let M : ℝ := max 1 C
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hbound_y : ∀ y : ℝ, 0 < y → |y ^ (1 / 2 - s) * besselJ 0 y| ≤ M := fun y hy ↦ by
    rw [abs_mul, abs_of_nonneg (rpow_nonneg hy.le _)]
    by_cases hy1 : y ≤ 1
    · have hp : y ^ (1 / 2 - s) * |besselJ 0 y| ≤ 1 * 1 :=
        mul_le_mul (rpow_le_one hy.le hy1 (by linarith)) (abs_besselJ_zero_le_one y)
          (abs_nonneg _) zero_le_one
      exact hp.trans ((one_mul 1).trans_le (le_max_left 1 C))
    · push Not at hy1
      have hpow_le : y ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith)
      calc y ^ (1 / 2 - s) * |besselJ 0 y|
          ≤ y ^ (1 / 2 - s) * (C * y ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hbd y hy1.le) (rpow_nonneg hy.le _)
        _ = C * (y ^ (1 / 2 - s) * y ^ (-(1 / 2 : ℝ))) := by ring
        _ = C * y ^ (-s) := by rw [← rpow_add hy]; congr 2; ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le hC
        _ ≤ M := (mul_one C).symm ▸ le_max_right 1 C
  have hlim_y : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 - s) * besselJ 0 y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ C * y ^ (-s)) ?_
      (by simpa using (tendsto_rpow_neg_atTop hs).const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg hy0.le _)]
    calc y ^ (1 / 2 - s) * |besselJ 0 y|
        ≤ y ^ (1 / 2 - s) * (C * y ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbd y hy) (rpow_nonneg hy0.le _)
      _ = C * (y ^ (1 / 2 - s) * y ^ (-(1 / 2 : ℝ))) := by ring
      _ = C * y ^ (-s) := by rw [← rpow_add hy0]; congr 2; ring
  let F : ℕ → ℝ → ℝ := fun m x ↦
    g x * ((besselJZero m * x) ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x))
  have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.uIoc 0 1)) := fun m ↦ by
    rw [Set.uIoc_of_le zero_le_one]
    have hcont : ContinuousOn
        (fun x : ℝ ↦ (besselJZero m * x) ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x))
        (Set.Ioc 0 1) := by
      refine (ContinuousOn.rpow_const (continuous_const.mul continuous_id).continuousOn
        fun _ _ ↦ Or.inr (by linarith)).mul ?_
      exact (continuous_besselJ_zero.comp (continuous_const.mul continuous_id)).continuousOn
    exact hg.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioc)
  have hF_bound : ∀ m : ℕ, ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 → ‖F m x‖ ≤ M * |g x| := fun m ↦ by
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, mul_comm |g x|]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [besselJZero_zero, zero_mul, Real.besselJ_zero_zero, mul_one]
      have h0p : |(0 : ℝ) ^ (1 / 2 - s)| ≤ M := by
        by_cases h12 : (1 / 2 - s : ℝ) = 0
        · rw [h12, rpow_zero, abs_one]; exact le_max_left 1 C
        · rw [zero_rpow h12, abs_zero]; exact hM_pos.le
      exact mul_le_mul_of_nonneg_right h0p (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (hbound_y (besselJZero m * x) (mul_pos (besselJZero_pos hm) hx.1)) (abs_nonneg _)
  have hbound_int : IntervalIntegrable (fun x : ℝ ↦ M * |g x|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hg.abs.const_mul M
  have hF_lim : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 → Tendsto (fun m : ℕ ↦ F m x) atTop (𝓝 0) := by
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hmul_tend : Tendsto (fun m : ℕ ↦ besselJZero m * x) atTop atTop :=
      tendsto_besselJZero_atTop.atTop_mul_const hx.1
    simpa [F] using (hlim_y.comp hmul_tend).const_mul (g x)
  have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ M * |g x|) (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound)
    hbound_int hF_lim
  simpa only [intervalIntegral.integral_zero] using hdom

private lemma tendsto_integral_sqrt_mul_besselJ_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 1)) :
    Tendsto (fun m : ℕ ↦ ∫ x in (0 : ℝ)..1,
        g x * ((besselJZero m * x) ^ (1 / 2 : ℝ) * besselJ 0 (besselJZero m * x)))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := besselJ_zero_asymptotic_error
  let E : ℝ → ℝ := fun y ↦ y ^ (1 / 2 : ℝ) * besselJ 0 y - √(2 / π) * cos (y - π / 4)
  let M : ℝ := max (1 + √(2 / π)) C₀
  have hM_pos : 0 < M := lt_max_of_lt_left (by positivity)
  have hE_bound : ∀ y : ℝ, 0 < y → |E y| ≤ M := fun y hy ↦ by
    by_cases hy1 : y ≤ 1
    · have h1 : |y ^ (1 / 2 : ℝ) * besselJ 0 y| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (rpow_nonneg hy.le _)]
        have hp : y ^ (1 / 2 : ℝ) ≤ 1 := rpow_le_one hy.le hy1 (by norm_num)
        exact (mul_le_mul hp (abs_besselJ_zero_le_one y) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have h2 : |√(2 / π) * cos (y - π / 4)| ≤ √(2 / π) := by
        rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (le_max_left _ _)
    · push Not at hy1
      have h0 := hbd₀ y hy1.le
      have hsqrt : √y * √(2 / (π * y)) = √(2 / π) := by
        rw [show 2 / (π * y) = (2 / π) / y by ring, sqrt_div (by positivity),
          mul_div_cancel₀ _ (sqrt_pos.mpr hy).ne']
      have hxp : √y * y ^ (-(3 / 2 : ℝ)) = y⁻¹ := by
        rw [sqrt_eq_rpow, ← rpow_add hy, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
          rpow_neg_one]
      have hmul2 : |E y| ≤ C₀ * y⁻¹ := by
        calc |E y| = √y * |besselJ 0 y - √(2 / (π * y)) * cos (y - π / 4)| := by
                rw [← abs_of_nonneg (sqrt_nonneg y), ← abs_mul, mul_sub, ← mul_assoc, hsqrt]
                simp [E, sqrt_eq_rpow]
          _ ≤ √y * (C₀ * y ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h0 (sqrt_nonneg y)
          _ = C₀ * y⁻¹ := by rw [← hxp]; ring
      have hyinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1.le
      calc |E y| ≤ C₀ * y⁻¹ := hmul2
        _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hyinv hC₀
        _ ≤ M := (mul_one C₀).symm ▸ le_max_right _ _
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ C₀ * y⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C₀)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    have h0 := hbd₀ y hy
    have hsqrt : √y * √(2 / (π * y)) = √(2 / π) := by
      rw [show 2 / (π * y) = (2 / π) / y by ring, sqrt_div (by positivity),
        mul_div_cancel₀ _ (sqrt_pos.mpr hy0).ne']
    have hxp : √y * y ^ (-(3 / 2 : ℝ)) = y⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_add hy0, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
        rpow_neg_one]
    rw [Real.norm_eq_abs]
    calc |E y| = √y * |besselJ 0 y - √(2 / (π * y)) * cos (y - π / 4)| := by
            rw [← abs_of_nonneg (sqrt_nonneg y), ← abs_mul, mul_sub, ← mul_assoc, hsqrt]
            simp [E, sqrt_eq_rpow]
      _ ≤ √y * (C₀ * y ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h0 (sqrt_nonneg y)
      _ = C₀ * y⁻¹ := by rw [← hxp]; ring
  have hrem_tend : Tendsto (fun m : ℕ ↦ ∫ x in (0 : ℝ)..1, g x * E (besselJZero m * x))
      atTop (𝓝 0) := by
    have hcontE : ContinuousOn E (Set.Ioi 0) :=
      ((continuousOn_id.rpow_const (s := Set.Ioi 0) fun _ hx ↦
        Or.inl (mem_Ioi.mp hx).ne').mul continuous_besselJ_zero.continuousOn).sub (by fun_prop)
    have hmeas : ∀ m : ℕ,
        AEStronglyMeasurable (fun x : ℝ ↦ g x * E (besselJZero m * x))
          (volume.restrict (Set.uIoc 0 1)) := fun m ↦ by
      rw [Set.uIoc_of_le zero_le_one]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [besselJZero_zero, zero_mul]
        exact hg.aestronglyMeasurable.mul aestronglyMeasurable_const
      · exact hg.aestronglyMeasurable.mul
          ((hcontE.comp (continuous_const.mul continuous_id).continuousOn
            (fun x (hx : x ∈ Set.Ioc 0 1) ↦ mul_pos (besselJZero_pos hm) hx.1)
              ).aestronglyMeasurable measurableSet_Ioc)
    have hbound : ∀ m : ℕ, ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 →
        ‖g x * E (besselJZero m * x)‖ ≤ M * |g x| := fun m ↦ by
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_mul, mul_comm |g x|]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hE0 : |E 0| ≤ M := by
          have h0 : E 0 = -√(2 / π) * cos (-(π / 4)) := by simp [E]
          rw [h0, abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
          calc √(2 / π) * |cos (-(π / 4))| ≤ √(2 / π) * 1 :=
                mul_le_mul_of_nonneg_left (abs_cos_le_one _) (sqrt_nonneg _)
            _ ≤ 1 + √(2 / π) := by linarith
            _ ≤ M := le_max_left _ _
        simp only [besselJZero_zero, zero_mul]
        exact mul_le_mul_of_nonneg_right hE0 (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right
          (hE_bound (besselJZero m * x) (mul_pos (besselJZero_pos hm) hx.1)) (abs_nonneg _)
    have hlim_pt : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 1 →
        Tendsto (fun m : ℕ ↦ g x * E (besselJZero m * x)) atTop (𝓝 0) := by
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      simpa using (hE_lim.comp (tendsto_besselJZero_atTop.atTop_mul_const hx.1)).const_mul (g x)
    have hbint : IntervalIntegrable (fun x : ℝ ↦ M * |g x|) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hg.abs.const_mul M)
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ M * |g x|) (Eventually.of_forall hmeas) (Eventually.of_forall hbound)
        hbint hlim_pt
  have hcos_tend : Tendsto (fun m : ℕ ↦
      ∫ x in (0 : ℝ)..1, g x * (√(2 / π) * cos (besselJZero m * x - π / 4))) atTop (𝓝 0) := by
    let G : ℝ → ℂ := (Set.Ioc 0 1).indicator fun x ↦ (g x : ℂ)
    have hRL := Real.tendsto_integral_exp_smul_cocompact G
    have hfreq : Tendsto (fun m : ℕ ↦ -(besselJZero m / (2 * π))) atTop (cocompact ℝ) :=
      (tendsto_neg_atTop_atBot.comp (tendsto_besselJZero_atTop.atTop_div_const two_pi_pos)
        ).mono_right atBot_le_cocompact
    have hcomp := (hRL.comp hfreq).const_mul (√(2 / π) * Complex.exp (-Complex.I * (π / 4)))
    rw [mul_zero] at hcomp
    have hre_lim : Tendsto (fun m : ℕ ↦
        ((√(2 / π) * Complex.exp (-Complex.I * (π / 4))) *
          ∫ v : ℝ, Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) • G v).re)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp hcomp
    refine hre_lim.congr fun m ↦ ?_
    have hint_G : Integrable (fun v : ℝ ↦
        (√(2 / π) * Complex.exp (-Complex.I * (π / 4))) *
          (Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) • G v)) volume := by
      have hG_int : Integrable G volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr hg.ofReal
      refine Integrable.const_mul ?_ _
      refine (hG_int.bdd_mul (c := 1) (f := fun v : ℝ ↦
          (Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) : ℂ))
          ?_ (Eventually.of_forall fun v ↦ ?_)).congr (Eventually.of_forall fun v ↦ ?_)
      · simp only [Real.fourierChar_apply]
        fun_prop
      · rw [Circle.norm_coe]
      · simp [Circle.smul_def, mul_comm]
    have hre_comm :
        ((√(2 / π) * Complex.exp (-Complex.I * (π / 4))) *
          ∫ v : ℝ, Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) • G v).re =
          ∫ v : ℝ, ((√(2 / π) * Complex.exp (-Complex.I * (π / 4))) *
            (Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) • G v)).re := by
      rw [← integral_const_mul]
      exact (Complex.reCLM.integral_comp_comm hint_G).symm
    rw [hre_comm]
    have hind : (fun v : ℝ ↦ ((√(2 / π) * Complex.exp (-Complex.I * (π / 4))) *
        (Real.fourierChar (-(v * -(besselJZero m / (2 * π)))) • G v)).re) =
        (Set.Ioc 0 1).indicator fun v : ℝ ↦ g v * (√(2 / π) * cos (besselJZero m * v - π / 4)) := by
      ext v
      by_cases hv : v ∈ Set.Ioc 0 1
      · simp only [G, Set.indicator_of_mem hv, Circle.smul_def,
          Real.fourierChar_apply, smul_eq_mul]
        have hexp : Complex.exp (-Complex.I * ((π : ℂ) / 4)) *
            Complex.exp (((2 * π * -(v * -(besselJZero m / (2 * π))) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((besselJZero m * v - π / 4 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          field_simp [pi_ne_zero]
          ring
        have hmul : (√(2 / π) : ℂ) * Complex.exp (-Complex.I * ((π : ℂ) / 4)) *
            (Complex.exp (((2 * π * -(v * -(besselJZero m / (2 * π))) : ℝ) : ℂ) * Complex.I) *
              (g v : ℂ)) =
            ((√(2 / π) * g v : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * ((π : ℂ) / 4)) *
                Complex.exp
                  (((2 * π * -(v * -(besselJZero m / (2 * π))) : ℝ) : ℂ) * Complex.I)) := by
          push_cast; ring
        rw [hmul, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        ring
      · simp [G, Set.indicator_of_notMem hv]
    rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]
  have hadd := hrem_tend.add hcos_tend
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hcontE : ContinuousOn E (Set.Ioi 0) :=
    ((continuousOn_id.rpow_const (s := Set.Ioi 0) fun _ hx ↦
      Or.inl (mem_Ioi.mp hx).ne').mul continuous_besselJ_zero.continuousOn).sub (by fun_prop)
  have h1 : IntervalIntegrable (fun x : ℝ ↦ g x * E (besselJZero m * x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (hg.abs.const_mul M).mono' (hg.aestronglyMeasurable.mul
      ((hcontE.comp (continuous_const.mul continuous_id).continuousOn
        (fun x (hx : x ∈ Set.Ioc 0 1) ↦ mul_pos (besselJZero_pos hm) hx.1)
          ).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm |g x|]
    exact mul_le_mul_of_nonneg_right
      (hE_bound (besselJZero m * x) (mul_pos (besselJZero_pos hm) hx.1)) (abs_nonneg _)
  have h2 : IntervalIntegrable
      (fun x : ℝ ↦ g x * (√(2 / π) * cos (besselJZero m * x - π / 4))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (hg.abs.const_mul (√(2 / π))).mono' (hg.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ ↦ √(2 / π) * cos (besselJZero m * x - π / 4)
        ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_comm |g x|]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sqrt_nonneg _)
      (abs_cos_le_one _)) (abs_nonneg _)
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [E]
  ring

/-- **Bessel--Fourier Riemann--Lebesgue lemma**: for `0 ≤ s ≤ 1 / 2` and any function `f : ℝ → ℝ`
such that `x ↦ x ^ (1 / 2 + s) * f x` is integrable on `[0, 1]`, the normalized order-zero
Bessel--Fourier coefficients satisfy `f_m / j_m ^ (1 / 2 + s) → 0` as `m → ∞`. -/
theorem tendsto_besselFourierCoeff_div_rpow_zero {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun x ↦ x ^ (1 / 2 + s) * f x) (Set.Icc 0 1)) :
    Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / (besselJZero m) ^ (1 / 2 + s))
      atTop (𝓝 0) := by
  have hg : IntegrableOn (fun x ↦ x ^ (1 / 2 + s) * f x) (Set.Ioc 0 1) :=
    hf.mono_set Ioc_subset_Icc_self
  have hJ_int : Tendsto (fun m : ℕ ↦
      ∫ x in (0 : ℝ)..1, (x ^ (1 / 2 + s) * f x) *
        ((besselJZero m * x) ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x))) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa only [add_zero, sub_zero] using tendsto_integral_sqrt_mul_besselJ_zero hg
    · exact tendsto_integral_rpow_sub_mul_besselJ_zero_of_pos hs_pos hs1 hg
  have hprod := tendsto_two_div_besselJ_one_sq_mul_besselJZero.mul hJ_int
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [besselFourierCoeff_def]
  have hj_pos : 0 < besselJZero m := besselJZero_pos hm
  have hint_eq :
      (besselJZero m) ^ (1 / 2 - s) *
          (∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x) =
        ∫ x in (0 : ℝ)..1, (x ^ (1 / 2 + s) * f x) *
          ((besselJZero m * x) ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    rw [mul_rpow hj_pos.le hx0.le]
    have hxp : x ^ (1 / 2 + s) * x ^ (1 / 2 - s) = x := by
      rw [← rpow_add hx0]; ring_nf; rw [rpow_one]
    calc (besselJZero m) ^ (1 / 2 - s) * (f x * besselJ 0 (besselJZero m * x) * x)
        = (besselJZero m) ^ (1 / 2 - s) *
            (f x * besselJ 0 (besselJZero m * x) * (x ^ (1 / 2 + s) * x ^ (1 / 2 - s))) := by
          rw [hxp]
      _ = (x ^ (1 / 2 + s) * f x) *
            ((besselJZero m) ^ (1 / 2 - s) * x ^ (1 / 2 - s) * besselJ 0 (besselJZero m * x)) := by
          ring
  have hj_comb : (besselJZero m)⁻¹ * (besselJZero m) ^ (1 / 2 - s) =
      ((besselJZero m) ^ (1 / 2 + s))⁻¹ := by
    rw [← rpow_neg_one, ← rpow_add hj_pos, ← rpow_neg hj_pos.le]
    congr 1; ring
  rw [← hint_eq]
  calc (2 / (besselJ 1 (besselJZero m) ^ 2 * besselJZero m)) *
        ((besselJZero m) ^ (1 / 2 - s) *
          ∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x)
      = (2 / besselJ 1 (besselJZero m) ^ 2 *
          ∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x) *
          ((besselJZero m)⁻¹ * (besselJZero m) ^ (1 / 2 - s)) := by ring
    _ = (2 / besselJ 1 (besselJZero m) ^ 2 *
          ∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x) /
          (besselJZero m) ^ (1 / 2 + s) := by rw [hj_comb, ← div_eq_mul_inv]

/-- Special case `s = 0` of the Bessel--Fourier Riemann--Lebesgue lemma: if `√x * f x` is
integrable on `[0, 1]`, then `f_m / √j_m → 0` as `m → ∞`. -/
theorem tendsto_besselFourierCoeff_div_sqrt_zero {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ √x * f x) (Set.Icc 0 1)) :
    Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / √(besselJZero m)) atTop (𝓝 0) := by
  have hf' : IntegrableOn (fun x ↦ x ^ (1 / 2 + (0 : ℝ)) * f x) (Set.Icc 0 1) := by
    simpa [sqrt_eq_rpow] using hf
  have h := tendsto_besselFourierCoeff_div_rpow_zero (s := 0) le_rfl (by norm_num) hf'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  simp [sqrt_eq_rpow]

/-- Special case `s = 1 / 2` of the Bessel--Fourier Riemann--Lebesgue lemma: if `x * f x` is
integrable on `[0, 1]`, then `f_m / j_m → 0` as `m → ∞`. -/
theorem tendsto_besselFourierCoeff_div_zero {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ x * f x) (Set.Icc 0 1)) :
    Tendsto (fun m : ℕ ↦ besselFourierCoeff f m / besselJZero m) atTop (𝓝 0) := by
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hf' : IntegrableOn (fun x ↦ x ^ (1 / 2 + (1 / 2 : ℝ)) * f x) (Set.Icc 0 1) := by
    simpa only [h1, rpow_one] using hf
  have h := tendsto_besselFourierCoeff_div_rpow_zero (s := 1 / 2) (by norm_num) le_rfl hf'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  rw [h1, rpow_one]

end Papers.arxiv_2410_17681

end
