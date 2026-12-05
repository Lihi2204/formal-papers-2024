module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.RadialIntegrals
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Density

/-!
# Exact False-Alarm Integrals via Incomplete Gamma and Laplace Variables

This module derives the exact radial integral, upper incomplete Gamma, regularized incomplete
Gamma, and Laplace-method integral representations for the false-alarm probability $P_F$ and
$1 - P_F$ from Section 4.2 of Fahs, Abou-Faycal, and Issa (`arXiv:2408.06269v1`).

## Main declarations

* `Papers.«arxiv-2408.06269».one_sub_pFalseAlarm_eq_radial_integral`: radial integral formula for
  $1 - P_F$.
* `Papers.«arxiv-2408.06269».one_sub_pFalseAlarm_eq_gamma_integral`,
  `Papers.«arxiv-2408.06269».one_sub_pFalseAlarm_eq_regularizedUpperGamma`,
  `Papers.«arxiv-2408.06269».pFalseAlarm_eq_regularizedUpperGamma`: regularized upper incomplete
  Gamma formulas for $1 - P_F$ and $P_F$.
* `Papers.«arxiv-2408.06269».one_sub_pFalseAlarm_eq_laplace_integral`,
  `Papers.«arxiv-2408.06269».pFalseAlarm_eq_laplace_integral`: Laplace-method integral formulas
  `\eqref{eq:changevarLap}` for $1 - P_F$ and $P_F$.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.2 (`\label{sec:or}`), Eq. `\eqref{eq:changevarLap}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

/-- Radial integral formula for `1 - P_F` when `0 < η ≤ η_max`. -/
theorem one_sub_pFalseAlarm_eq_radial_integral {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    1 - pFalseAlarm n σ γ η =
      (2 / ((xiParam σ γ) ^ n * Real.Gamma ((n : ℝ) / 2))) *
        ∫ r in Real.sqrt (max 0 (rootR1Sq n (xiParam σ γ) η))..
            Real.sqrt (max 0 (rootR2Sq n (xiParam σ γ) η)),
          r ^ (n - 1) * Real.exp (-r ^ 2 / (xiParam σ γ) ^ 2) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hσs : 0 < ξ / Real.sqrt 2 := by positivity
  rw [pFalseAlarm_eq_scaled n hσ hγ η, one_sub_pFalseAlarm_eq]
  by_cases hr2 : rootR2Sq n ξ η < 0
  · have hr1 : rootR1Sq n ξ η < 0 := lt_of_le_of_lt (rootR1Sq_le_rootR2Sq n hξ hη₀ hη) hr2
    rw [lrtAcceptGaussian_scaled_eq_empty_of_neg n hξ hη₀ hη hr2, measureReal_empty,
      max_eq_left hr1.le, max_eq_left hr2.le, Real.sqrt_zero,
      intervalIntegral.integral_same, mul_zero]
  · push Not at hr2
    let a := Real.sqrt (max 0 (rootR1Sq n ξ η))
    let b := Real.sqrt (max 0 (rootR2Sq n ξ η))
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hab : a ≤ b := Real.sqrt_le_sqrt (max_le (le_max_left 0 _)
      ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _)))
    have hdens := gaussianLaw_eq_withDensity n hσs
    have hS := lrtAcceptGaussian_scaled_eq_annulus n hξ hη₀ hη hr2
    have hS_meas : MeasurableSet (lrtAcceptGaussian n (ξ / Real.sqrt 2) 1 η) :=
      measurableSet_lrtAcceptGaussian n _ 1 η
    rw [hdens, TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun y ↦ gaussianPDF_nonneg n (ξ / Real.sqrt 2) y) hS_meas
        (measurable_gaussianPDF n (ξ / Real.sqrt 2)).aemeasurable,
      hS]
    let c : ℝ := (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹
    have hg_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ gaussianPDF n (ξ / Real.sqrt 2) y) =
        fun y ↦ c * Real.exp (-‖y‖ ^ 2 / ξ ^ 2) := by
      ext y; exact gaussianPDF_scaled_eq n hξ y
    rw [hg_eq]
    have hg_meas : Measurable (fun r : ℝ ↦ c * Real.exp (-r ^ 2 / ξ ^ 2)) := by fun_prop
    have hg_cont : ContinuousOn (fun r : ℝ ↦ c * Real.exp (-r ^ 2 / ξ ^ 2)) (Icc a b) :=
      (continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const
        (ξ ^ 2)))).continuousOn
    rw [setIntegral_radial_Icc hn ha hab hg_meas hg_cont]
    have hint_eq : (∫ r in a..b, r ^ (n - 1) * (c * Real.exp (-r ^ 2 / ξ ^ 2))) =
        c * ∫ r in a..b, r ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hint_eq, ← mul_assoc]
    congr 1
    dsimp [c]
    have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpin : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
    change (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (Real.pi ^ ((n : ℝ) / 2) * ξ ^ n)⁻¹ =
      2 / (ξ ^ n * Real.Gamma ((n : ℝ) / 2))
    field_simp [hgn, hpin, hξ.ne']

/-- Incomplete-Gamma integral formula for `1 - P_F` when `0 < η ≤ η_max`. -/
theorem one_sub_pFalseAlarm_eq_gamma_integral {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    1 - pFalseAlarm n σ γ η =
      (Real.Gamma ((n : ℝ) / 2))⁻¹ *
        ∫ t in (max 0 (rootR1Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2)..
            (max 0 (rootR2Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2),
          t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  rw [one_sub_pFalseAlarm_eq_radial_integral hn hσ hγ hη₀ hη]
  let a := Real.sqrt (max 0 (rootR1Sq n ξ η))
  let b := Real.sqrt (max 0 (rootR2Sq n ξ η))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (max_le (le_max_left 0 _)
    ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _)))
  let f : ℝ → ℝ := fun r ↦ r ^ 2 / ξ ^ 2
  let f' : ℝ → ℝ := fun r ↦ 2 * r / ξ ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t)
  have hf_cont : ContinuousOn f [[a, b]] :=
    ((continuous_pow 2).div_const (ξ ^ 2)).continuousOn
  have hf_deriv : ∀ r ∈ Ioo (min a b) (max a b), HasDerivAt f (f' r) r := fun r _ ↦ by
    have hpow := (hasDerivAt_pow 2 r).div_const (ξ ^ 2)
    convert hpow using 1
    simp [f']
  have hf'_nn : ∀ r ∈ Ioo (min a b) (max a b), 0 ≤ f' r := fun r hr ↦ by
    rw [min_eq_left hab, max_eq_right hab] at hr
    have hr0 : 0 ≤ r := ha.trans hr.1.le
    dsimp [f']
    positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
    hf_cont hf_deriv hf'_nn
  simp only [Function.comp_def] at hsub
  have hIoc_eq : EqOn (fun r : ℝ ↦ (2 / (ξ ^ n * Real.Gamma ((n : ℝ) / 2))) *
        (r ^ (n - 1) * Real.exp (-r ^ 2 / ξ ^ 2)))
      (fun r : ℝ ↦ (Real.Gamma ((n : ℝ) / 2))⁻¹ * (f' r • g (f r))) (Ioc a b) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
    dsimp [f, f', g]
    have hpow : (r ^ 2 / ξ ^ 2) ^ ((n : ℝ) / 2 - 1) =
        r ^ (n - 1) * r⁻¹ * (ξ ^ n)⁻¹ * ξ ^ 2 := by
      have hdiv : r ^ 2 / ξ ^ 2 = (r / ξ) ^ 2 := by ring
      rw [hdiv, ← Real.rpow_natCast (r / ξ) 2, ← Real.rpow_mul (div_nonneg hr_pos.le hξ.le)]
      have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2 - 1) = ((n - 1 : ℕ) : ℝ) - 1 := by
        norm_num; rw [Nat.cast_pred hn]; ring
      rw [hexp, Real.rpow_sub (div_pos hr_pos hξ), Real.rpow_one, Real.rpow_natCast,
        div_pow, pow_sub₀ _ hξ.ne' hn]
      field_simp [hr_pos.ne', hξ.ne']
    have hexp_eq : Real.exp (-(r ^ 2 / ξ ^ 2)) = Real.exp (-r ^ 2 / ξ ^ 2) := by
      congr 1; ring
    rw [hpow, hexp_eq]
    have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hgn, hr_pos.ne', hξ.ne']
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    setIntegral_congr_fun measurableSet_Ioc hIoc_eq, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, hsub]
  have hfa : f a = max 0 (rootR1Sq n ξ η) / ξ ^ 2 := by
    dsimp [f, a]; rw [Real.sq_sqrt (le_max_left 0 _)]
  have hfb : f b = max 0 (rootR2Sq n ξ η) / ξ ^ 2 := by
    dsimp [f, b]; rw [Real.sq_sqrt (le_max_left 0 _)]
  rw [hfa, hfb]

/-- Regularized upper incomplete Gamma formula for `1 - P_F` when `0 < η ≤ η_max`. -/
theorem one_sub_pFalseAlarm_eq_regularizedUpperGamma {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    1 - pFalseAlarm n σ γ η =
      Real.regularizedUpperGamma ((n : ℝ) / 2)
          (max 0 (rootR1Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2) -
        Real.regularizedUpperGamma ((n : ℝ) / 2)
          (max 0 (rootR2Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hle : max 0 (rootR1Sq n ξ η) / ξ ^ 2 ≤ max 0 (rootR2Sq n ξ η) / ξ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ξ)
    exact max_le (le_max_left 0 _) ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _))
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t))
      (Ioi (max 0 (rootR1Sq n ξ η) / ξ ^ 2)) volume := by
    simpa only [one_mul] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) / 2) (c := 1)
        (by positivity) zero_lt_one (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
  rw [one_sub_pFalseAlarm_eq_gamma_integral hn hσ hγ hη₀ hη,
    ← intervalIntegral.integral_Ioi_sub_Ioi hint hle]
  have hi1 : ∫ t in Ioi (max 0 (rootR1Sq n ξ η) / ξ ^ 2),
      t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) =
      Real.upperIncompleteGamma ((n : ℝ) / 2) (max 0 (rootR1Sq n ξ η) / ξ ^ 2) := by
    simpa [one_mul, Real.rpow_neg] using
      Real.integral_Ioi_rpow_mul_exp_neg_mul ((n : ℝ) / 2) zero_lt_one
        (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
  have hi2 : ∫ t in Ioi (max 0 (rootR2Sq n ξ η) / ξ ^ 2),
      t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) =
      Real.upperIncompleteGamma ((n : ℝ) / 2) (max 0 (rootR2Sq n ξ η) / ξ ^ 2) := by
    simpa [one_mul, Real.rpow_neg] using
      Real.integral_Ioi_rpow_mul_exp_neg_mul ((n : ℝ) / 2) zero_lt_one
        (div_nonneg (le_max_left 0 _) (sq_nonneg ξ))
  rw [hi1, hi2]
  simp only [Real.regularizedUpperGamma_def, show (0 : ℝ) < (n : ℝ) / 2 by positivity, ↓reduceIte]
  ring

/-- Regularized upper incomplete Gamma formula for `P_F` when `0 < η ≤ η_max`. -/
theorem pFalseAlarm_eq_regularizedUpperGamma {n : ℕ} (hn : 1 ≤ n) {σ γ η : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    pFalseAlarm n σ γ η =
      1 - Real.regularizedUpperGamma ((n : ℝ) / 2)
          (max 0 (rootR1Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2) +
        Real.regularizedUpperGamma ((n : ℝ) / 2)
          (max 0 (rootR2Sq n (xiParam σ γ) η) / (xiParam σ γ) ^ 2) := by
  linarith [one_sub_pFalseAlarm_eq_regularizedUpperGamma hn hσ hγ hη₀ hη]

/-- Laplace-method change-of-variables formula `\eqref{eq:changevarLap}` for `1 - P_F`. -/
theorem one_sub_pFalseAlarm_eq_laplace_integral {n : ℕ} (hn : 3 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    1 - pFalseAlarm n σ γ η =
      (((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ∫ x in (2 * max 0 (rootR1Sq n (xiParam σ γ) η) / ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2)))..
            (2 * max 0 (rootR2Sq n (xiParam σ γ) η) / ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2))),
          Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x)) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hm : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  have hn1 : 1 ≤ n := by omega
  rw [one_sub_pFalseAlarm_eq_gamma_integral hn1 hσ hγ hη₀ hη]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ ↦ t ^ m * Real.exp (-t)) (c := m) hm.ne'
    (a := 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)))
    (b := 2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)))
  have ha_eq : m * (2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))) =
      max 0 (rootR1Sq n ξ η) / ξ ^ 2 := by
    dsimp [m]; have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [this, hξ.ne']
  have hb_eq : m * (2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))) =
      max 0 (rootR2Sq n ξ η) / ξ ^ 2 := by
    dsimp [m]; have : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [this, hξ.ne']
  rw [ha_eq, hb_eq, smul_eq_mul] at hcomp
  have ht : ∫ t in (max 0 (rootR1Sq n ξ η) / ξ ^ 2)..(max 0 (rootR2Sq n ξ η) / ξ ^ 2),
      t ^ m * Real.exp (-t) =
      m * ∫ x in (2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)))..
          (2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))),
        (m * x) ^ m * Real.exp (-(m * x)) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have hi_eq : ∫ t in (max 0 (rootR1Sq n ξ η) / ξ ^ 2)..(max 0 (rootR2Sq n ξ η) / ξ ^ 2),
      t ^ m * Real.exp (-t) =
      m ^ ((n : ℝ) / 2) *
        ∫ x in (2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)))..
            (2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))),
          Real.exp (m * (Real.log x - x)) := by
    rw [ht, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have ha0 : 0 ≤ 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)) := by
      have : 0 ≤ (n : ℝ) - 2 := by linarith
      positivity
    have hab0 : 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)) ≤
        2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2)) := by
      have : 0 ≤ (n : ℝ) - 2 := by linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (max_le (le_max_left 0 _)
            ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _))) zero_le_two)
        (by positivity)
    rw [intervalIntegral.integral_of_le hab0, intervalIntegral.integral_of_le hab0]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
    have hpow : (m * x) ^ m = m ^ m * x ^ m := Real.mul_rpow hm.le hx0.le
    have hxpow : x ^ m * Real.exp (-(m * x)) = Real.exp (m * (Real.log x - x)) := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
    have hmpow : m * m ^ m = m ^ ((n : ℝ) / 2) := by
      have : (n : ℝ) / 2 = 1 + m := by dsimp [m]; ring
      rw [this, Real.rpow_add hm, Real.rpow_one]
    rw [hpow]
    calc
      m * (m ^ m * x ^ m * Real.exp (-(m * x)))
        = (m * m ^ m) * (x ^ m * Real.exp (-(m * x))) := by ring
      _ = m ^ ((n : ℝ) / 2) * Real.exp (m * (Real.log x - x)) := by rw [hmpow, hxpow]
  rw [hi_eq]
  change (Real.Gamma ((n : ℝ) / 2))⁻¹ * (m ^ ((n : ℝ) / 2) * _) =
      m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) * _
  ring

private lemma integrableOn_exp_laplace {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))) (Ioi a) volume := by
  have hm : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t))
      (Ioi (m * a)) volume := by
    simpa only [one_mul] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) / 2) (c := 1)
        (by positivity) zero_lt_one (mul_nonneg hm.le ha)
  have hint_mx : IntegrableOn (fun x : ℝ ↦ (m * x) ^ m * Real.exp (-(m * x))) (Ioi a) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ t ^ m * Real.exp (-t)) a hm).mpr hint_t
  refine IntegrableOn.congr_fun (hint_mx.const_mul (m ^ (-m))) ?_ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := lt_of_le_of_lt ha hx
  have h1 : (m * x) ^ m = m ^ m * x ^ m := Real.mul_rpow hm.le hx0.le
  have h2 : x ^ m * Real.exp (-(m * x)) = Real.exp (m * (Real.log x - x)) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
  have h3 : m ^ (-m) * m ^ m = 1 := by
    rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
  dsimp only
  rw [h1, ← mul_assoc, ← mul_assoc, h3, one_mul, h2]

private lemma integral_Ioi_exp_laplace {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in Ioi a, Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x)) =
      ((n : ℝ) / 2 - 1) ^ (-(n : ℝ) / 2) *
        Real.upperIncompleteGamma ((n : ℝ) / 2) (((n : ℝ) / 2 - 1) * a) := by
  have hm : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  have hcongr : EqOn (fun x : ℝ ↦ Real.exp (m * (Real.log x - x)))
      (fun x : ℝ ↦ m ^ (-m) * ((m * x) ^ m * Real.exp (-(m * x)))) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have h1 : (m * x) ^ m = m ^ m * x ^ m := Real.mul_rpow hm.le hx0.le
    have h2 : x ^ m * Real.exp (-(m * x)) = Real.exp (m * (Real.log x - x)) := by
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
    have h3 : m ^ (-m) * m ^ m = 1 := by
      rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
    dsimp only
    rw [h1, ← mul_assoc, ← mul_assoc, h3, one_mul, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ t ^ m * Real.exp (-t)) a hm, smul_eq_mul]
  have hi : ∫ t in Ioi (m * a), t ^ m * Real.exp (-t) =
      Real.upperIncompleteGamma ((n : ℝ) / 2) (m * a) := by
    simpa [m, one_mul] using
      Real.integral_Ioi_rpow_mul_exp_neg_mul ((n : ℝ) / 2) zero_lt_one (mul_nonneg hm.le ha)
  rw [hi, ← mul_assoc]
  congr 1
  have hinv : m⁻¹ = m ^ (-1 : ℝ) := (Real.rpow_neg_one m).symm
  rw [hinv, ← Real.rpow_add hm]
  congr 1
  dsimp [m]
  ring

/-- Laplace-method integral representation for `P_F` when `3 ≤ n` and `0 < η ≤ η_max`. -/
theorem pFalseAlarm_eq_laplace_integral {n : ℕ} (hn : 3 ≤ n) {σ γ η : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) (hη₀ : 0 < η) (hη : η ≤ etaMax n (xiParam σ γ)) :
    pFalseAlarm n σ γ η =
      (((n : ℝ) / 2 - 1) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        ((∫ x in (0 : ℝ)..(2 * max 0 (rootR1Sq n (xiParam σ γ) η) /
            ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2))),
            Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))) +
          ∫ x in Ioi (2 * max 0 (rootR2Sq n (xiParam σ γ) η) /
              ((xiParam σ γ) ^ 2 * ((n : ℝ) - 2))),
            Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))) := by
  let ξ := xiParam σ γ
  have hξ : 0 < ξ := xiParam_pos hσ hγ
  have hm : 0 < (n : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  let m : ℝ := (n : ℝ) / 2 - 1
  let x1 : ℝ := 2 * max 0 (rootR1Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
  let x2 : ℝ := 2 * max 0 (rootR2Sq n ξ η) / (ξ ^ 2 * ((n : ℝ) - 2))
  have hx1 : 0 ≤ x1 := by
    have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
    positivity
  have hx12 : x1 ≤ x2 := by
    have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (max_le (le_max_left 0 _)
          ((rootR1Sq_le_rootR2Sq n hξ hη₀ hη).trans (le_max_right 0 _))) zero_le_two)
      (by positivity)
  have hint0 := integrableOn_exp_laplace hn 0 le_rfl
  have hint1 := integrableOn_exp_laplace hn x1 hx1
  have hsplit : (∫ x in (0 : ℝ)..x1, Real.exp (m * (Real.log x - x))) +
      (∫ x in x1..x2, Real.exp (m * (Real.log x - x))) +
      ∫ x in Ioi x2, Real.exp (m * (Real.log x - x)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (m * (Real.log x - x)) := by
    change (∫ x in (0 : ℝ)..x1, Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))) +
        (∫ x in x1..x2, Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))) +
        ∫ x in Ioi x2, Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (((n : ℝ) / 2 - 1) * (Real.log x - x))
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hint0 hx1,
      ← intervalIntegral.integral_Ioi_sub_Ioi hint1 hx12]
    ring
  have htot : (m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
      ∫ x in Ioi (0 : ℝ), Real.exp (m * (Real.log x - x)) = 1 := by
    rw [integral_Ioi_exp_laplace hn 0 le_rfl, mul_zero,
      Real.upperIncompleteGamma_zero_right (by positivity)]
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    have hpow : m ^ ((n : ℝ) / 2) * m ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hm, hexp, Real.rpow_zero]
    have hgam : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    calc
      (m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * (m ^ (-(n : ℝ) / 2) *
          Real.Gamma ((n : ℝ) / 2))
        = (m ^ ((n : ℝ) / 2) * m ^ (-(n : ℝ) / 2)) *
            (Real.Gamma ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) := by ring
      _ = 1 := by rw [hpow, div_self hgam, mul_one]
  have h1sub := one_sub_pFalseAlarm_eq_laplace_integral hn hσ hγ hη₀ hη
  linarith [congrArg (fun z ↦ (m ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * z) hsplit]

end Papers.arxiv_2408_06269
