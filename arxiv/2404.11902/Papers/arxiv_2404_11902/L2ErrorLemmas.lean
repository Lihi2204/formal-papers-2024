module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Differential
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.FourierDirichletKernel
public import Papers.arxiv_2404_11902.HMinus

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.ExplicitDeltaFormula
import Papers.arxiv_2404_11902.HilbertPolyaSpace
import Papers.arxiv_2404_11902.ZetaInvFourier

/-!
# Vertical Mellin Bridge and $L^1$ Integrability of $Z^{-1}F_\rho$

This module establishes the vertical Mellin inversion bridge for $Z^{-1}F_\rho$ across all
$\mathrm{Re}\,\rho < 2$ and its $L^1(\mathbb{R})$ integrability across all $\mathrm{Re}\,\rho < 1$,
used in the Section 3 error estimates of Xian-Jin Li, *"On the spectrum of a differential operator
on a Hilbert–Pólya space"* (`arXiv:2404.11902`).

## Main declarations

* `zetaInv_eigenfunctionF_mellin_data`: for every $\rho \in \mathbb{C}$ with
  $\mathrm{Re}\,\rho < 2$ and every $\sigma > \max\,\{\mathrm{Re}\,\rho, 0\}$, gives pointwise
  vertical Mellin inversion $Z^{-1}F_\rho(y) = \mathrm{mellinInv}\,\sigma\,\varphi\,y$ together
  with vertical integrability $\int_{-\infty}^\infty \|\sigma + i\tau\|^n
  \|\varphi(\sigma + i\tau)\|\,d\tau < \infty$ for every $n \in \mathbb{N}$, where
  $\varphi(s) = \widehat{\eta}(s)/(s - \rho)$.
* `integrable_zetaInv_eigenfunctionF_of_re_lt_one`: $L^1(\mathbb{R})$ integrability of
  $Z^{-1}F_\rho$ whenever $\mathrm{Re}\,\rho < 1$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Vertical Mellin Bridge and Rapid Decay for All $\mathrm{Re}\,\rho < 2$ -/

private lemma continuous_liEta_l2 : Continuous liEta := by
  rw [show liEta = _ from funext liEta_def]
  fun_prop

private lemma norm_liEta_le_inv_rpow_l2 (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖liEta y‖ ≤ C * y ^ (-(N : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay N 0
  refine ⟨max C₀ 1, by positivity, fun y hy ↦ ?_⟩
  have h := hC₀ y
  simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply, ← Real.rpow_natCast y N] at h
  rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
  exact h.trans (le_max_left C₀ 1)

private lemma norm_liEta_le_const_l2 : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ‖liEta y‖ ≤ M := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay 0 0
  refine ⟨max C₀ 1, by positivity, fun y ↦ ?_⟩
  have h := hC₀ y
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply] at h
  exact h.trans (le_max_left C₀ 1)

private lemma norm_liEta_le_sq_l2 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ‖liEta y‖ ≤ (8 * Real.pi * (Real.pi + 3 / 2)) * y ^ 2 := by
  rw [liEta_def, show Complex.exp (-Real.pi * (y : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * y ^ 2) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; rfl,
    norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hy0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsub : ‖(Real.pi : ℂ) * (y : ℂ) ^ 2 - 3 / 2‖ ≤ Real.pi + 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hy0,
      show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [Real.pi_pos, show y ^ 2 ≤ 1 by nlinarith]
  have hexp : Real.exp (-Real.pi * y ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
  calc 8 * Real.pi * y ^ 2 * ‖(Real.pi : ℂ) * (y : ℂ) ^ 2 - 3 / 2‖ * Real.exp (-Real.pi * y ^ 2)
      ≤ 8 * Real.pi * y ^ 2 * (Real.pi + 3 / 2) * 1 := by gcongr
    _ = (8 * Real.pi * (Real.pi + 3 / 2)) * y ^ 2 := by ring

private lemma norm_liEta_le_rpow_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → ‖liEta z‖ ≤ C * z ^ ((3 : ℝ) / 2) := by
  obtain ⟨M₀, _, hM₀⟩ := norm_liEta_le_const_l2
  let M₂ : ℝ := 8 * Real.pi * (Real.pi + 3 / 2)
  refine ⟨max M₀ M₂, by positivity, fun z hz ↦ ?_⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · have hpow : z ^ (2 : ℝ) ≤ z ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hz hz1 (by norm_num)
    calc ‖liEta z‖ ≤ M₂ * z ^ 2 := norm_liEta_le_sq_l2 hz.le hz1
      _ = M₂ * z ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ max M₀ M₂ * z ^ ((3 : ℝ) / 2) :=
          mul_le_mul (le_max_right _ _) hpow (Real.rpow_nonneg hz.le _) (by positivity)
  · have hpow : (1 : ℝ) ≤ z ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow hz1.le (by norm_num)
    calc ‖liEta z‖ ≤ M₀ := hM₀ z
      _ ≤ max M₀ M₂ := le_max_left _ _
      _ ≤ max M₀ M₂ * z ^ ((3 : ℝ) / 2) := le_mul_of_one_le_right (by positivity) hpow

private lemma norm_zetaInv_eigenfunctionF_le_near_zero_all {ρ : ℂ} (hρ2 : ρ.re < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ‖zetaInv (eigenfunctionF ρ) y‖ ≤ C * y ^ (-max ρ.re (-3 / 2 : ℝ)) := by
  by_cases hρ_gt : (-7 / 4 : ℝ) < ρ.re
  · have hρ_lo : -2 < ρ.re := by linarith
    have hint_eta : IntegrableOn (fun w : ℝ ↦ w ^ (ρ.re - 1) * ‖liEta w‖) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (mellinConvergent_liEta_of_gt hρ_lo).norm
        (fun w (hw : 0 < w) ↦ by simp [Complex.norm_cpow_eq_rpow_re_of_pos hw]) measurableSet_Ioi
    let I₀ : ℝ := ∫ w in Set.Ioi (0 : ℝ), w ^ (ρ.re - 1) * ‖liEta w‖
    have hnear : ∀ y : ℝ, 0 < y → ‖zetaInv (eigenfunctionF ρ) y‖ ≤ max I₀ 1 * y ^ (-ρ.re) := by
      intro y hy
      rw [zetaInv_eigenfunctionF_pos hρ2 hy]
      have hchange := MeasureTheory.integral_comp_mul_right_Ioi
        (fun w : ℝ ↦ ‖liEta w‖ * w ^ (ρ.re - 1)) (a := (1 : ℝ)) hy
      refine (norm_integral_le_integral_norm _).trans ?_
      have hrewrite : (∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖) =
          y ^ (-ρ.re) * ∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖ := by
        have h1 : (∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖) =
            y ^ (1 - ρ.re) * ∫ t in Set.Ioi (1 : ℝ), ‖liEta (t * y)‖ * (t * y) ^ (ρ.re - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp,
            Real.mul_rpow ht0.le hy.le]
          have hy_cancel : y ^ (1 - ρ.re) * y ^ (ρ.re - 1) = 1 := by
            rw [← Real.rpow_add hy]; norm_num
          calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
              = (y ^ (1 - ρ.re) * y ^ (ρ.re - 1)) * (‖liEta (t * y)‖ * t ^ (ρ.re - 1)) := by
                rw [hy_cancel, one_mul]
            _ = y ^ (1 - ρ.re) * (‖liEta (t * y)‖ * (t ^ (ρ.re - 1) * y ^ (ρ.re - 1))) := by ring
        rw [h1, hchange, one_mul, smul_eq_mul]
        have hy_pow : y ^ (1 - ρ.re) * y⁻¹ = y ^ (-ρ.re) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; congr 1; ring
        calc y ^ (1 - ρ.re) * (y⁻¹ * ∫ w in Set.Ioi y, ‖liEta w‖ * w ^ (ρ.re - 1))
            = (y ^ (1 - ρ.re) * y⁻¹) * ∫ w in Set.Ioi y, ‖liEta w‖ * w ^ (ρ.re - 1) := by ring
          _ = y ^ (-ρ.re) * ∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖ := by
              rw [hy_pow]; congr 1
              exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ mul_comm _ _
      rw [hrewrite, mul_comm (y ^ (-ρ.re))]
      have hmono : (∫ w in Set.Ioi y, w ^ (ρ.re - 1) * ‖liEta w‖) ≤ I₀ :=
        setIntegral_mono_set hint_eta
          (ae_restrict_of_forall_mem measurableSet_Ioi fun w (hw : 0 < w) ↦
            mul_nonneg (Real.rpow_nonneg hw.le _) (norm_nonneg _))
          (Filter.Eventually.of_forall fun w (hw : y < w) ↦ hy.trans hw)
      exact mul_le_mul_of_nonneg_right (hmono.trans (le_max_left I₀ 1)) (Real.rpow_nonneg hy.le _)
    obtain ⟨C₃, _, hC₃⟩ := norm_liEta_le_inv_rpow_l2 3
    have htop_bd : ∀ y : ℝ, 0 < y →
        ‖zetaInv (eigenfunctionF ρ) y‖ ≤ (C₃ / (3 - ρ.re)) * y ^ (-3 : ℝ) := by
      intro y hy
      rw [zetaInv_eigenfunctionF_pos hρ2 hy]
      have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
      refine (norm_integral_le_of_norm_le (hrpow_int.const_mul (C₃ * y ^ (-3 : ℝ)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)).trans_eq ?_
      · have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
        have h3 := hC₃ (t * y) (mul_pos ht0 hy)
        rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow ht0.le hy.le] at h3
        calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
            ≤ (C₃ * (t ^ (-3 : ℝ) * y ^ (-3 : ℝ))) * t ^ (ρ.re - 1) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
          _ = (C₃ * y ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by ring
          _ = (C₃ * y ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
              rw [← Real.rpow_add ht0]; congr 2; ring
      · rw [integral_const_mul,
          integral_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one, Real.one_rpow]
        have h1 : 3 - ρ.re ≠ 0 := by linarith
        have h2 : ρ.re - 4 + 1 ≠ 0 := by linarith
        field_simp [h1, h2]; ring
    let M : ℝ := max (max I₀ 1) (C₃ / (3 - ρ.re))
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < max I₀ 1) (le_max_left _ _)
    refine ⟨M, hM_pos, fun y hy ↦ ?_⟩
    rcases le_or_gt y 1 with hy1 | hy1
    · have hexp : -max ρ.re (-3 / 2 : ℝ) ≤ -ρ.re := by linarith [le_max_left ρ.re (-3 / 2 : ℝ)]
      exact (hnear y hy).trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hy hy1 hexp) (Real.rpow_nonneg hy.le _) hM_pos.le)
    · have hexp : (-3 : ℝ) ≤ -max ρ.re (-3 / 2 : ℝ) := by
        linarith [max_le hρ2.le (by norm_num : (-3 / 2 : ℝ) ≤ 2)]
      exact (htop_bd y hy).trans (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le hy1.le hexp) (Real.rpow_nonneg hy.le _) hM_pos.le)
  · push Not at hρ_gt
    have hmax_eq : max ρ.re (-3 / 2 : ℝ) = -3 / 2 := max_eq_right (by linarith)
    rw [hmax_eq, neg_div, neg_neg]
    obtain ⟨C, hC_pos, hC⟩ := norm_liEta_le_rpow_three_halves
    have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re + 1 / 2 < -1 by linarith) zero_lt_one
    let I : ℝ := ∫ t in Set.Ioi (1 : ℝ), t ^ (ρ.re + 1 / 2)
    refine ⟨max (C * I) 1, by positivity, fun y hy ↦ ?_⟩
    rw [zetaInv_eigenfunctionF_pos hρ2 hy]
    have hle := norm_integral_le_of_norm_le (hrpow_int.const_mul (C * y ^ ((3 : ℝ) / 2)))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : (1 : ℝ) < t) ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hnm : ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖ = ‖liEta (t * y)‖ * t ^ (ρ.re - 1) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
        have hty := hC (t * y) (mul_pos ht0 hy)
        rw [Real.mul_rpow ht0.le hy.le] at hty
        have h1 : ‖liEta (t * y)‖ * t ^ (ρ.re - 1) ≤
            (C * (t ^ ((3 : ℝ) / 2) * y ^ ((3 : ℝ) / 2))) * t ^ (ρ.re - 1) :=
          mul_le_mul_of_nonneg_right hty (Real.rpow_nonneg ht0.le _)
        have h2 : (C * (t ^ ((3 : ℝ) / 2) * y ^ ((3 : ℝ) / 2))) * t ^ (ρ.re - 1) =
            (C * y ^ ((3 : ℝ) / 2)) * (t ^ ((3 : ℝ) / 2) * t ^ (ρ.re - 1)) := by ring
        have h3 : (C * y ^ ((3 : ℝ) / 2)) * (t ^ ((3 : ℝ) / 2) * t ^ (ρ.re - 1)) =
            (C * y ^ ((3 : ℝ) / 2)) * t ^ (ρ.re + 1 / 2) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
        exact hnm ▸ (h1.trans_eq (h2.trans h3)))
    rw [integral_const_mul] at hle
    exact hle.trans (by
      rw [show C * y ^ ((3 : ℝ) / 2) * I = (C * I) * y ^ ((3 : ℝ) / 2) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))

private lemma norm_zetaInv_eigenfunctionF_le_inv_rpow_top {ρ : ℂ} (hρ2 : ρ.re < 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ‖zetaInv (eigenfunctionF ρ) y‖ ≤ C * y ^ (-(max 3 N : ℝ)) := by
  let M : ℕ := max 3 N
  have hM_ge : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 3 N
  have hM_eq : (max 3 N : ℝ) = (M : ℝ) := by simp [M]
  obtain ⟨CM, hCM_pos, hCM⟩ := norm_liEta_le_inv_rpow_l2 M
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 1 - (M : ℝ) < -1 by linarith)
    zero_lt_one
  refine ⟨CM / ((M : ℝ) - ρ.re), by exact div_pos hCM_pos (by linarith), fun y hy ↦ ?_⟩
  rw [zetaInv_eigenfunctionF_pos hρ2 hy, hM_eq]
  refine (norm_integral_le_of_norm_le (hrpow_int.const_mul (CM * y ^ (-(M : ℝ))))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)).trans_eq ?_
  · have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
    have hM_bd := hCM (t * y) (mul_pos ht0 hy)
    rw [Real.mul_rpow ht0.le hy.le] at hM_bd
    calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
        ≤ (CM * (t ^ (-(M : ℝ)) * y ^ (-(M : ℝ)))) * t ^ (ρ.re - 1) :=
          mul_le_mul_of_nonneg_right hM_bd (Real.rpow_nonneg ht0.le _)
      _ = (CM * y ^ (-(M : ℝ))) * (t ^ (-(M : ℝ)) * t ^ (ρ.re - 1)) := by ring
      _ = (CM * y ^ (-(M : ℝ))) * t ^ (ρ.re - 1 - (M : ℝ)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  · rw [integral_const_mul,
      integral_Ioi_rpow_of_lt (show ρ.re - 1 - (M : ℝ) < -1 by linarith) zero_lt_one,
      Real.one_rpow]
    have h1 : (M : ℝ) - ρ.re ≠ 0 := by linarith
    have h2 : ρ.re - 1 - (M : ℝ) + 1 ≠ 0 := by linarith
    field_simp [h1, h2]; ring

private lemma continuousOn_zetaInv_eigenfunctionF_Ioi {ρ : ℂ} (hρ2 : ρ.re < 2) :
    ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) := by
  intro y₀ (hy₀ : 0 < y₀)
  obtain ⟨a, ha0, hay₀⟩ := exists_between hy₀
  have hcongr : Set.EqOn (zetaInv (eigenfunctionF ρ))
      (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi a) :=
    fun y hy ↦ zetaInv_eigenfunctionF_pos hρ2 (ha0.trans hy)
  have hcont_at : ContinuousAt
      (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) y₀ := by
    have hball : Set.Ioi a ∈ 𝓝 y₀ := isOpen_Ioi.mem_nhds hay₀
    obtain ⟨C3, _, hC3⟩ := norm_liEta_le_inv_rpow_l2 3
    have hr3 := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
    refine continuousAt_of_dominated
      (bound := fun t : ℝ ↦ (C3 * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4)) ?_ ?_ (hr3.const_mul _) ?_
    · filter_upwards [hball] with y _
      have hcy : ContinuousOn (fun t : ℝ ↦ liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) :=
        (continuous_liEta_l2.comp (continuous_id.mul continuous_const)).continuousOn.mul
          ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
            (Set.Ioi_subset_Ioi zero_le_one))
      exact hcy.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hball] with y (hy : a < y)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hy0 : 0 < y := ha0.trans hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
      have hle := hC3 (t * y) (mul_pos ht0 hy0)
      rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow ht0.le hy0.le] at hle
      have hya : y ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ha0 hy.le (by norm_num)
      calc ‖liEta (t * y)‖ * t ^ (ρ.re - 1)
          ≤ (C3 * (t ^ (-3 : ℝ) * y ^ (-3 : ℝ))) * t ^ (ρ.re - 1) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
        _ ≤ (C3 * (t ^ (-3 : ℝ) * a ^ (-3 : ℝ))) * t ^ (ρ.re - 1) := by gcongr
        _ = (C3 * a ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by ring
        _ = (C3 * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
      exact (continuous_liEta_l2.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).mul continuousAt_const
  exact (hcont_at.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hay₀)
    (fun y hy ↦ (hcongr hy).symm))).continuousWithinAt

private lemma hasDerivAt_poly_mul_gaussian_l2 (P : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((Polynomial.derivative P -
          2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P).eval (x : ℂ) *
        Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
    simpa using (P.hasDerivAt (x : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
    have hp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Real.pi * z ^ 2))
        ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (x : ℂ) :=
      ((((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-Real.pi : ℂ)).cexp).congr_deriv
        (by dsimp only [id_eq, Pi.pow_apply]; ring)
    simpa using hp.comp_ofReal
  convert h1.mul h2 using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

private lemma exists_poly_eulerHomogOp_iterate_liEta_l2 (k : ℕ) :
    ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧ P.derivative.eval 0 = 0 ∧
      ∀ x : ℝ, (eulerHomogOp^[k] liEta) x =
        P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  induction k with
  | zero =>
    let P₀ : Polynomial ℂ :=
      8 * Polynomial.C (Real.pi : ℂ) * Polynomial.X ^ 2 *
        (Polynomial.C (Real.pi : ℂ) * Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ))
    refine ⟨P₀, by simp [P₀], ?_, fun x ↦ ?_⟩
    · simp only [P₀, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
        Polynomial.eval_zero]
      ring
    · simp only [eulerHomogOp_iterate_zero, liEta_def, P₀, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat]
  | succ k ih =>
    obtain ⟨P, hP0, hP'0, hP⟩ := ih
    let Q : Polynomial ℂ :=
      Polynomial.X * (Polynomial.derivative P - 2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P)
    refine ⟨Q, by simp [Q], ?_, fun x ↦ ?_⟩
    · simp only [Q, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat, hP0, hP'0]
      ring
    · rw [eulerHomogOp_iterate_succ, eulerHomogOp_apply, funext hP,
        (hasDerivAt_poly_mul_gaussian_l2 P x).deriv, Complex.real_smul]
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      ring

private lemma mellinConvergent_eulerHomogOp_iterate_liEta_l2 (k : ℕ) {s : ℂ} (hs : -2 < s.re) :
    MellinConvergent (eulerHomogOp^[k] liEta) s := by
  obtain ⟨P, hP0, hP'0, hP⟩ := exists_poly_eulerHomogOp_iterate_liEta_l2 k
  have hfun : eulerHomogOp^[k] liEta =
      fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := funext hP
  rw [hfun]
  have hcont : Continuous (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_poly_mul_gaussian_l2 P x).continuousAt
  have hloc : LocallyIntegrableOn
      (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (Set.Ioi 0) :=
    hcont.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0)
  let N : ℕ := Nat.ceil (max (s.re + 1) 1)
  have hN_gt : s.re < (N : ℝ) := by
    have h1 : max (s.re + 1) 1 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s.re + 1) 1]
  let gS : SchwartzMap ℝ ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ P.eval (x : ℂ)) gaussianSchwartz
  have hgS_app : ∀ x : ℝ, gS x = P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
    intro x
    have htp : Function.HasTemperateGrowth (fun t : ℝ ↦ P.eval (t : ℂ)) := by
      have hpoly : (fun t : ℝ ↦ P.eval (t : ℂ)) =
          fun t : ℝ ↦ ∑ i ∈ P.support, P.coeff i * (t : ℂ) ^ i := by
        ext t; exact Polynomial.eval_eq_sum
      rw [hpoly]
      refine Function.HasTemperateGrowth.sum fun i _ ↦ ?_
      exact (Function.HasTemperateGrowth.const (P.coeff i)).mul
        (Complex.ofRealCLM.hasTemperateGrowth.pow i)
    rw [SchwartzMap.smulLeftCLM_apply_apply htp, smul_eq_mul, gaussianSchwartz_apply]
  obtain ⟨C₀, _, hC₀⟩ := gS.decay N 0
  have htop : (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) =O[atTop]
      (· ^ (-(N : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (max C₀ 1) ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    have h := hC₀ y
    simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_zero, hgS_app, ← Real.rpow_natCast y N] at h
    rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
    exact h.trans (le_max_left C₀ 1)
  have hP_coeff0 : P.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hP_coeff1 : P.coeff 1 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hP'0
    simpa using hP'0
  have hbot : (fun x : ℝ ↦ P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) =O[𝓝[>] 0]
      (· ^ (-(-2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (∑ i ∈ P.support, ‖P.coeff i‖)
      (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun y ⟨hy0, hy1⟩ ↦ ?_)
    rw [neg_neg, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg y), norm_mul]
    have hexp_le : ‖Complex.exp (-Real.pi * (y : ℂ) ^ 2)‖ ≤ 1 := by
      rw [show -Real.pi * (y : ℂ) ^ 2 = ((-Real.pi * y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg y])
    have hP_le : ‖P.eval (y : ℂ)‖ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * y ^ 2 := by
      rw [Polynomial.eval_eq_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      have hi2 : 2 ≤ i := by
        by_contra hlt
        push Not at hlt
        interval_cases i
        · exact (Polynomial.mem_support_iff.mp hi) hP_coeff0
        · exact (Polynomial.mem_support_iff.mp hi) hP_coeff1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy0.le hy1 hi2) (norm_nonneg _)
    calc ‖P.eval (y : ℂ)‖ * ‖Complex.exp (-Real.pi * (y : ℂ) ^ 2)‖
        ≤ ‖P.eval (y : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ ≤ (∑ i ∈ P.support, ‖P.coeff i‖) * y ^ 2 := by rw [mul_one]; exact hP_le
  exact mellinConvergent_of_isBigO_rpow hloc htop hN_gt hbot hs

private lemma mellinConvergent_zetaInv_eigenfunctionF_all {ρ s : ℂ} (hρ2 : ρ.re < 2)
    (hs : max ρ.re (-3 / 2 : ℝ) < s.re) : MellinConvergent (zetaInv (eigenfunctionF ρ)) s := by
  have hloc : LocallyIntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) :=
    (continuousOn_zetaInv_eigenfunctionF_Ioi hρ2).locallyIntegrableOn measurableSet_Ioi
  obtain ⟨C₀, _, hC₀⟩ := norm_zetaInv_eigenfunctionF_le_near_zero_all hρ2
  let N : ℕ := Nat.ceil (max (s.re + 1) 3)
  have hN_s : s.re < (N : ℝ) := by
    have h1 : max (s.re + 1) 3 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (s.re + 1) 3]
  have h3_le_N : 3 ≤ N := by
    have h1 : (3 : ℝ) ≤ (N : ℝ) := (le_max_right (s.re + 1) 3).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hmaxN : (max 3 N : ℝ) = (N : ℝ) := by exact_mod_cast max_eq_right h3_le_N
  obtain ⟨CN, _, hCN⟩ := norm_zetaInv_eigenfunctionF_le_inv_rpow_top hρ2 N
  simp only [show (max 3 ↑N : ℝ) = (N : ℝ) from by exact_mod_cast max_eq_right h3_le_N] at hCN
  have htop : zetaInv (eigenfunctionF ρ) =O[atTop] (· ^ (-(N : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound CN ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact hCN y hy
  have hbot : zetaInv (eigenfunctionF ρ) =O[𝓝[>] 0] (· ^ (-max ρ.re (-3 / 2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C₀
      (Filter.Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
    exact hC₀ y hy
  exact mellinConvergent_of_isBigO_rpow hloc htop hN_s hbot hs

private lemma mellin_zetaInv_eigenfunctionF_eq_all {ρ s : ℂ} (hρ2 : ρ.re < 2)
    (hs : max ρ.re (-3 / 2 : ℝ) < s.re) :
    mellin (zetaInv (eigenfunctionF ρ)) s = mellin liEta s / (s - ρ) := by
  by_cases hρ_gt : -2 < ρ.re
  · exact mellin_zetaInv_eigenfunctionF_eq hρ_gt hρ2 (lt_of_le_of_lt (le_max_left _ _) hs)
  · push Not at hρ_gt
    have hs_gt : -2 < s.re := by linarith [le_max_right ρ.re (-3 / 2 : ℝ)]
    have hs_rho : ρ.re < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hsub_ne : s - ρ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.zero_re] at hre
      linarith
    have hcongr_lhs : mellin (zetaInv (eigenfunctionF ρ)) s =
        ∫ y in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (1 : ℝ),
          (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1)) := by
      rw [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [smul_eq_mul, zetaInv_eigenfunctionF_pos hρ2 hy, ← integral_const_mul]
    rw [hcongr_lhs]
    have hmeas_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
      rw [Measure.prod_restrict]
      have hcont : ContinuousOn
          (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (1 : ℝ)) := by
        refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
        · exact (contDiffOn_ofReal_cpow_Ioi (s - 1)).continuousOn.comp continuousOn_fst
            (fun p hp ↦ hp.1)
        · exact (continuous_liEta_l2.comp (continuous_snd.mul continuous_fst)).continuousOn
        · exact ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
            (Set.Ioi_subset_Ioi zero_le_one)).comp continuousOn_snd (fun p hp ↦ hp.2)
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (ρ.re - s.re - 1)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (show ρ.re - s.re - 1 < -1 by linarith) zero_lt_one
    have hint_prod : Integrable
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * (liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
      rw [integrable_prod_iff' hmeas_prod]
      constructor
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hscaled : IntegrableOn
            (fun y : ℝ ↦ ((t * y : ℝ) : ℂ) ^ (s - 1) • liEta (t * y)) (Set.Ioi 0) := by
          have hind : Integrable
              ((Set.Ioi (0 : ℝ)).indicator fun w : ℝ ↦ (w : ℂ) ^ (s - 1) • liEta w) :=
            (integrable_indicator_iff measurableSet_Ioi).mpr (mellinConvergent_liEta_of_gt hs_gt)
          exact (integrable_indicator_iff measurableSet_Ioi).mp
            ((hind.comp_mul_left' ht0.ne').congr (Filter.Eventually.of_forall fun y ↦ by
              by_cases hy : 0 < y
              · have hty : 0 < t * y := mul_pos ht0 hy
                dsimp only
                rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hty),
                  Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
              · have hty : ¬ 0 < t * y := fun h ↦ hy (pos_of_mul_pos_right h ht0.le)
                dsimp only
                rw [Set.indicator_of_notMem (fun h ↦ hty (Set.mem_Ioi.mp h)),
                  Set.indicator_of_notMem (fun h ↦ hy (Set.mem_Ioi.mp h))]))
        refine IntegrableOn.congr_fun (Integrable.const_mul hscaled ((t : ℂ) ^ (ρ - s)))
          (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [smul_eq_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht0.le hy.le]
        have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have ht_pow : (t : ℂ) ^ (ρ - s) * (t : ℂ) ^ (s - 1) = (t : ℂ) ^ (ρ - 1) := by
          rw [← Complex.cpow_add _ _ ht_c]; congr 1; ring
        calc (t : ℂ) ^ (ρ - s) * ((t : ℂ) ^ (s - 1) * (y : ℂ) ^ (s - 1) * liEta (t * y))
            = ((t : ℂ) ^ (ρ - s) * (t : ℂ) ^ (s - 1)) * ((y : ℂ) ^ (s - 1) * liEta (t * y)) := by
              ring
          _ = (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1)) := by rw [ht_pow]; ring
      · refine IntegrableOn.congr_fun
          (Integrable.const_mul hint_t (∫ w in Set.Ioi (0 : ℝ), w ^ (s.re - 1) * ‖liEta w‖))
          (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
        dsimp only
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hch := MeasureTheory.integral_comp_mul_left_Ioi
          (fun w : ℝ ↦ w ^ (s.re - 1) * ‖liEta w‖) (a := (0 : ℝ)) ht0
        rw [mul_zero, smul_eq_mul] at hch
        have hstep : (∫ y in Set.Ioi (0 : ℝ),
              ‖(y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))‖) =
            t ^ (ρ.re - s.re) * ∫ y in Set.Ioi (0 : ℝ), (t * y) ^ (s.re - 1) * ‖liEta (t * y)‖ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (s - 1).re = s.re - 1 by simp,
            show (ρ - 1).re = ρ.re - 1 by simp, Real.mul_rpow ht0.le hy.le]
          have ht_pow : t ^ (ρ.re - s.re) * t ^ (s.re - 1) = t ^ (ρ.re - 1) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          calc y ^ (s.re - 1) * (‖liEta (t * y)‖ * t ^ (ρ.re - 1))
              = (t ^ (ρ.re - s.re) * t ^ (s.re - 1)) * (y ^ (s.re - 1) * ‖liEta (t * y)‖) := by
                rw [ht_pow]; ring
            _ = t ^ (ρ.re - s.re) * (t ^ (s.re - 1) * y ^ (s.re - 1) * ‖liEta (t * y)‖) := by ring
        rw [hstep, hch]
        have ht_pow : t ^ (ρ.re - s.re) * t⁻¹ = t ^ (ρ.re - s.re - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1
        rw [← ht_pow]
        ring
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinner : ∀ t : ℝ, 1 < t →
        (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))) =
          (t : ℂ) ^ (ρ - s - 1) * mellin liEta s := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have h1 : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * (liEta (t * y) * (t : ℂ) ^ (ρ - 1))) =
          (t : ℂ) ^ (ρ - 1) * mellin (fun y : ℝ ↦ liEta (t * y)) s := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [h1, mellin_comp_mul_left liEta s ht0, smul_eq_mul]
      have ht_pow : (t : ℂ) ^ (ρ - 1) * (t : ℂ) ^ (-s) = (t : ℂ) ^ (ρ - s - 1) := by
        rw [← Complex.cpow_add _ _ ht_c]; congr 1; ring
      calc (t : ℂ) ^ (ρ - 1) * ((t : ℂ) ^ (-s) * mellin liEta s)
          = ((t : ℂ) ^ (ρ - 1) * (t : ℂ) ^ (-s)) * mellin liEta s := by ring
        _ = (t : ℂ) ^ (ρ - s - 1) * mellin liEta s := by rw [ht_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
    have hcpow_int : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (ρ - s - 1)) = (s - ρ)⁻¹ := by
      have hre : (ρ - s - 1).re < -1 := by simp; linarith
      have h1 := integral_Ioi_cpow_of_lt hre zero_lt_one
      rw [Complex.ofReal_one, Complex.one_cpow] at h1
      rw [h1]
      have hne : ρ - s - 1 + 1 ≠ 0 := by
        have : ρ - s - 1 + 1 = -(s - ρ) := by ring
        rw [this]; exact neg_ne_zero.mpr hsub_ne
      have h_eq : -(1 : ℂ) / (ρ - s - 1 + 1) = (s - ρ)⁻¹ := by
        field_simp [hne, hsub_ne]; ring
      exact h_eq
    rw [hcpow_int, div_eq_mul_inv, mul_comm]

private lemma exists_linearComb_eulerHomogOp_iterate_l2 {ρ : ℂ} (hρ2 : ρ.re < 2) (k : ℕ) :
    ∃ c : ℕ → ℂ, Set.EqOn (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ)))
      (fun y ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) y +
        ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) y) (Set.Ioi 0) := by
  induction k with
  | zero => exact ⟨fun _ ↦ 0, fun y _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → ℂ := fun j ↦ match j with
      | 0 => -((-ρ) ^ k)
      | j' + 1 => c j'
    refine ⟨c', fun y (hy : 0 < y) ↦ ?_⟩
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi hc hy]
    have hdf : HasDerivAt (zetaInv (eigenfunctionF ρ))
        (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ)) y :=
      hasDerivAt_zetaInv_eigenfunctionF hρ2 hy
    have hdg : ∀ j ∈ Finset.range k,
        HasDerivAt (eulerHomogOp^[j] liEta) (deriv (eulerHomogOp^[j] liEta) y) y :=
      fun j _ ↦ by
        obtain ⟨P, _, _, hP⟩ := exists_poly_eulerHomogOp_iterate_liEta_l2 j
        have hd := hasDerivAt_poly_mul_gaussian_l2 P y
        rw [show (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) =
            eulerHomogOp^[j] liEta from (funext hP).symm] at hd
        exact hd.differentiableAt.hasDerivAt
    have hd_sum : HasDerivAt
        (fun z : ℝ ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) z +
          ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) z)
        ((-ρ) ^ k * (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ)) +
          ∑ j ∈ Finset.range k, c j * deriv (eulerHomogOp^[j] liEta) y) y := by
      refine (hdf.const_mul ((-ρ) ^ k)).add ?_
      exact HasDerivAt.fun_sum fun j hj ↦ (hdg j hj).const_mul (c j)
    rw [eulerHomogOp_apply, hd_sum.deriv, Complex.real_smul]
    have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hterm1 : (y : ℂ) * ((-ρ) ^ k *
          (((-ρ) * zetaInv (eigenfunctionF ρ) y - liEta y) / (y : ℂ))) =
        (-ρ) ^ (k + 1) * zetaInv (eigenfunctionF ρ) y +
          c' 0 * (eulerHomogOp^[0] liEta) y := by
      dsimp only [c']
      rw [eulerHomogOp_iterate_zero, pow_succ]
      field_simp [hy_c]
      ring
    have hterm2 : (y : ℂ) * (∑ j ∈ Finset.range k, c j * deriv (eulerHomogOp^[j] liEta) y) =
        ∑ j ∈ Finset.range k, c' (j + 1) * (eulerHomogOp^[j + 1] liEta) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c']
      rw [eulerHomogOp_iterate_succ, eulerHomogOp_apply, Complex.real_smul]
      ring
    dsimp only
    rw [mul_add, hterm1, hterm2, Finset.sum_range_succ']
    ring

private lemma differentiableOn_eulerHomogOp_iterate_l2 {ρ : ℂ} (hρ2 : ρ.re < 2) (k : ℕ) :
    DifferentiableOn ℝ (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ))) (Set.Ioi 0) := by
  obtain ⟨c, hc⟩ := exists_linearComb_eulerHomogOp_iterate_l2 hρ2 k
  intro y (hy : 0 < y)
  have hdf : DifferentiableAt ℝ (zetaInv (eigenfunctionF ρ)) y :=
    (hasDerivAt_zetaInv_eigenfunctionF hρ2 hy).differentiableAt
  have hd_rhs : DifferentiableAt ℝ
      (fun z : ℝ ↦ (-ρ) ^ k * zetaInv (eigenfunctionF ρ) z +
        ∑ j ∈ Finset.range k, c j * (eulerHomogOp^[j] liEta) z) y := by
    refine (hdf.const_mul ((-ρ) ^ k)).add ?_
    exact DifferentiableAt.fun_sum fun j _ ↦ by
      obtain ⟨P, _, _, hP⟩ := exists_poly_eulerHomogOp_iterate_liEta_l2 j
      have hd := hasDerivAt_poly_mul_gaussian_l2 P y
      rw [show (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) =
          eulerHomogOp^[j] liEta from (funext hP).symm] at hd
      exact hd.differentiableAt.const_mul (c j)
  exact (hd_rhs.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hy) fun z hz ↦ hc hz)).differentiableWithinAt

private lemma mellinConvergent_eulerHomogOp_iterate_l2 {ρ s : ℂ} (hρ2 : ρ.re < 2)
    (hs : max ρ.re (-3 / 2 : ℝ) < s.re) (k : ℕ) :
    MellinConvergent (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ))) s := by
  obtain ⟨c, hc⟩ := exists_linearComb_eulerHomogOp_iterate_l2 hρ2 k
  have hs_gt : -2 < s.re := by linarith [le_max_right ρ.re (-3 / 2 : ℝ)]
  have hf_mc : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ((-ρ) ^ k * zetaInv (eigenfunctionF ρ) y))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun
      (Integrable.const_mul (mellinConvergent_zetaInv_eigenfunctionF_all hρ2 hs) ((-ρ) ^ k))
      (fun y _ ↦ ?_) measurableSet_Ioi
    change ((-ρ) ^ k) * ((y : ℂ) ^ (s - 1) • zetaInv (eigenfunctionF ρ) y) =
      (y : ℂ) ^ (s - 1) • (((-ρ) ^ k) * zetaInv (eigenfunctionF ρ) y)
    rw [smul_eq_mul, smul_eq_mul]; ring
  have hsum_mc : ∀ S : Finset ℕ, IntegrableOn
      (fun y : ℝ ↦ ∑ j ∈ S,
        (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)) (Set.Ioi 0) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have hj_mc : IntegrableOn
          (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)) (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun
          (Integrable.const_mul (mellinConvergent_eulerHomogOp_iterate_liEta_l2 j hs_gt) (c j))
          (fun y _ ↦ ?_) measurableSet_Ioi
        change c j * ((y : ℂ) ^ (s - 1) • (eulerHomogOp^[j] liEta) y) =
          (y : ℂ) ^ (s - 1) • (c j * (eulerHomogOp^[j] liEta) y)
        rw [smul_eq_mul, smul_eq_mul]; ring
      refine IntegrableOn.congr_fun (hj_mc.add ih) (fun y _ ↦ ?_) measurableSet_Ioi
      simp [Finset.sum_insert hj]
  refine IntegrableOn.congr_fun (hf_mc.add (hsum_mc (Finset.range k)))
    (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [hc hy, smul_add, Finset.smul_sum]

/-- Combined Mellin inversion and vertical moment integrability for $Z^{-1}F_\rho$ along every
vertical line $\mathrm{Re}\,s = \sigma > \max\,\{\mathrm{Re}\,\rho, 0\}$ when
$\mathrm{Re}\,\rho < 2$. -/
theorem zetaInv_eigenfunctionF_mellin_data {ρ : ℂ} (hρ2 : ρ.re < 2) {σ : ℝ}
    (hσ : max ρ.re 0 < σ) :
    (∀ y : ℝ, 0 < y →
      zetaInv (eigenfunctionF ρ) y =
        mellinInv σ (fun s : ℂ ↦ mellin liEta s / (s - ρ)) y) ∧
    (∀ n : ℕ, Integrable (fun τ : ℝ ↦
      ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n *
        ‖mellin liEta ((σ : ℂ) + (τ : ℂ) * Complex.I) /
          (((σ : ℂ) + (τ : ℂ) * Complex.I) - ρ)‖) volume) := by
  have hσ_max : max ρ.re (-3 / 2 : ℝ) < σ := by
    rcases le_total ρ.re (-3 / 2 : ℝ) with hρ | hρ
    · rw [max_eq_right hρ]
      exact lt_of_le_of_lt (by norm_num) ((le_max_right ρ.re 0).trans_lt hσ)
    · rw [max_eq_left hρ]
      exact lt_of_le_of_lt (le_max_left ρ.re 0) hσ
  have hσ_gt : max ρ.re (-3 / 2 : ℝ) < ((σ : ℂ)).re := by simpa using hσ_max
  let φ : ℂ → ℂ := fun s ↦ mellin liEta s / (s - ρ)
  have hpow_bd : ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ,
      ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ k * ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C := by
    intro k
    refine ⟨max (mellinL1Norm (eulerHomogOp^[k] (zetaInv (eigenfunctionF ρ))) σ) 1,
      by positivity, fun τ ↦ ?_⟩
    have hre : max ρ.re (-3 / 2 : ℝ) < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by
      simpa using hσ_max
    dsimp [φ]
    rw [← mellin_zetaInv_eigenfunctionF_eq_all hρ2 hre]
    exact (norm_pow_mul_norm_mellin_vertical_le
      (fun j _ ↦ differentiableOn_eulerHomogOp_iterate_l2 hρ2 j)
      (fun j _ ↦ mellinConvergent_eulerHomogOp_iterate_l2 hρ2 hσ_gt j)
      τ).trans (le_max_left _ _)
  have hcont_φ : Continuous (fun τ : ℝ ↦ φ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hm := continuous_mellin_vertical (mellinConvergent_zetaInv_eigenfunctionF_all hρ2 hσ_gt)
    refine hm.congr fun τ ↦ ?_
    exact mellin_zetaInv_eigenfunctionF_eq_all hρ2 (by simpa using hσ_max)
  constructor
  · intro y hy
    have hinv := mellinInv_mellin_eq_of_eulerHomogOp_two
      (differentiableOn_eulerHomogOp_iterate_l2 hρ2 0)
      (differentiableOn_eulerHomogOp_iterate_l2 hρ2 1)
      (mellinConvergent_eulerHomogOp_iterate_l2 hρ2 hσ_gt 0)
      (mellinConvergent_eulerHomogOp_iterate_l2 hρ2 hσ_gt 1)
      (mellinConvergent_eulerHomogOp_iterate_l2 hρ2 hσ_gt 2) hy
    rw [eulerHomogOp_iterate_zero] at hinv
    rw [← hinv, mellinInv, mellinInv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ : ℝ ↦ ?_)
    dsimp only
    rw [mellin_zetaInv_eigenfunctionF_eq_all hρ2 (by simpa using hσ_max)]
  · intro n
    obtain ⟨C₀, hC₀, h0⟩ := hpow_bd n
    obtain ⟨C₂, hC₂, h2⟩ := hpow_bd (n + 2)
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦
        ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n * ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖) volume :=
      (((continuous_norm.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).pow n).mul
          hcont_φ.norm).aestronglyMeasurable
    refine ((integrable_inv_one_add_sq.const_mul (C₀ + C₂)).mono' hmeas
      (Filter.Eventually.of_forall fun τ ↦ ?_))
    have hτ_le_norm : |τ| ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + (τ : ℂ) * Complex.I)
    have hsq : 1 + τ ^ 2 ≤ 1 + ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2 := by
      have : τ ^ 2 ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2 := by
        rw [← sq_abs τ]
        exact sq_le_sq' (by linarith [abs_nonneg τ, norm_nonneg ((σ : ℂ) + (τ : ℂ) * Complex.I)])
          hτ_le_norm
      linarith
    have hpos1 : 0 < 1 + τ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
      le_mul_inv_iff₀ hpos1]
    calc ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n * ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ * (1 + τ ^ 2)
        ≤ ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n * ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ *
            (1 + ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      _ = ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ n * ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ +
            ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ (n + 2) *
              ‖φ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
          rw [pow_add]; ring
      _ ≤ C₀ + C₂ := add_le_add (h0 τ) (h2 τ)

/-! ### 2. $L^1$, Zero Mean, Möbius Sum, and Equation `(3.5)` for $\mathrm{Re}\,\rho < 1$ -/

/-- For every `ρ` with `ρ.re < 1`, `zetaInv (eigenfunctionF ρ)` is integrable on `ℝ`. -/
theorem integrable_zetaInv_eigenfunctionF_of_re_lt_one {ρ : ℂ} (hρ1 : ρ.re < 1) :
    Integrable (zetaInv (eigenfunctionF ρ)) volume := by
  have hρ2 : ρ.re < 2 := by linarith
  have hcont : ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) :=
    continuousOn_zetaInv_eigenfunctionF_Ioi hρ2
  obtain ⟨C₀, _, hC₀⟩ := norm_zetaInv_eigenfunctionF_le_near_zero_all hρ2
  obtain ⟨C₃, _, hC₃⟩ := norm_zetaInv_eigenfunctionF_le_inv_rpow_top hρ2 3
  have hmax3 : (max 3 (3 : ℕ) : ℝ) = 3 := by norm_num
  have hbot : IntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ioc 0 1) := by
    have hlt1 : max ρ.re (-3 / 2 : ℝ) < 1 := max_lt hρ1 (by norm_num)
    have hint_ivl : IntervalIntegrable (fun y : ℝ ↦ C₀ * y ^ (-max ρ.re (-3 / 2 : ℝ)))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₀
    rw [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one] at hint_ivl
    refine hint_ivl.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y ⟨hy0, _⟩ ↦ hC₀ y hy0)
  have htop : IntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul
      C₃).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_)
    have h := hC₃ y (zero_lt_one.trans hy)
    rwa [show -(max 3 (3 : ℕ) : ℝ) = -3 by norm_num] at h
  have hIoi : IntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hbot.union htop
  have hIio : IntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Iio 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ zetaInv (eigenfunctionF ρ) (-x)) (Set.Iio 0) := by
      rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
      have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
      rw [hpre]
      simpa [Function.comp_def] using hIoi
    exact hcomp.congr_fun (fun x _ ↦ zetaInv_neg _ x) measurableSet_Iio
  have hIci : IntegrableOn (zetaInv (eigenfunctionF ρ)) (Set.Ici 0) := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact integrableOn_univ.mp (by rw [← Set.Iio_union_Ici]; exact hIio.union hIci)

end Papers.arxiv_2404_11902
