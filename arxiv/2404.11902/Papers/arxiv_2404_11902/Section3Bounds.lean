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

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_11902.Eigenfunction
public import Papers.arxiv_2404_11902.FourierDirichletKernel
public import Papers.arxiv_2404_11902.HMinus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Papers.arxiv_2404_11902.EigenfunctionZetaInvMellin
import Papers.arxiv_2404_11902.ExplicitDeltaFormula
import Papers.arxiv_2404_11902.HilbertPolyaSpace
import Papers.arxiv_2404_11902.L2ErrorLemmas
import Papers.arxiv_2404_11902.ZetaInvFourier

/-!
# Equation `(3.5)` Decomposition for $F_\rho$

This module formalizes the Möbius inversion, vanishing-mean, and Dirichlet error decomposition
`(3.5)` of $F_\rho$ for every $\rho \in \mathbb{C}$ with $\mathrm{Re}\,\rho < 1$, from Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`).

## Main declarations

* `fourier_dirichlet_error_decomp_eigenfunctionF`: exact Equation `(3.5)` decomposition for
  $F_\rho$ whenever $\mathrm{Re}\,\rho < 1$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Equation `(3.5)` Decomposition for $F_\rho$ ($\mathrm{Re}\,\rho < 1$) -/

private lemma norm_liEta_le_inv_rpow_sec3 (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → ‖liEta y‖ ≤ C * y ^ (-(N : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := liEtaSchwartz.decay N 0
  refine ⟨max C₀ 1, by positivity, fun y hy ↦ ?_⟩
  have h := hC₀ y
  simp only [Real.norm_eq_abs, abs_of_pos hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_zero, liEtaSchwartz_apply, ← Real.rpow_natCast y N] at h
  rw [Real.rpow_neg hy.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hy N), mul_comm]
  exact h.trans (le_max_left C₀ 1)

private lemma norm_zetaInv_eigenfunctionF_le_tail_sec3 {ρ : ℂ} (hρ2 : ρ.re < 2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y →
      ‖zetaInv (eigenfunctionF ρ) y‖ ≤ C * y ^ (-(max 3 N : ℝ)) := by
  let M : ℕ := max 3 N
  have hM_ge : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 3 N
  have hM_eq : (max 3 N : ℝ) = (M : ℝ) := by simp [M]
  obtain ⟨CM, hCM_pos, hCM⟩ := norm_liEta_le_inv_rpow_sec3 M
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 1 - (M : ℝ) < -1 by linarith)
    zero_lt_one
  refine ⟨CM / ((M : ℝ) - ρ.re), by exact div_pos hCM_pos (by linarith), fun y hy ↦ ?_⟩
  rw [zetaInv_eigenfunctionF_pos hρ2 hy, hM_eq]
  refine (norm_integral_le_of_norm_le (hrpow_int.const_mul (CM * y ^ (-(M : ℝ))))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : (1 : ℝ) < t) ↦ ?_)).trans_eq ?_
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

private lemma continuousOn_zetaInv_eigenfunctionF_Ioi_sec3 {ρ : ℂ} (hρ2 : ρ.re < 2) :
    ContinuousOn (zetaInv (eigenfunctionF ρ)) (Set.Ioi 0) := by
  intro y₀ (hy₀ : 0 < y₀)
  obtain ⟨a, ha0, hay₀⟩ := exists_between hy₀
  have hcongr : Set.EqOn (zetaInv (eigenfunctionF ρ))
      (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi a) :=
    fun y hy ↦ zetaInv_eigenfunctionF_pos hρ2 (ha0.trans hy)
  have hcont_at : ContinuousAt
      (fun y : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1)) y₀ := by
    have hball : Set.Ioi a ∈ 𝓝 y₀ := isOpen_Ioi.mem_nhds hay₀
    obtain ⟨C3, _, hC3⟩ := norm_liEta_le_inv_rpow_sec3 3
    have hr3 := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
    have hcont_li : Continuous liEta := by rw [show liEta = _ from funext liEta_def]; fun_prop
    refine continuousAt_of_dominated
      (bound := fun t : ℝ ↦ (C3 * a ^ (-3 : ℝ)) * t ^ (ρ.re - 4)) ?_ ?_ (hr3.const_mul _) ?_
    · filter_upwards [hball] with y _
      have hcy : ContinuousOn (fun t : ℝ ↦ liEta (t * y) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) :=
        (hcont_li.comp (continuous_id.mul continuous_const)).continuousOn.mul
          ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
            (Set.Ioi_subset_Ioi zero_le_one))
      exact hcy.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hball] with y (hy : a < y)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : (1 : ℝ) < t) ↦ ?_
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
      exact (hcont_li.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
        continuousAt_const
  exact (hcont_at.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hay₀)
    (fun y hy ↦ (hcongr hy).symm))).continuousWithinAt

private lemma summable_zetaInv_eigenfunctionF_mul {ρ : ℂ} (hρ2 : ρ.re < 2) {x : ℝ}
    (hx : 0 < x) : Summable (fun m : ℕ+ ↦ zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) := by
  obtain ⟨C, _, hC⟩ := norm_zetaInv_eigenfunctionF_le_tail_sec3 hρ2 3
  refine (summable_pnat_rpow_neg_two.mul_left (C * x ^ (-3 : ℝ))).of_norm_bounded fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hmx_pos : 0 < (m : ℝ) * x := mul_pos hm_pos hx
  have h1 := hC ((m : ℝ) * x) hmx_pos
  rw [show -(max 3 (3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow hm_pos.le hx.le] at h1
  have hm32 : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  calc ‖zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)‖
      ≤ C * ((m : ℝ) ^ (-3 : ℝ) * x ^ (-3 : ℝ)) := h1
    _ = C * x ^ (-3 : ℝ) * (m : ℝ) ^ (-3 : ℝ) := by ring
    _ ≤ C * x ^ (-3 : ℝ) * (m : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hm32 (by positivity)

private lemma integral_liEta_Ioi_eq_zero : (∫ w in Set.Ioi (0 : ℝ), liEta w) = 0 := by
  have heven : ∀ t : ℝ, liEta (-t) = liEta t := liEta_neg
  have hint : Integrable liEta volume := by
    refine liEtaSchwartz.integrable.congr
      (Filter.Eventually.of_forall fun x ↦ liEtaSchwartz_apply x)
  have hcos := fourier2Pi_even heven hint 0
  rw [fourier2Pi_liEta 0, liEta_zero] at hcos
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one] at hcos
  exact (mul_eq_zero.mp hcos.symm).resolve_left (by norm_num)

private lemma integral_zetaInv_eigenfunctionF_eq_zero {ρ : ℂ} (hρ1 : ρ.re < 1) :
    (∫ t : ℝ, zetaInv (eigenfunctionF ρ) t) = 0 := by
  have hρ2 : ρ.re < 2 := by linarith
  have hint := integrable_zetaInv_eigenfunctionF_of_re_lt_one hρ1
  have hcos := fourier2Pi_even (zetaInv_neg _) hint 0
  rw [fourier2Pi_zero_eq_integral] at hcos
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one] at hcos
  rw [hcos]
  suffices hIoi : (∫ y in Set.Ioi (0 : ℝ), zetaInv (eigenfunctionF ρ) y) = 0 by
    rw [hIoi, mul_zero]
  have hcongr_lhs : (∫ y in Set.Ioi (0 : ℝ), zetaInv (eigenfunctionF ρ) y) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (1 : ℝ), liEta (t * y) * (t : ℂ) ^ (ρ - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦
      zetaInv_eigenfunctionF_pos hρ2 hy
  rw [hcongr_lhs]
  have hcont_li : Continuous liEta := by rw [show liEta = _ from funext liEta_def]; fun_prop
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (1 : ℝ)) :=
      (hcont_li.comp (continuous_snd.mul continuous_fst)).continuousOn.mul
        (((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
          (Set.Ioi_subset_Ioi zero_le_one)).comp continuousOn_snd (fun p hp ↦ hp.2))
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hint_li_Ioi : IntegrableOn liEta (Set.Ioi 0) :=
    (liEtaSchwartz.integrable.congr
      (Filter.Eventually.of_forall fun x ↦ liEtaSchwartz_apply x)).integrableOn
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ (ρ.re - 2)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (show ρ.re - 2 < -1 by linarith) zero_lt_one
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ liEta (p.2 * p.1) * (p.2 : ℂ) ^ (ρ - 1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (1 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas_prod]
    constructor
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : (1 : ℝ) < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hscaled : IntegrableOn (fun y : ℝ ↦ liEta (t * y)) (Set.Ioi 0) := by
        have hind : Integrable ((Set.Ioi (0 : ℝ)).indicator liEta) volume :=
          (integrable_indicator_iff measurableSet_Ioi).mpr hint_li_Ioi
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
      exact hscaled.mul_const ((t : ℂ) ^ (ρ - 1))
    · refine IntegrableOn.congr_fun
        (Integrable.const_mul hint_t (∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖))
        (fun t (ht : (1 : ℝ) < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hch :=
        MeasureTheory.integral_comp_mul_left_Ioi (fun w : ℝ ↦ ‖liEta w‖) (a := (0 : ℝ)) ht0
      rw [mul_zero, smul_eq_mul] at hch
      have hstep : (∫ y in Set.Ioi (0 : ℝ), ‖liEta (t * y) * (t : ℂ) ^ (ρ - 1)‖) =
          t ^ (ρ.re - 1) * ∫ y in Set.Ioi (0 : ℝ), ‖liEta (t * y)‖ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp,
          mul_comm]
      rw [hstep, hch]
      have hpow : t ^ (ρ.re - 1) * t⁻¹ = t ^ (ρ.re - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
      have hcalc : t ^ (ρ.re - 1) * (t⁻¹ * ∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖) =
          (∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖) * t ^ (ρ.re - 2) := by
        calc t ^ (ρ.re - 1) * (t⁻¹ * ∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖)
            = (t ^ (ρ.re - 1) * t⁻¹) * ∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖ := by ring
          _ = (∫ w in Set.Ioi (0 : ℝ), ‖liEta w‖) * t ^ (ρ.re - 2) := by rw [hpow, mul_comm]
      exact hcalc.symm
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : (1 : ℝ) < t) ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hch := MeasureTheory.integral_comp_mul_left_Ioi liEta (a := (0 : ℝ)) ht0
  rw [mul_zero, integral_liEta_Ioi_eq_zero, smul_zero] at hch
  rw [integral_mul_const, hch, zero_mul]

private lemma tsum_zetaInv_eigenfunctionF_mul_eq {ρ : ℂ} (hρ2 : ρ.re < 2) {x : ℝ} (hx : 0 < x) :
    (∑' m : ℕ+, zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) = eigenfunctionF ρ x := by
  obtain ⟨C3, hC3_pos, hC3⟩ := norm_liEta_le_inv_rpow_sec3 3
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (show ρ.re - 4 < -1 by linarith) zero_lt_one
  let I₀ : ℝ := ∫ t in Set.Ioi (1 : ℝ), t ^ (ρ.re - 4)
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
      Real.rpow_nonneg (zero_lt_one.trans ht).le _
  have hcont_li : Continuous liEta := by rw [show liEta = _ from funext liEta_def]; fun_prop
  have h_int : ∀ m : ℕ+, IntegrableOn
      (fun t : ℝ ↦ liEta ((m : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hcont : ContinuousOn
        (fun t : ℝ ↦ liEta ((m : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)) (Set.Ioi 1) :=
      (hcont_li.comp (continuous_const.mul (continuous_id.mul continuous_const))).continuousOn.mul
        ((contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn.mono
          (Set.Ioi_subset_Ioi zero_le_one))
    refine (hrpow_int.const_mul (C3 * ((m : ℝ) * x) ^ (-3 : ℝ))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
    have h3 := hC3 ((m : ℝ) * (t * x)) (mul_pos hm_pos (mul_pos ht0 hx))
    rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow hm_pos.le (mul_pos ht0 hx).le,
      Real.mul_rpow ht0.le hx.le] at h3
    calc ‖liEta ((m : ℝ) * (t * x))‖ * t ^ (ρ.re - 1)
        ≤ (C3 * ((m : ℝ) ^ (-3 : ℝ) * (t ^ (-3 : ℝ) * x ^ (-3 : ℝ)))) * t ^ (ρ.re - 1) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
      _ = (C3 * ((m : ℝ) * x) ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by
          rw [Real.mul_rpow hm_pos.le hx.le]; ring
      _ = (C3 * ((m : ℝ) * x) ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  have h_sum_norm : Summable (fun m : ℕ+ ↦
      ∫ t in Set.Ioi (1 : ℝ), ‖liEta ((m : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)‖) := by
    refine (summable_pnat_rpow_neg_two.mul_left (C3 * x ^ (-3 : ℝ) * I₀)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr m.pos
    have hmono : (∫ t in Set.Ioi (1 : ℝ), ‖liEta ((m : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1)‖) ≤
        ∫ t in Set.Ioi (1 : ℝ), (C3 * ((m : ℝ) * x) ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
      refine setIntegral_mono_on (h_int m).norm (hrpow_int.const_mul _) measurableSet_Ioi
        fun t (ht : 1 < t) ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, show (ρ - 1).re = ρ.re - 1 by simp]
      have h3 := hC3 ((m : ℝ) * (t * x)) (mul_pos hm_pos (mul_pos ht0 hx))
      rw [show (-(3 : ℕ) : ℝ) = -3 by norm_num, Real.mul_rpow hm_pos.le (mul_pos ht0 hx).le,
        Real.mul_rpow ht0.le hx.le] at h3
      calc ‖liEta ((m : ℝ) * (t * x))‖ * t ^ (ρ.re - 1)
          ≤ (C3 * ((m : ℝ) ^ (-3 : ℝ) * (t ^ (-3 : ℝ) * x ^ (-3 : ℝ)))) * t ^ (ρ.re - 1) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
        _ = (C3 * ((m : ℝ) * x) ^ (-3 : ℝ)) * (t ^ (-3 : ℝ) * t ^ (ρ.re - 1)) := by
            rw [Real.mul_rpow hm_pos.le hx.le]; ring
        _ = (C3 * ((m : ℝ) * x) ^ (-3 : ℝ)) * t ^ (ρ.re - 4) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
    refine hmono.trans ?_
    rw [integral_const_mul, Real.mul_rpow hm_pos.le hx.le]
    have hm32 : (m : ℝ) ^ (-3 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
    calc (C3 * ((m : ℝ) ^ (-3 : ℝ) * x ^ (-3 : ℝ))) * I₀
        = (C3 * x ^ (-3 : ℝ) * I₀) * (m : ℝ) ^ (-3 : ℝ) := by ring
      _ ≤ (C3 * x ^ (-3 : ℝ) * I₀) * (m : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hm32
            (mul_nonneg (mul_nonneg hC3_pos.le (Real.rpow_nonneg hx.le _)) hI₀_nn)
  rw [show (∑' m : ℕ+, zetaInv (eigenfunctionF ρ) ((m : ℝ) * x)) =
      ∑' m : ℕ+, ∫ t in Set.Ioi (1 : ℝ), liEta ((m : ℝ) * (t * x)) * (t : ℂ) ^ (ρ - 1) from by
    refine tsum_congr fun m ↦ ?_
    rw [zetaInv_eigenfunctionF_pos hρ2 (mul_pos (Nat.cast_pos.mpr m.pos) hx)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [mul_left_comm]]
  rw [← (integral_tsum_of_summable_integral_norm h_int h_sum_norm).symm,
    eigenfunctionF_apply_pos ρ hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have htx : 0 < t * x := mul_pos (zero_lt_one.trans ht) hx
  rw [zetaOp_apply_pos htx, ← tsum_mul_right]

private lemma integrableOn_sinc_mul_sec3 {f : ℝ → ℂ} {x : ℝ}
    (hfx_int : Integrable (fun t : ℝ ↦ f (x * t))) (l : ℕ) :
    IntegrableOn (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have hcont_sinc : Continuous (fun t : ℝ ↦
      ((((2 * (l : ℝ) + 1) / Real.pi) * sincPi ((2 * (l : ℝ) + 1) * t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (contDiff_sincPi.continuous.comp
        (continuous_const.mul continuous_id)))
  have hbdd := hfx_int.mul_bdd hcont_sinc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * (l : ℝ) + 1) / Real.pi), sincPi_def,
        abs_mul, abs_of_pos Real.pi_pos]
      have hint_le : |∫ u in (0 : ℝ)..1, Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)| ≤ 1 := by
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          ((by fun_prop : Continuous fun u : ℝ ↦
            |Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)|).intervalIntegrable 0 1)
          intervalIntegrable_const (fun u _ ↦ Real.abs_cos_le_one _)
        simpa using hmono
      calc ((2 * (l : ℝ) + 1) / Real.pi) *
            (Real.pi * |∫ u in (0 : ℝ)..1, Real.cos (Real.pi * ((2 * (l : ℝ) + 1) * t) * u)|)
          ≤ ((2 * (l : ℝ) + 1) / Real.pi) * (Real.pi * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hint_le Real.pi_pos.le) (by positivity)
        _ = 2 * (l : ℝ) + 1 := by field_simp [Real.pi_ne_zero])
  refine hbdd.integrableOn.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  congr 2
  have hne : (2 * (l : ℝ) + 1) * t ≠ 0 := by positivity
  have hc_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [sincPi_eq_div hne]
  have hsin_eq : Real.sin (Real.pi * ((2 * (l : ℝ) + 1) * t)) =
      Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) := by congr 1; ring
  rw [hsin_eq]
  field_simp [ht.ne', Real.pi_ne_zero, hc_ne]

/-- Equation `(3.5)` for $F_\rho$ across all $\mathrm{Re}\,\rho < 1$:
for every $l \in \mathbb{N}$ and $x > 0$,
$$\frac{1}{x} \sum_{m=1}^l \mathfrak{F} Z^{-1}F_\rho\left(\frac{m}{x}\right)
  - \delta_{l, F_\rho}(x) - F_\rho(x) =
  \int_0^{1/2} Z^{-1}F_\rho(xt)\left(\frac{1}{\sin \pi t} - \frac{1}{\pi t}\right)
    \sin((2l+1)\pi t)\,dt
  - \int_{1/2}^\infty Z^{-1}F_\rho(xt)\frac{\sin((2l+1)\pi t)}{\pi t}\,dt
  + R(Z^{-1}F_\rho, l, x).$$ -/
theorem fourier_dirichlet_error_decomp_eigenfunctionF {ρ : ℂ} (hρ1 : ρ.re < 1) (l : ℕ)
    {x : ℝ} (hx : 0 < x) :
    (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l,
        fourier2Pi (zetaInv (eigenfunctionF ρ)) ((m : ℝ) / x)) -
      deltaF l (eigenfunctionF ρ) x - eigenfunctionF ρ x =
    (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      (zetaInv (eigenfunctionF ρ) (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ)) -
    (∫ t in Set.Ioi (1 / 2 : ℝ), zetaInv (eigenfunctionF ρ) (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
    dirichletRemainder (zetaInv (eigenfunctionF ρ)) l x := by
  have hρ2 : ρ.re < 2 := by linarith
  let f : ℝ → ℂ := zetaInv (eigenfunctionF ρ)
  have hf_int : Integrable f volume := integrable_zetaInv_eigenfunctionF_of_re_lt_one hρ1
  have hf_even : ∀ t : ℝ, f (-t) = f t := zetaInv_neg _
  have hf_zero : (∫ t : ℝ, f t) = 0 := integral_zetaInv_eigenfunctionF_eq_zero hρ1
  have hf_cont : ContinuousOn f (Set.Ioi 0) := continuousOn_zetaInv_eigenfunctionF_Ioi_sec3 hρ2
  have hf_sum : Summable (fun m : ℕ+ ↦ f ((m : ℝ) * x)) :=
    summable_zetaInv_eigenfunctionF_mul hρ2 hx
  have hfx_int : Integrable (fun t : ℝ ↦ f (x * t)) volume := hf_int.comp_mul_left' hx.ne'
  have h31 := lem3_1 hf_int hf_even hf_zero hf_cont hx l hf_sum
  have hsum_fourier :
      (∑ m ∈ Finset.Icc 1 l, fourier2Pi f ((m : ℝ) / x)) =
        ∑ m ∈ Finset.Icc 1 l,
          ∫ u : ℝ, f u * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((m : ℝ) / x : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fourier2Pi_def, Complex.ofReal_div]
  change (x : ℂ)⁻¹ * (∑ m ∈ Finset.Icc 1 l, fourier2Pi f ((m : ℝ) / x)) -
    deltaF l (eigenfunctionF ρ) x - eigenfunctionF ρ x = _
  rw [hsum_fourier, h31, tsum_zetaInv_eigenfunctionF_mul_eq hρ2 hx]
  have hsinc_int := integrableOn_sinc_mul_sec3 hfx_int l
  have hdelta_split : deltaF l (eigenfunctionF ρ) x =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
      ∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) := by
    rw [deltaF_apply_pos l (eigenfunctionF ρ) hx]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioi (1 / 2) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.2 ht2
    change (∫ t in Set.Ioi (0 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) = _
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hsinc_int.mono_set (by rw [hunion]; exact Set.subset_union_left))
      (hsinc_int.mono_set (by rw [hunion]; exact Set.subset_union_right)),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hdelta_split]
  have hdir_int : IntervalIntegrable (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ))
      volume 0 (1 / 2) := by
    have hF_dir : Integrable (fun t : ℝ ↦ f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ)) :=
      hfx_int.mul_bdd ((Complex.continuous_ofReal.comp
        (continuous_dirichletKernelSum l)).aestronglyMeasurable) (ae_of_all _ fun t ↦ by
          simpa [Complex.norm_real, Real.norm_eq_abs] using abs_dirichletKernelSum_le l t)
    refine hF_dir.intervalIntegrable.congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hne_sin : Real.sin (Real.pi * t) ≠ 0 := by
      have habs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hge := two_le_abs_sin_pi_div ht.1.ne' habs_le
      intro hzero; rw [hzero, zero_div, abs_zero] at hge; linarith
    change f (x * t) * ((dirichletKernelSum l t : ℝ) : ℂ) = _
    rw [dirichletKernelSum_def, dirichletKernel_eq l hne_sin]
  have hsinc_ivl : IntervalIntegrable (fun t : ℝ ↦ f (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))
      volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (hsinc_int.mono_set Set.Ioc_subset_Ioi_self)
  have hmid_eq :
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) -
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
        ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (f (x * t) * ((-cotPiDefect t : ℝ) : ℂ)) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub hdir_int hsinc_ivl]
    refine intervalIntegral.integral_congr_ae (ae_of_all volume fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have ht_le : |t| ≤ 1 / 2 := by rw [abs_of_pos ht.1]; exact ht.2
    rw [cotPiDefect_eq_sub ht_ne ht_le]
    push_cast
    ring
  calc (eigenfunctionF ρ x + (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainder f l x) -
        ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
        ∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) -
        eigenfunctionF ρ x
      = ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)) -
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ))) -
        (∫ t in Set.Ioi (1 / 2 : ℝ), f (x * t) *
          ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ)) +
        dirichletRemainder f l x := by ring
    _ = _ := by rw [hmid_eq]

end Papers.arxiv_2404_11902
