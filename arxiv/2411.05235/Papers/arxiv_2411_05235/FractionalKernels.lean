module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaputoComparison

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Beta Kernels, Bielecki Bounds, and Weakly Singular Fubini Identities

Provides integrability, Bielecki weighted Beta-kernel estimates, weakly singular Fubini swap
identities, and power-bound Riemann–Liouville integrability criteria used to establish
`C¹((0, T))` regularity and convex chain inequalities for Caputo IVP solutions.

## Main declarations

* `Papers.arxiv_2411_05235.bielecki_beta_kernel_bound`
* `Papers.arxiv_2411_05235.fubini_sub_rpow_left`
* `Papers.arxiv_2411_05235.fubini_sub_rpow_right`
* `Papers.arxiv_2411_05235.riemannLiouvilleIntegrable_of_abs_le_rpow`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2411_05235

/-! ### 1. Fractional Kernel Integrability, Scaling, and Bielecki Estimates -/

section KernelHelpers

lemma integrableOn_rpow_sub_one_Ioo {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 t) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint).mono_set Ioo_subset_Ioc_self

lemma integral_rpow_sub_one_Ioo {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, s ^ (α - 1) = t ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1))]
  simp [Real.zero_rpow hα.ne', show α - 1 + 1 = α by ring]

lemma integrableOn_one_sub_rpow_Ioo_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ r) (Ioo 0 1) := by
  have hc := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ r) volume 0 1 := by
    simpa using (hc.comp_sub_left 1).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).mono_set
    Ioo_subset_Ioc_self

lemma integrableOn_beta_kernel_Ioo_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1)) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ τ ^ (α - 1)) (Ioo 0 1) :=
    integrableOn_rpow_sub_one_Ioo hα zero_le_one
  have h2 : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (α - 1)) (Ioo 0 1) :=
    integrableOn_one_sub_rpow_Ioo_one (by linarith)
  have hdom : IntegrableOn (fun τ : ℝ ↦ (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) + τ ^ (α - 1)))
      (Ioo 0 1) := (h2.add h1).const_mul _
  refine hdom.mono' ?_ ?_
  · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
      (continuousOn_id.rpow_const ?_)).aestronglyMeasurable measurableSet_Ioo
    · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
    · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have h1τ0 : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos h1τ0 _).le
    have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ0 _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 hp2)]
    have h2eq : (1 / 2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (1 - α) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rcases le_or_gt τ (1 / 2) with hle | hgt
    · have hpow : (1 - τ) ^ (α - 1) ≤ (2 : ℝ) ^ (1 - α) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)).trans_eq h2eq
      calc (1 - τ) ^ (α - 1) * τ ^ (α - 1)
          ≤ (2 : ℝ) ^ (1 - α) * τ ^ (α - 1) := mul_le_mul_of_nonneg_right hpow hp2
        _ ≤ (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) + τ ^ (α - 1)) := by
            gcongr; linarith
    · have hpow : τ ^ (α - 1) ≤ (2 : ℝ) ^ (1 - α) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hgt.le (by linarith)).trans_eq h2eq
      calc (1 - τ) ^ (α - 1) * τ ^ (α - 1)
          ≤ (1 - τ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left hpow hp1
        _ = (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) + (0 : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) + τ ^ (α - 1)) := by gcongr

lemma integrableOn_rl_beta_kernel_Ioo_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (-α) * τ ^ (α - 1)) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ τ ^ (α - 1)) (Ioo 0 1) :=
    integrableOn_rpow_sub_one_Ioo hα zero_le_one
  have h2 : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ (-α)) (Ioo 0 1) :=
    integrableOn_one_sub_rpow_Ioo_one (by linarith)
  have hdom : IntegrableOn (fun τ : ℝ ↦
      ((2 : ℝ) ^ α + (2 : ℝ) ^ (1 - α)) * ((1 - τ) ^ (-α) + τ ^ (α - 1))) (Ioo 0 1) :=
    (h2.add h1).const_mul _
  refine hdom.mono' ?_ ?_
  · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
      (continuousOn_id.rpow_const ?_)).aestronglyMeasurable measurableSet_Ioo
    · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
    · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have h1τ0 : 0 < 1 - τ := sub_pos.mpr hτ.2
    have hp1 : 0 ≤ (1 - τ) ^ (-α) := (Real.rpow_pos_of_pos h1τ0 _).le
    have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ0 _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 hp2)]
    rcases le_or_gt τ (1 / 2) with hle | hgt
    · have hpow : (1 - τ) ^ (-α) ≤ (1 / 2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
      have h2eq : (1 / 2 : ℝ) ^ (-α) = (2 : ℝ) ^ α := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      calc (1 - τ) ^ (-α) * τ ^ (α - 1)
          ≤ (2 : ℝ) ^ α * τ ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (hpow.trans_eq h2eq) hp2
        _ ≤ ((2 : ℝ) ^ α + (2 : ℝ) ^ (1 - α)) * ((1 - τ) ^ (-α) + τ ^ (α - 1)) := by
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - α) := by positivity
            nlinarith
    · have hpow : τ ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hgt.le (by linarith)
      have h2eq : (1 / 2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (1 - α) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      calc (1 - τ) ^ (-α) * τ ^ (α - 1)
          ≤ (1 - τ) ^ (-α) * (2 : ℝ) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left (hpow.trans_eq h2eq) hp1
        _ ≤ ((2 : ℝ) ^ α + (2 : ℝ) ^ (1 - α)) * ((1 - τ) ^ (-α) + τ ^ (α - 1)) := by
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ α := by positivity
            nlinarith

lemma integral_Ioo_eq_mul_integral_Ioo_one {t : ℝ} (ht : 0 < t) (h : ℝ → ℝ) :
    ∫ s in Ioo 0 t, h s = t * ∫ τ in Ioo 0 1, h (t * τ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) h ht.ne'
  simp only [mul_zero, mul_one] at hcomp
  rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private lemma rpow_le_exp_of_nonneg {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy : 0 ≤ y) :
    y ^ α ≤ Real.exp y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (Real.rpow_le_one hy hy1 hα0).trans (Real.one_le_exp hy)
  · calc y ^ α ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hα1
      _ = y := Real.rpow_one y
      _ ≤ y + 1 := by linarith
      _ ≤ Real.exp y := Real.add_one_le_exp y

lemma bielecki_beta_kernel_bound {α lam t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    t ^ α * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
        Real.exp (-lam * t * (1 - τ)) ≤
      ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Real.zero_rpow hα.ne', zero_mul]
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    positivity
  · have hker_int : IntegrableOn
        (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ)))
        (Ioo 0 1) := by
      refine (integrableOn_beta_kernel_Ioo_one hα hα1).mono' ?_ ?_
      · have hexp_c : Continuous (fun τ : ℝ ↦ Real.exp (-lam * t * (1 - τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        refine ((((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
          (continuousOn_id.rpow_const ?_)).mul hexp_c.continuousOn).aestronglyMeasurable
          measurableSet_Ioo
        · rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
        · rintro τ ⟨hτ0, _⟩; exact Or.inl hτ0.ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
        have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos h1τ _).le
        have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
        have harg : -lam * t * (1 - τ) ≤ 0 := by
          rw [show -lam * t * (1 - τ) = -(lam * t * (1 - τ)) by ring]
          exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam.le ht_pos.le) h1τ.le)
        have hexp : Real.exp (-lam * t * (1 - τ)) ≤ 1 := Real.exp_le_one_iff.mpr harg
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (mul_nonneg hp1 hp2) hexp
    have h1_int : IntegrableOn (fun τ : ℝ ↦ τ ^ (α - 1) * Real.exp (-lam * t / 2)) (Ioo 0 1) :=
      (integrableOn_rpow_sub_one_Ioo hα zero_le_one).mul_const _
    have h2_int : IntegrableOn
        (fun τ : ℝ ↦ (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))) (Ioo 0 1) := by
      refine (integrableOn_one_sub_rpow_Ioo_one (r := α - 1) (by linarith)).mono' ?_ ?_
      · have hexp_c : Continuous (fun τ : ℝ ↦ Real.exp (-lam * t * (1 - τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
          hexp_c.continuousOn).aestronglyMeasurable measurableSet_Ioo
        rintro τ ⟨_, hτ1⟩; exact Or.inl (sub_pos.mpr hτ1).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
        have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos h1τ _).le
        have harg : -lam * t * (1 - τ) ≤ 0 := by
          rw [show -lam * t * (1 - τ) = -(lam * t * (1 - τ)) by ring]
          exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam.le ht_pos.le) h1τ.le)
        have hexp : Real.exp (-lam * t * (1 - τ)) ≤ 1 := Real.exp_le_one_iff.mpr harg
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right hp1 hexp
    have hmono : ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) ≤
        (2 : ℝ) ^ (1 - α) * ((∫ τ in Ioo 0 1, τ ^ (α - 1) * Real.exp (-lam * t / 2)) +
          (∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)))) := by
      rw [← integral_add h1_int h2_int, ← integral_const_mul]
      refine setIntegral_mono_on hker_int ((h1_int.add h2_int).const_mul _) measurableSet_Ioo
        fun τ hτ ↦ ?_
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
      have hp1 : 0 ≤ (1 - τ) ^ (α - 1) := (Real.rpow_pos_of_pos h1τ _).le
      have hp2 : 0 ≤ τ ^ (α - 1) := (Real.rpow_pos_of_pos hτ.1 _).le
      have h2eq : (1 / 2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (1 - α) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rcases le_or_gt τ (1 / 2) with hle | hgt
      · have hpow : (1 - τ) ^ (α - 1) ≤ (2 : ℝ) ^ (1 - α) :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)).trans_eq h2eq
        have hlt_exp : -lam * t * (1 - τ) ≤ -lam * t / 2 := by
          have hlamt : 0 ≤ lam * t := mul_nonneg hlam.le ht_pos.le
          have h12 : (1 / 2 : ℝ) ≤ 1 - τ := by linarith
          have hm : lam * t * (1 / 2 : ℝ) ≤ lam * t * (1 - τ) :=
            mul_le_mul_of_nonneg_left h12 hlamt
          linarith
        have hexp : Real.exp (-lam * t * (1 - τ)) ≤ Real.exp (-lam * t / 2) :=
          Real.exp_le_exp.mpr hlt_exp
        have hbd1 : (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) ≤
            (2 : ℝ) ^ (1 - α) * (τ ^ (α - 1) * Real.exp (-lam * t / 2)) := by
          calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ))
              ≤ (2 : ℝ) ^ (1 - α) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) := by gcongr
            _ ≤ (2 : ℝ) ^ (1 - α) * τ ^ (α - 1) * Real.exp (-lam * t / 2) := by gcongr
            _ = (2 : ℝ) ^ (1 - α) * (τ ^ (α - 1) * Real.exp (-lam * t / 2)) := by ring
        have hnn2 : 0 ≤ (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))) :=
          by positivity
        linarith
      · have hpow : τ ^ (α - 1) ≤ (2 : ℝ) ^ (1 - α) :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hgt.le (by linarith)).trans_eq h2eq
        have hbd2 : (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) ≤
            (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))) := by
          calc (1 - τ) ^ (α - 1) * τ ^ (α - 1) * Real.exp (-lam * t * (1 - τ))
              ≤ (1 - τ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) * Real.exp (-lam * t * (1 - τ)) := by gcongr
            _ = (2 : ℝ) ^ (1 - α) * ((1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))) := by ring
        have hnn1 : 0 ≤ (2 : ℝ) ^ (1 - α) * (τ ^ (α - 1) * Real.exp (-lam * t / 2)) :=
          by positivity
        linarith
    have hterm1 : t ^ α * ∫ τ in Ioo 0 1, τ ^ (α - 1) * Real.exp (-lam * t / 2) ≤
        (2 : ℝ) ^ α / α * lam ^ (-α) := by
      rw [integral_mul_const, integral_rpow_sub_one_Ioo hα zero_le_one, Real.one_rpow, one_div]
      have hrpow := rpow_le_exp_of_nonneg hα.le hα1.le (by positivity : 0 ≤ lam * t / 2)
      have hmul : t ^ α * Real.exp (-lam * t / 2) ≤ (2 : ℝ) ^ α * lam ^ (-α) := by
        rw [show -lam * t / 2 = -(lam * t / 2) by ring, Real.exp_neg]
        have h1 : (lam * t / 2) ^ α = (lam ^ α * t ^ α) / (2 : ℝ) ^ α := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hlam.le ht_pos.le]
        rw [h1, div_le_iff₀ (by positivity)] at hrpow
        rw [mul_comm, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
        have hlam_inv : lam ^ (-α) = (lam ^ α)⁻¹ := Real.rpow_neg hlam.le α
        calc t ^ α ≤ (2 : ℝ) ^ α * Real.exp (lam * t / 2) / lam ^ α :=
              (le_div_iff₀ (Real.rpow_pos_of_pos hlam _)).mpr (by linarith)
          _ = (2 : ℝ) ^ α * lam ^ (-α) * Real.exp (lam * t / 2) := by
              rw [hlam_inv, div_eq_mul_inv]; ring
      calc t ^ α * (α⁻¹ * Real.exp (-lam * t / 2))
          = α⁻¹ * (t ^ α * Real.exp (-lam * t / 2)) := by ring
        _ ≤ α⁻¹ * ((2 : ℝ) ^ α * lam ^ (-α)) := by gcongr
        _ = (2 : ℝ) ^ α / α * lam ^ (-α) := by rw [div_eq_mul_inv]; ring
    have hterm2 : t ^ α * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) ≤
        Real.Gamma α * lam ^ (-α) := by
      have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hsub : ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) =
          t ^ (-α) * Real.exp (-lam * t) *
            ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) := by
        have hs := integral_Ioo_eq_mul_integral_Ioo_one ht_pos
          (fun s ↦ (t - s) ^ (α - 1) * Real.exp (lam * s))
        have hcongr : ∫ τ in Ioo 0 1, (t - t * τ) ^ (α - 1) * Real.exp (lam * (t * τ)) =
            t ^ (α - 1) * Real.exp (lam * t) *
              ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
          rw [show t - t * τ = t * (1 - τ) by ring, Real.mul_rpow ht_pos.le h1τ.le,
            show lam * (t * τ) = lam * t + -lam * t * (1 - τ) by ring, Real.exp_add]
          ring
        rw [hs, hcongr]
        have hpow : t ^ (-α) * (t * t ^ (α - 1)) = 1 := by
          nth_rw 2 [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
            show -α + (1 + (α - 1)) = 0 by ring, Real.rpow_zero]
        have hexp1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
          rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
        calc ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))
            = (t ^ (-α) * (t * t ^ (α - 1))) * (Real.exp (-lam * t) * Real.exp (lam * t)) *
                ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)) := by
              rw [hpow, hexp1, one_mul, one_mul]
          _ = t ^ (-α) * Real.exp (-lam * t) *
                (t * (t ^ (α - 1) * Real.exp (lam * t) *
                  ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)))) := by
              ring
      rw [hsub]
      have hinv := ODE.inv_gamma_mul_integral_rpow_mul_exp_le hα hlam ht_pos.le
      have hint_le : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s) ≤
          Real.Gamma α * (lam ^ (-α) * Real.exp (lam * t)) :=
        (inv_mul_le_iff₀ hG).mp hinv
      have htpow : t ^ α * t ^ (-α) = 1 := by
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      have hexp1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
      calc t ^ α * (t ^ (-α) * Real.exp (-lam * t) *
              ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (lam * s))
          ≤ t ^ α * (t ^ (-α) * Real.exp (-lam * t) *
              (Real.Gamma α * (lam ^ (-α) * Real.exp (lam * t)))) := by gcongr
        _ = (t ^ α * t ^ (-α)) * (Real.exp (-lam * t) * Real.exp (lam * t)) *
              (Real.Gamma α * lam ^ (-α)) := by ring
        _ = Real.Gamma α * lam ^ (-α) := by
              rw [htpow, hexp1, one_mul, one_mul]
    calc t ^ α * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * τ ^ (α - 1) *
            Real.exp (-lam * t * (1 - τ))
        ≤ t ^ α * ((2 : ℝ) ^ (1 - α) *
            ((∫ τ in Ioo 0 1, τ ^ (α - 1) * Real.exp (-lam * t / 2)) +
              (∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ))))) := by
          gcongr
      _ = (2 : ℝ) ^ (1 - α) *
            ((t ^ α * ∫ τ in Ioo 0 1, τ ^ (α - 1) * Real.exp (-lam * t / 2)) +
              (t ^ α * ∫ τ in Ioo 0 1, (1 - τ) ^ (α - 1) * Real.exp (-lam * t * (1 - τ)))) := by
          ring
      _ ≤ (2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α * lam ^ (-α) + Real.Gamma α * lam ^ (-α)) := by
          gcongr
      _ = ((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ α / α + Real.Gamma α)) * lam ^ (-α) := by ring

lemma integrableOn_sub_rpow_Ioo {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo a t) := by
  have hc := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t - a) hp
  have hint : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ p) volume a t := by
    simpa [sub_sub_cancel] using (hc.comp_sub_left t).symm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hint).mono_set Ioo_subset_Ioc_self

lemma integral_sub_rpow_Ioo_left {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    ∫ s in Ioo a t, (t - s) ^ p = (t - a) ^ (p + 1) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u ^ p) t
    (a := a) (b := t)
  rw [sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl hp)]
  simp [Real.zero_rpow hp1]

lemma integral_sub_rpow_Ioo_right {p a t : ℝ} (hp : -1 < p) (hat : a ≤ t) :
    ∫ s in Ioo a t, (s - a) ^ p = (t - a) ^ (p + 1) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]
  have hp1 : p + 1 ≠ 0 := by linarith
  have hcomp := intervalIntegral.integral_comp_sub_right (f := fun u : ℝ ↦ u ^ p) a
    (a := a) (b := t)
  rw [sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl hp)]
  simp [Real.zero_rpow hp1]

lemma integrableOn_sub_rpow_mul_rpow_Ioo {p q t : ℝ} (hp : -1 < p) (hq : -1 < q)
    (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ p * s ^ q) (Ioo 0 t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ q) (Ioo 0 t) := by
    simpa using integrableOn_rpow_sub_one_Ioo (α := q + 1) (by linarith) ht
  have h2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ p) (Ioo 0 t) :=
    integrableOn_sub_rpow_Ioo hp ht
  let Cp : ℝ := (t / 2) ^ p + t ^ p
  let Cq : ℝ := (t / 2) ^ q + t ^ q
  have hdom : IntegrableOn (fun s : ℝ ↦ Cp * s ^ q + Cq * (t - s) ^ p) (Ioo 0 t) :=
    (h1.const_mul Cp).add (h2.const_mul Cq)
  refine hdom.mono' ?_ ?_
  · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
      (continuousOn_id.rpow_const ?_)).aestronglyMeasurable measurableSet_Ioo
    · rintro s ⟨_, hst⟩; exact Or.inl (sub_pos.mpr hst).ne'
    · rintro s ⟨hs0, _⟩; exact Or.inl hs0.ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hp_nn : 0 ≤ (t - s) ^ p := (Real.rpow_pos_of_pos hts _).le
    have hq_nn : 0 ≤ s ^ q := (Real.rpow_pos_of_pos hs.1 _).le
    have hCp_nn : 0 ≤ Cp := add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ht _)
    have hCq_nn : 0 ≤ Cq := add_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ht _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp_nn hq_nn)]
    rcases le_or_gt s (t / 2) with hle | hgt
    · have hts_bd : (t - s) ^ p ≤ Cp := by
        rcases le_or_gt p 0 with hp0 | hp0
        · have hle' : (t - s) ^ p ≤ (t / 2) ^ p :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hp0
          linarith [Real.rpow_nonneg ht p]
        · have hle' : (t - s) ^ p ≤ t ^ p :=
            Real.rpow_le_rpow hts.le (by linarith [hs.1]) hp0.le
          linarith [Real.rpow_nonneg (by linarith : 0 ≤ t / 2) p]
      have hbd1 : (t - s) ^ p * s ^ q ≤ Cp * s ^ q := mul_le_mul_of_nonneg_right hts_bd hq_nn
      linarith [mul_nonneg hCq_nn hp_nn]
    · have hs_bd : s ^ q ≤ Cq := by
        rcases le_or_gt q 0 with hq0 | hq0
        · have hle' : s ^ q ≤ (t / 2) ^ q :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hgt.le hq0
          linarith [Real.rpow_nonneg ht q]
        · have hle' : s ^ q ≤ t ^ q :=
            Real.rpow_le_rpow hs.1.le hs.2.le hq0.le
          linarith [Real.rpow_nonneg (by linarith : 0 ≤ t / 2) q]
      have hbd2 : (t - s) ^ p * s ^ q ≤ Cq * (t - s) ^ p := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hs_bd hp_nn
      linarith [mul_nonneg hCp_nn hq_nn]

lemma fubini_sub_rpow_left {p α t C : ℝ} (hp : -1 < p) (hα : 0 < α) (ht : 0 < t)
    (hC : 0 ≤ C) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ioo 0 t))
    (hψ_bd : ∀ r ∈ Ioo 0 t, |ψ r| ≤ C * r ^ (α - 1)) :
    ∫ s in Ioo 0 t, (t - s) ^ p * ∫ r in Ioo 0 s, ψ r =
      ∫ r in Ioo 0 t, ψ r * ((t - r) ^ (p + 1) / (p + 1)) := by
  let S : Set (ℝ × ℝ) := (Ioo 0 t ×ˢ Ioo 0 t) ∩ {q : ℝ × ℝ | q.2 < q.1}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
  let K : ℝ × ℝ → ℝ := S.indicator fun q ↦ (t - q.1) ^ p * ψ q.2
  have hK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (t - q.1) ^ p * ψ q.2) S := by
    refine ((continuousOn_const.sub continuousOn_fst).rpow_const ?_).mul
      (hψ_cont.comp continuousOn_snd fun q hq ↦ hq.1.2)
    rintro q hq; exact Or.inl (sub_pos.mpr hq.1.1.2).ne'
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    have hae : AEStronglyMeasurable K (volume : Measure (ℝ × ℝ)) :=
      (aestronglyMeasurable_indicator_iff hS_open.measurableSet).mpr
        (hK_cont.aestronglyMeasurable hS_open.measurableSet)
    rw [Measure.prod_restrict]
    exact hae.mono_measure Measure.restrict_le_self
  have hdom1 : Integrable (fun s : ℝ ↦ C * (t - s) ^ p) (volume.restrict (Ioo 0 t)) :=
    (integrableOn_sub_rpow_Ioo hp ht.le).const_mul C
  have hdom2 : Integrable (fun r : ℝ ↦ r ^ (α - 1)) (volume.restrict (Ioo 0 t)) :=
    integrableOn_rpow_sub_one_Ioo hα ht.le
  have hK_int : Integrable K ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    refine (hdom1.mul_prod hdom2).mono' hK_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    by_cases hmem : q ∈ S
    · simp only [K, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      have hts : 0 < t - q.1 := sub_pos.mpr hq.1.2
      have htp_nn : 0 ≤ (t - q.1) ^ p := (Real.rpow_pos_of_pos hts _).le
      rw [abs_of_nonneg htp_nn]
      calc (t - q.1) ^ p * |ψ q.2| ≤ (t - q.1) ^ p * (C * q.2 ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hψ_bd q.2 hq.2) htp_nn
        _ = C * (t - q.1) ^ p * q.2 ^ (α - 1) := by ring
    · simp only [K, indicator_of_notMem hmem, norm_zero]
      have hts : 0 < t - q.1 := sub_pos.mpr hq.1.2
      exact mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hts _).le)
        (Real.rpow_pos_of_pos hq.2.1 _).le
  have hlhs : ∫ s in Ioo 0 t, (t - s) ^ p * ∫ r in Ioo 0 s, ψ r =
      ∫ s in Ioo 0 t, ∫ r in Ioo 0 t, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
    rw [← integral_const_mul]
    have heq : ∫ r in Ioo 0 t, K (s, r) =
        ∫ r in Ioo 0 t, (Ioo 0 s).indicator (fun r ↦ (t - s) ^ p * ψ r) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hrs : r < s
      · have h1 : (s, r) ∈ S := ⟨⟨hs, hr⟩, hrs⟩
        have h2 : r ∈ Ioo 0 s := ⟨hr.1, hrs⟩
        simp [K, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (s, r) ∉ S := fun h ↦ hrs h.2
        have h2 : r ∉ Ioo 0 s := fun h ↦ hrs h.2
        simp [K, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  have hrhs : ∫ r in Ioo 0 t, ∫ s in Ioo 0 t, K (s, r) =
      ∫ r in Ioo 0 t, ψ r * ((t - r) ^ (p + 1) / (p + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hsub : Ioo r t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hr.1.le
    have heq : ∫ s in Ioo 0 t, K (s, r) =
        ∫ s in Ioo 0 t, (Ioo r t).indicator (fun s ↦ (t - s) ^ p * ψ r) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hrs : r < s
      · have h1 : (s, r) ∈ S := ⟨⟨hs, hr⟩, hrs⟩
        have h2 : s ∈ Ioo r t := ⟨hrs, hs.2⟩
        simp [K, indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (s, r) ∉ S := fun h ↦ hrs h.2
        have h2 : s ∉ Ioo r t := fun h ↦ hrs h.1
        simp [K, indicator_of_notMem h1, indicator_of_notMem h2]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, integral_sub_rpow_Ioo_left hp hr.2.le, mul_comm]
  rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int]
  exact hrhs

lemma fubini_sub_rpow_right {p α t C : ℝ} (hp : -1 < p) (hα : 0 < α) (ht : 0 < t)
    (_hC : 0 ≤ C) {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Ioo 0 t))
    (hψ_bd : ∀ r ∈ Ioo 0 t, |ψ r| ≤ C * r ^ (α - 1)) :
    ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, (s - r) ^ p * ψ r =
      ∫ r in Ioo 0 t, ψ r * ((t - r) ^ (p + 1) / (p + 1)) := by
  let S : Set (ℝ × ℝ) := (Ioo 0 t ×ˢ Ioo 0 t) ∩ {q : ℝ × ℝ | q.2 < q.1}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_snd continuous_fst)
  let K : ℝ × ℝ → ℝ := S.indicator fun q ↦ (q.1 - q.2) ^ p * ψ q.2
  have hK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ p * ψ q.2) S := by
    refine ((continuousOn_fst.sub continuousOn_snd).rpow_const ?_).mul
      (hψ_cont.comp continuousOn_snd fun q hq ↦ hq.1.2)
    rintro q hq; exact Or.inl (sub_pos.mpr hq.2).ne'
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    have hae : AEStronglyMeasurable K (volume : Measure (ℝ × ℝ)) :=
      (aestronglyMeasurable_indicator_iff hS_open.measurableSet).mpr
        (hK_cont.aestronglyMeasurable hS_open.measurableSet)
    rw [Measure.prod_restrict]
    exact hae.mono_measure Measure.restrict_le_self
  have hK_int : Integrable K ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have h_in : Integrable (fun r ↦ (s - r) ^ p * ψ r) (volume.restrict (Ioo 0 s)) := by
        refine ((integrableOn_sub_rpow_mul_rpow_Ioo hp (q := α - 1)
          (by linarith) hs.1.le).const_mul C).mono' ?_ ?_
        · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
            (hψ_cont.mono hsub)).aestronglyMeasurable measurableSet_Ioo
          rintro r ⟨_, hrs⟩; exact Or.inl (sub_pos.mpr hrs).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hsr_nn : 0 ≤ (s - r) ^ p := (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr_nn]
          calc (s - r) ^ p * |ψ r| ≤ (s - r) ^ p * (C * r ^ (α - 1)) :=
                mul_le_mul_of_nonneg_left (hψ_bd r (hsub hr)) hsr_nn
            _ = C * ((s - r) ^ p * r ^ (α - 1)) := by ring
      have h_ind : Integrable ((Ioo 0 s).indicator (fun r ↦ (s - r) ^ p * ψ r))
          (volume.restrict (Ioo 0 t)) := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact h_in
      refine h_ind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      by_cases hrs : r < s
      · simp [K, indicator_of_mem (show (s, r) ∈ S from ⟨⟨hs, hr⟩, hrs⟩),
          indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr.1, hrs⟩)]
      · simp [K, indicator_of_notMem (show (s, r) ∉ S from fun h ↦ hrs h.2),
          indicator_of_notMem (show r ∉ Ioo 0 s from fun h ↦ hrs h.2)]
    · have hker1 : IntegrableOn (fun τ : ℝ ↦ (1 - τ) ^ p * τ ^ (α - 1)) (Ioo 0 1) :=
        integrableOn_sub_rpow_mul_rpow_Ioo hp (q := α - 1) (by linarith) zero_le_one
      let Iβ : ℝ := ∫ τ in Ioo 0 1, (1 - τ) ^ p * τ ^ (α - 1)
      have hdom : Integrable (fun s : ℝ ↦ (C * Iβ) * s ^ (p + α)) (volume.restrict (Ioo 0 t)) := by
        simpa [show p + α + 1 - 1 = p + α by ring] using
          (integrableOn_rpow_sub_one_Ioo (α := p + α + 1) (by linarith) ht.le).const_mul (C * Iβ)
      refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq : ∫ r, ‖K (s, r)‖ ∂volume.restrict (Ioo 0 t) =
          ∫ r in Ioo 0 s, (s - r) ^ p * |ψ r| := by
        have hind : ∫ r, ‖K (s, r)‖ ∂volume.restrict (Ioo 0 t) =
            ∫ r in Ioo 0 t, (Ioo 0 s).indicator (fun r ↦ (s - r) ^ p * |ψ r|) r := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          by_cases hrs : r < s
          · have hsr : 0 ≤ (s - r) ^ p := (Real.rpow_pos_of_pos (sub_pos.mpr hrs) _).le
            simp [K, indicator_of_mem (show (s, r) ∈ S from ⟨⟨hs, hr⟩, hrs⟩),
              indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr.1, hrs⟩), Real.norm_eq_abs,
              abs_of_nonneg hsr]
          · simp [K, indicator_of_notMem (show (s, r) ∉ S from fun h ↦ hrs h.2),
              indicator_of_notMem (show r ∉ Ioo 0 s from fun h ↦ hrs h.2)]
        rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      have hint_abs : IntegrableOn (fun r ↦ (s - r) ^ p * |ψ r|) (Ioo 0 s) := by
        refine ((integrableOn_sub_rpow_mul_rpow_Ioo hp (q := α - 1)
          (by linarith) hs.1.le).const_mul C).mono' ?_ ?_
        · refine (((continuousOn_const.sub continuousOn_id).rpow_const ?_).mul
            (hψ_cont.mono hsub).abs).aestronglyMeasurable measurableSet_Ioo
          rintro r ⟨_, hrs⟩; exact Or.inl (sub_pos.mpr hrs).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hsr_nn : 0 ≤ (s - r) ^ p := (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr_nn, abs_abs]
          calc (s - r) ^ p * |ψ r| ≤ (s - r) ^ p * (C * r ^ (α - 1)) :=
                mul_le_mul_of_nonneg_left (hψ_bd r (hsub hr)) hsr_nn
            _ = C * ((s - r) ^ p * r ^ (α - 1)) := by ring
      have hscale : ∫ r in Ioo 0 s, (s - r) ^ p * r ^ (α - 1) = s ^ (p + α) * Iβ := by
        rw [integral_Ioo_eq_mul_integral_Ioo_one hs.1]
        have hrew : ∫ τ in Ioo 0 1, (s - s * τ) ^ p * (s * τ) ^ (α - 1) =
            s ^ (p + (α - 1)) * Iβ := by
          dsimp [Iβ]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
          have h1τ : 0 ≤ 1 - τ := (sub_pos.mpr hτ.2).le
          rw [show s - s * τ = s * (1 - τ) by ring, Real.mul_rpow hs.1.le h1τ,
            Real.mul_rpow hs.1.le hτ.1.le, Real.rpow_add hs.1]
          ring
        rw [hrew, ← mul_assoc]
        congr 1
        nth_rw 1 [← Real.rpow_one s]
        rw [← Real.rpow_add hs.1, show 1 + (p + (α - 1)) = p + α by ring]
      rw [heq]
      calc ∫ r in Ioo 0 s, (s - r) ^ p * |ψ r|
          ≤ ∫ r in Ioo 0 s, C * ((s - r) ^ p * r ^ (α - 1)) := by
            refine setIntegral_mono_on hint_abs
              ((integrableOn_sub_rpow_mul_rpow_Ioo hp (q := α - 1)
                (by linarith) hs.1.le).const_mul C) measurableSet_Ioo fun r hr ↦ ?_
            have hsr : 0 ≤ (s - r) ^ p := (Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _).le
            calc (s - r) ^ p * |ψ r| ≤ (s - r) ^ p * (C * r ^ (α - 1)) :=
                  mul_le_mul_of_nonneg_left (hψ_bd r (hsub hr)) hsr
              _ = C * ((s - r) ^ p * r ^ (α - 1)) := by ring
        _ = C * ∫ r in Ioo 0 s, (s - r) ^ p * r ^ (α - 1) := integral_const_mul C _
        _ = (C * Iβ) * s ^ (p + α) := by rw [hscale]; ring
  have hlhs : ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, (s - r) ^ p * ψ r =
      ∫ s in Ioo 0 t, ∫ r in Ioo 0 t, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
    have heq : ∫ r in Ioo 0 t, K (s, r) =
        ∫ r in Ioo 0 t, (Ioo 0 s).indicator (fun r ↦ (s - r) ^ p * ψ r) r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hrs : r < s
      · simp [K, indicator_of_mem (show (s, r) ∈ S from ⟨⟨hs, hr⟩, hrs⟩),
          indicator_of_mem (show r ∈ Ioo 0 s from ⟨hr.1, hrs⟩)]
      · simp [K, indicator_of_notMem (show (s, r) ∉ S from fun h ↦ hrs h.2),
          indicator_of_notMem (show r ∉ Ioo 0 s from fun h ↦ hrs h.2)]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
  have hrhs : ∫ r in Ioo 0 t, ∫ s in Ioo 0 t, K (s, r) =
      ∫ r in Ioo 0 t, ψ r * ((t - r) ^ (p + 1) / (p + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hsub : Ioo r t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hr.1.le
    have heq : ∫ s in Ioo 0 t, K (s, r) =
        ∫ s in Ioo 0 t, (Ioo r t).indicator (fun s ↦ (s - r) ^ p * ψ r) s := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      by_cases hrs : r < s
      · simp [K, indicator_of_mem (show (s, r) ∈ S from ⟨⟨hs, hr⟩, hrs⟩),
          indicator_of_mem (show s ∈ Ioo r t from ⟨hrs, hs.2⟩)]
      · simp [K, indicator_of_notMem (show (s, r) ∉ S from fun h ↦ hrs h.2),
          indicator_of_notMem (show s ∉ Ioo r t from fun h ↦ hrs h.1)]
    rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
      integral_mul_const, integral_sub_rpow_Ioo_right hp hr.2.le, mul_comm]
  rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int]
  exact hrhs

end KernelHelpers

/-- Any function continuous on `(0, t)` bounded by `K * s ^ (α - 1)` (`0 < α < 1`) is
Riemann–Liouville integrable of order `1 - α` at `t`. -/
theorem riemannLiouvilleIntegrable_of_abs_le_rpow {α K t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) (_hK : 0 ≤ K) {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ioo 0 t))
    (hF_bd : ∀ s ∈ Ioo 0 t, |F s| ≤ K * s ^ (α - 1)) :
    RiemannLiouvilleIntegrable (1 - α) 0 F t := by
  rw [riemannLiouvilleIntegrable_iff]
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hker := integrableOn_sub_rpow_mul_rpow_Ioo (p := -α) (q := α - 1)
    (by linarith) (by linarith) ht
  refine (hker.const_mul (K / Real.Gamma (1 - α))).mono' ?_ ?_
  · refine (((continuousOn_const.sub continuousOn_id).rpow_const fun s (hs : s ∈ Ioo 0 t) ↦
      Or.inl (sub_pos.mpr hs.2).ne').div_const _ |>.smul hF_cont).aestronglyMeasurable
      measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 ≤ (t - s) ^ (-α) := (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_div, abs_of_nonneg (by simpa using hts),
      abs_of_pos hG, show (1 - α - 1 : ℝ) = -α by ring]
    calc (t - s) ^ (-α) / Real.Gamma (1 - α) * |F s|
        ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) * (K * s ^ (α - 1)) := by
          gcongr; exact hF_bd s hs
      _ = (K / Real.Gamma (1 - α)) * ((t - s) ^ (-α) * s ^ (α - 1)) := by ring

end Papers.arxiv_2411_05235

end
