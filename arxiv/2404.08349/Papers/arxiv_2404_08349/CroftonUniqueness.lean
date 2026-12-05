/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Bruna, Julià Cufí, Agustí Reventós,
   "On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set",
   arXiv:2404.08349v1, https://arxiv.org/abs/2404.08349v1, DOI:
   https://doi.org/10.1515/advgeom-2024-0036. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2404_08349.Defs
public import Papers.arxiv_2404_08349.VisualAngle

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_08349.CroftonFormula
import Papers.arxiv_2404_08349.FourierIsoptic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Uniqueness of Crofton's Formula

This module constructs the test family `p(φ) = 1 + t cos(m φ)` of strictly convex `C²` curves,
computes its perimeter, area, Fourier amplitudes, and `α`-isoptic enclosed area and derivative,
and proves the uniqueness theorem characterizing `w - sin w` as the unique universal Crofton
function (Section 2 of Bruna–Cufí–Reventós).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Geometry MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_08349

/-! ### 1. Test Family `p(φ) = 1 + t cos(m φ)` -/

/-- The test family of strictly convex `C²` curves with support function
`p(φ) = 1 + t cos(m φ)` for `m ≥ 2` and `0 ≤ t < (m² - 1)⁻¹` (eq. (2002)). -/
def testCurve (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) : SupportConvexCurve where
  h := fun φ ↦ 1 + t * Real.cos ((m : ℝ) * φ)
  contDiff_h := contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  periodic_h := fun φ ↦ by
    dsimp only
    rw [show (m : ℝ) * (φ + 2 * Real.pi) = (m : ℝ) * φ + (m : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  radiusOfCurvature_pos := fun φ ↦ by
    have hd1 : deriv (fun ψ ↦ 1 + t * Real.cos ((m : ℝ) * ψ)) =
        fun ψ ↦ -(t * (m : ℝ) * Real.sin ((m : ℝ) * ψ)) := funext fun ψ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.cos ((m : ℝ) * x))
          (-Real.sin ((m : ℝ) * ψ) * ((m : ℝ) * 1)) ψ :=
        (Real.hasDerivAt_cos ((m : ℝ) * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul (m : ℝ))
      exact (((hasDerivAt_const ψ (1 : ℝ)).add (h1.const_mul t)).congr_deriv (by ring)).deriv
    have hd2 : deriv (deriv (fun ψ ↦ 1 + t * Real.cos ((m : ℝ) * ψ))) φ =
        -(t * (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * φ)) := by
      rw [hd1]
      have h2 : HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * x))
          (Real.cos ((m : ℝ) * φ) * ((m : ℝ) * 1)) φ :=
        (Real.hasDerivAt_sin ((m : ℝ) * φ)).comp φ ((hasDerivAt_id φ).const_mul (m : ℝ))
      exact (((h2.const_mul (t * (m : ℝ))).neg).congr_deriv (by ring)).deriv
    rw [hd2]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have htm : t * ((m : ℝ) ^ 2 - 1) < 1 := by
      have := mul_lt_mul_of_pos_right ht hm_pos; rwa [inv_mul_cancel₀ hm_pos.ne'] at this
    linarith [mul_le_of_le_one_right (mul_nonneg ht0 hm_pos.le) (Real.cos_le_one ((m : ℝ) * φ))]

@[simp]
theorem testCurve_h (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) (φ : ℝ) :
    (testCurve m hm t ht0 ht).h φ = 1 + t * Real.cos ((m : ℝ) * φ) := by rfl

private theorem integral_cos_nat_mul_two_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * φ) = 0 := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * φ)) φ :=
    fun φ _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x))
          (Real.cos ((k : ℝ) * φ) * ((k : ℝ) * 1)) φ :=
        (Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ ((hasDerivAt_id φ).const_mul (k : ℝ))
      exact (h1.div_const (k : ℝ)).congr_deriv (by field_simp [hkne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x ↦ Real.cos ((k : ℝ) * x)).intervalIntegrable _ _),
    show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi (2 * k)]
  simp

private theorem integral_sin_nat_mul_two_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * φ) = 0 := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ -Real.cos ((k : ℝ) * x) / (k : ℝ)) (Real.sin ((k : ℝ) * φ)) φ :=
    fun φ _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.cos ((k : ℝ) * x))
          (-Real.sin ((k : ℝ) * φ) * ((k : ℝ) * 1)) φ :=
        (Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ ((hasDerivAt_id φ).const_mul (k : ℝ))
      exact (h1.neg.div_const (k : ℝ)).congr_deriv (by field_simp [hkne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x ↦ Real.sin ((k : ℝ) * x)).intervalIntegrable _ _),
    show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_nat_mul_pi (2 * k), pow_mul, neg_one_sq, one_pow]
  simp

private theorem integral_cos_mul_cos_two_pi {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ) =
      if k = m then Real.pi else 0 := by
  have hprod : (fun φ ↦ Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      fun φ ↦ (Real.cos (((k : ℝ) - (m : ℝ)) * φ) + Real.cos (((k : ℝ) + (m : ℝ)) * φ)) / 2 :=
    funext fun φ ↦ by
      have h1 := Real.cos_add ((k : ℝ) * φ) ((m : ℝ) * φ)
      have h2 := Real.cos_sub ((k : ℝ) * φ) ((m : ℝ) * φ)
      rw [show ((k : ℝ) - (m : ℝ)) * φ = (k : ℝ) * φ - (m : ℝ) * φ by ring,
        show ((k : ℝ) + (m : ℝ)) * φ = (k : ℝ) * φ + (m : ℝ) * φ by ring]; linarith
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun φ ↦
          Real.cos (((k : ℝ) - (m : ℝ)) * φ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun φ ↦
          Real.cos (((k : ℝ) + (m : ℝ)) * φ)).intervalIntegrable _ _),
    show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k : ℝ) + (m : ℝ)) * φ) = 0 by
      simpa [Nat.cast_add] using integral_cos_nat_mul_two_pi (k := k + m) (by omega), add_zero]
  split_ifs with heq
  · subst heq; simp
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
      rw [show (fun φ ↦ Real.cos (((k : ℝ) - (m : ℝ)) * φ)) =
          fun φ ↦ Real.cos (((m - k : ℕ) : ℝ) * φ) from funext fun φ ↦ by
            rw [hcast, ← Real.cos_neg]; congr 1; ring,
        integral_cos_nat_mul_two_pi (by omega), zero_div]
    · have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hgt.le
      rw [show ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k : ℝ) - (m : ℝ)) * φ) = 0 by
        simpa [hcast] using integral_cos_nat_mul_two_pi (k := k - m) (by omega), zero_div]

private theorem integral_cos_mul_sin_two_pi (m k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ) * Real.sin ((k : ℝ) * φ) = 0 := by
  have hprod : (fun φ ↦ Real.cos ((m : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) =
      fun φ ↦ (Real.sin (((k : ℝ) + (m : ℝ)) * φ) + Real.sin (((k : ℝ) - (m : ℝ)) * φ)) / 2 :=
    funext fun φ ↦ by
      have h1 := Real.sin_add ((k : ℝ) * φ) ((m : ℝ) * φ)
      have h2 := Real.sin_sub ((k : ℝ) * φ) ((m : ℝ) * φ)
      rw [show ((k : ℝ) + (m : ℝ)) * φ = (k : ℝ) * φ + (m : ℝ) * φ by ring,
        show ((k : ℝ) - (m : ℝ)) * φ = (k : ℝ) * φ - (m : ℝ) * φ by ring]; linarith
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun φ ↦ Real.sin (((k : ℝ) + (m : ℝ)) * φ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun φ ↦ Real.sin (((k : ℝ) - (m : ℝ)) * φ)).intervalIntegrable _ _)]
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (((k : ℝ) + (m : ℝ)) * φ) = 0 := by
    rcases Nat.eq_zero_or_pos (k + m) with h0 | hp
    · simp [show k = 0 by omega, show m = 0 by omega]
    · simpa [Nat.cast_add] using integral_sin_nat_mul_two_pi hp
  have h2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (((k : ℝ) - (m : ℝ)) * φ) = 0 := by
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
      rw [show (fun φ ↦ Real.sin (((k : ℝ) - (m : ℝ)) * φ)) =
          fun φ ↦ (-1 : ℝ) * Real.sin (((m - k : ℕ) : ℝ) * φ) from funext fun φ ↦ by
            rw [hcast, show ((k : ℝ) - (m : ℝ)) * φ = -(((m : ℝ) - (k : ℝ)) * φ) by ring,
              Real.sin_neg]; ring,
        intervalIntegral.integral_const_mul, integral_sin_nat_mul_two_pi (by omega), mul_zero]
    · simp
    · have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hgt.le
      simpa [hcast] using integral_sin_nat_mul_two_pi (k := k - m) (by omega)
  rw [h1, h2, add_zero, zero_div]

/-- The perimeter of `testCurve m hm t ht0 ht` equals `2π`. -/
theorem testCurve_perimeter (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) :
    (testCurve m hm t ht0 ht).perimeter = 2 * Real.pi := by
  rw [SupportConvexCurve.perimeter_def]
  simp_rw [testCurve_h]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun φ ↦ t * Real.cos ((m : ℝ) * φ)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_nat_mul_two_pi (by omega)]
  simp

/-- The squared `k`-th Fourier amplitude of `testCurve m hm t ht0 ht` equals `t²` if `k = m` and
`0` otherwise (for `k ≥ 1`). -/
theorem testCurve_fourierAmpSq (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) {k : ℕ} (hk : 1 ≤ k) :
    fourierAmpSq (testCurve m hm t ht0 ht) k = if k = m then t ^ 2 else 0 := by
  have ha : realFourierCosCoeff (testCurve m hm t ht0 ht) k = if k = m then t else 0 := by
    rw [realFourierCosCoeff_def]; simp_rw [testCurve_h, add_mul, one_mul, mul_assoc]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun φ ↦ Real.cos ((k : ℝ) * φ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_cos_nat_mul_two_pi hk, zero_add, intervalIntegral.integral_const_mul,
      integral_cos_mul_cos_two_pi (by omega) hk]
    split_ifs
    · field_simp [Real.pi_ne_zero]
    · simp
  have hb : realFourierSinCoeff (testCurve m hm t ht0 ht) k = 0 := by
    rw [realFourierSinCoeff_def]; simp_rw [testCurve_h, add_mul, one_mul, mul_assoc]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun φ ↦ Real.sin ((k : ℝ) * φ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_sin_nat_mul_two_pi hk, zero_add, intervalIntegral.integral_const_mul,
      integral_cos_mul_sin_two_pi m k]; simp
  rw [fourierAmpSq_def, ha, hb]; split_ifs <;> simp

/-- The area of `testCurve m hm t ht0 ht` equals `π - (π/2) (m² - 1) t²`. -/
theorem testCurve_area (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) :
    (testCurve m hm t ht0 ht).area = Real.pi - (Real.pi / 2) * ((m : ℝ) ^ 2 - 1) * t ^ 2 := by
  have hs := hasSum_area (testCurve m hm t ht0 ht)
  rw [show (fun k : ℕ ↦ (Real.pi / 2) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) *
        fourierAmpSq (testCurve m hm t ht0 ht) (k + 2)) =
      fun k : ℕ ↦ if k = m - 2 then (Real.pi / 2) * ((m : ℝ) ^ 2 - 1) * t ^ 2 else 0 from
    funext fun k ↦ by
      rw [testCurve_fourierAmpSq m hm t ht0 ht (by omega)]
      by_cases hkm : k = m - 2
      · have h2 : k + 2 = m := by omega
        rw [h2]; simp [hkm]
      · simp [hkm, show k + 2 ≠ m by omega], testCurve_perimeter] at hs
  have hval := hs.unique (hasSum_ite_eq (m - 2) ((Real.pi / 2) * ((m : ℝ) ^ 2 - 1) * t ^ 2))
  have hper : (2 * Real.pi) ^ 2 / (4 * Real.pi) = Real.pi := by field_simp [Real.pi_ne_zero]; ring
  linarith

/-- Exact `α`-isoptic enclosed area of `testCurve m hm t ht0 ht` for `α ∈ (0, π)`. -/
theorem testCurve_isotopicArea (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicArea (testCurve m hm t ht0 ht) α =
      Real.pi / Real.sin (α / 2) ^ 2 + (Real.pi / Real.sin α ^ 2) * hurwitzG m α * t ^ 2 := by
  have hs := hasSum_isotopicArea (testCurve m hm t ht0 ht) hα
  rw [show (fun k : ℕ ↦ (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α *
        fourierAmpSq (testCurve m hm t ht0 ht) (k + 2)) =
      fun k : ℕ ↦ if k = m - 2 then (Real.pi / Real.sin α ^ 2) * hurwitzG m α * t ^ 2 else 0 from
    funext fun k ↦ by
      rw [testCurve_fourierAmpSq m hm t ht0 ht (by omega)]
      by_cases hkm : k = m - 2
      · have h2 : k + 2 = m := by omega
        rw [h2]; simp [hkm]
      · simp [hkm, show k + 2 ≠ m by omega], testCurve_perimeter] at hs
  have hval := hs.unique
    (hasSum_ite_eq (m - 2) ((Real.pi / Real.sin α ^ 2) * hurwitzG m α * t ^ 2))
  have hsh : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
  have hper : (2 * Real.pi) ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2) =
      Real.pi / Real.sin (α / 2) ^ 2 := by field_simp [Real.pi_ne_zero, hsh]; ring
  linarith

/-- Derivative of the `α`-isoptic area of `testCurve m hm t ht0 ht` for `α ∈ (0, π)`. -/
theorem testCurve_deriv_isotopicArea (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t < ((m : ℝ) ^ 2 - 1)⁻¹) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    -deriv (isotopicArea (testCurve m hm t ht0 ht)) α =
      Real.pi * Real.cos (α / 2) / Real.sin (α / 2) ^ 3 -
        Real.pi * t ^ 2 * deriv (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α := by
  have hev : isotopicArea (testCurve m hm t ht0 ht) =ᶠ[𝓝 α]
      fun β ↦ Real.pi / Real.sin (β / 2) ^ 2 +
        Real.pi * t ^ 2 * (hurwitzG m β / Real.sin β ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with β hβ
    rw [testCurve_isotopicArea m hm t ht0 ht hβ]; ring
  have hsh : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
  have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  have hd1 : HasDerivAt (fun β ↦ Real.pi / Real.sin (β / 2) ^ 2)
      (-(Real.pi * Real.cos (α / 2) / Real.sin (α / 2) ^ 3)) α := by
    have hdiv : HasDerivAt (fun β ↦ β / 2) (1 / 2) α := (hasDerivAt_id α).div_const 2
    have hs1 := (Real.hasDerivAt_sin (α / 2)).comp α hdiv
    have hsq : HasDerivAt (fun β ↦ Real.sin (β / 2) ^ 2)
        (Real.sin (α / 2) * Real.cos (α / 2)) α :=
      (hs1.fun_pow 2).congr_deriv (by dsimp only [Function.comp_apply]; ring)
    have hinv : HasDerivAt (fun β ↦ Real.pi * (Real.sin (β / 2) ^ 2)⁻¹)
        (Real.pi * (-(Real.sin (α / 2) * Real.cos (α / 2)) / (Real.sin (α / 2) ^ 2) ^ 2)) α :=
      (hsq.fun_inv (pow_ne_zero 2 hsh)).const_mul Real.pi
    exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β ↦ by
      rw [div_eq_mul_inv])).congr_deriv (by field_simp [hsh])
  have hdg : DifferentiableAt ℝ (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α := by
    have hg : DifferentiableAt ℝ (fun β ↦ hurwitzG m β) α := by simp_rw [hurwitzG_def]; fun_prop
    exact hg.fun_div ((Real.differentiableAt_sin (x := α)).fun_pow 2) (pow_ne_zero 2 hsin)
  rw [((hd1.fun_add (hdg.hasDerivAt.const_mul (Real.pi * t ^ 2))).congr_of_eventuallyEq hev).deriv]
  ring

/-! ### 2. Theorem 2.1: Uniqueness of Crofton's Function -/

private theorem deriv_hurwitzG_div_sin_sq_even (r : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    deriv (fun β ↦ hurwitzG (2 * (r + 1)) β / Real.sin β ^ 2) α =
      -(Real.cos (α / 2) / (2 * Real.sin (α / 2) ^ 3)) -
        2 * ∑ j ∈ Finset.range (r + 1),
          ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.sin (((2 * j + 1 : ℕ) : ℝ) * α) := by
  have hev : (fun β ↦ hurwitzG (2 * (r + 1)) β / Real.sin β ^ 2) =ᶠ[𝓝 α]
      fun β ↦ (1 - Real.cos β)⁻¹ + 2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * β) := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with β hβ
    exact hurwitzG_div_sin_sq_even r (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
  have hsh : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
  have h1mc : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hd1 : HasDerivAt (fun β ↦ (1 - Real.cos β)⁻¹)
      (-(Real.cos (α / 2) / (2 * Real.sin (α / 2) ^ 3))) α := by
    have h0 : HasDerivAt (fun β ↦ 1 - Real.cos β) (Real.sin α) α :=
      ((hasDerivAt_const α (1 : ℝ)).fun_sub (Real.hasDerivAt_cos α)).congr_deriv (by ring)
    refine (h0.fun_inv (by rw [h1mc]; positivity)).congr_deriv ?_
    rw [h1mc, show Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) by
      conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]]
    field_simp [hsh]
  have hd2 : HasDerivAt (fun β ↦ 2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * β))
      (2 * ∑ j ∈ Finset.range (r + 1),
        -(((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.sin (((2 * j + 1 : ℕ) : ℝ) * α))) α :=
    (HasDerivAt.fun_sum (u := Finset.range (r + 1)) fun j _ ↦ by
      have h : HasDerivAt (fun β ↦ Real.cos (((2 * j + 1 : ℕ) : ℝ) * β))
          (-Real.sin (((2 * j + 1 : ℕ) : ℝ) * α) * (((2 * j + 1 : ℕ) : ℝ) * 1)) α :=
        (Real.hasDerivAt_cos _).comp α ((hasDerivAt_id α).const_mul _)
      exact (h.const_mul _).congr_deriv (by ring)).const_mul 2
  rw [((hd1.fun_add hd2).congr_of_eventuallyEq hev).deriv, Finset.sum_neg_distrib]; ring

private theorem deriv_hurwitzG_div_sin_sq_odd (r : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    deriv (fun β ↦ hurwitzG (2 * r + 3) β / Real.sin β ^ 2) α =
      2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * Real.sin (((2 * (j + 1) : ℕ) : ℝ) * α) := by
  have hev : (fun β ↦ hurwitzG (2 * r + 3) β / Real.sin β ^ 2) =ᶠ[𝓝 α]
      fun β ↦ -2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * β) := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with β hβ
    exact hurwitzG_div_sin_sq_odd r (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
  have hd : HasDerivAt (fun β ↦ -2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * β))
      (-2 * ∑ j ∈ Finset.range (r + 1),
        -(((2 * (j + 1) : ℕ) : ℝ) ^ 2 * Real.sin (((2 * (j + 1) : ℕ) : ℝ) * α))) α :=
    (HasDerivAt.fun_sum (u := Finset.range (r + 1)) fun j _ ↦ by
      have h : HasDerivAt (fun β ↦ Real.cos (((2 * (j + 1) : ℕ) : ℝ) * β))
          (-Real.sin (((2 * (j + 1) : ℕ) : ℝ) * α) * (((2 * (j + 1) : ℕ) : ℝ) * 1)) α :=
        (Real.hasDerivAt_cos _).comp α ((hasDerivAt_id α).const_mul _)
      exact (h.const_mul _).congr_deriv (by ring)).const_mul (-2)
  rw [(hd.congr_of_eventuallyEq hev).deriv, Finset.sum_neg_distrib]; ring

private theorem intervalIntegrable_mul_cos_div_sin_cube {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 Real.pi))
    (hf_bigO : f =O[nhdsWithin 0 (Set.Ici 0)] (fun w : ℝ ↦ w ^ 3)) :
    IntervalIntegrable (fun α ↦ f α * (Real.cos (α / 2) / Real.sin (α / 2) ^ 3))
      volume 0 Real.pi := by
  obtain ⟨C, hC_ev⟩ := hf_bigO.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨δ₀, hδ₀, hC⟩ := hC_ev
  set δ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hcont_Ioo : ContinuousOn (fun α ↦ f α * (Real.cos (α / 2) / Real.sin (α / 2) ^ 3))
      (Set.Ioo 0 Real.pi) :=
    (hf_cont.mono Set.Ioo_subset_Icc_self).mul
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.div
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn.pow 3) fun α hα ↦
          pow_ne_zero 3 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1])
            (by linarith [hα.2, Real.pi_pos])).ne')
  have hcont_right : ContinuousOn (fun α ↦ f α * (Real.cos (α / 2) / Real.sin (α / 2) ^ 3))
      (Set.Icc δ Real.pi) :=
    (hf_cont.mono fun α (hα : α ∈ Set.Icc δ Real.pi) ↦ ⟨le_trans hδ_pos.le hα.1, hα.2⟩).mul
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn.div
        ((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn.pow 3) fun α hα ↦
          pow_ne_zero 3 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hδ_pos])
            (by linarith [hα.2, Real.pi_pos])).ne')
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_right
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine Integrable.mono'
    (integrableOn_const (C := max (max C 0 * Real.pi ^ 3) M) (hs := measure_Ioo_lt_top.ne))
    (hcont_Ioo.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
  by_cases hlt : α < δ
  · refine le_trans ?_ (le_max_left _ _)
    have hdist : dist α 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
      exact lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (by linarith))
    have hf_le : |f α| ≤ max C 0 * α ^ 3 := by
      have h1 := hC hdist hα.1.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hα.1 3)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hα.1.le 3))
    have hsin_lb : α / Real.pi ≤ Real.sin (α / 2) := by
      have := Real.mul_le_sin (by linarith [hα.1] : (0 : ℝ) ≤ α / 2)
        (by linarith [hlt, min_le_right (δ₀ / 2) (Real.pi / 2), Real.pi_pos])
      linarith [show 2 / Real.pi * (α / 2) = α / Real.pi by field_simp [Real.pi_ne_zero]]
    have hsin_pos : 0 < α / Real.pi := div_pos hα.1 Real.pi_pos
    have hsh_pos : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hsh_pos]
    calc |f α| * (|Real.cos (α / 2)| / Real.sin (α / 2) ^ 3)
        ≤ (max C 0 * α ^ 3) * (1 / (α / Real.pi) ^ 3) :=
          mul_le_mul hf_le (div_le_div₀ zero_le_one (Real.abs_cos_le_one _)
            (pow_pos hsin_pos 3) (pow_le_pow_left₀ hsin_pos.le hsin_lb 3))
            (div_nonneg (abs_nonneg _) (pow_nonneg hsh_pos.le 3))
            (mul_nonneg (le_max_right C 0) (pow_nonneg hα.1.le 3))
      _ = max C 0 * Real.pi ^ 3 := by field_simp [hα.1.ne', Real.pi_ne_zero]
  · push Not at hlt; exact (hM α ⟨hlt, hα.2.le⟩).trans (le_max_right _ _)

private theorem intervalIntegrable_mul_deriv_hurwitzG {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 Real.pi))
    (hf_bigO : f =O[nhdsWithin 0 (Set.Ici 0)] (fun w : ℝ ↦ w ^ 3))
    {m : ℕ} (hm : 2 ≤ m) :
    IntervalIntegrable (fun α ↦ f α * deriv (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α)
      volume 0 Real.pi := by
  have hbase := intervalIntegrable_mul_cos_div_sin_cube hf_cont hf_bigO
  by_cases hev : m % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * (r + 1) := ⟨m / 2 - 1, by omega⟩
    have hcomb := (hbase.const_mul (-(1 / 2 : ℝ))).sub
      ((hf_cont.fun_mul (by fun_prop : Continuous fun α ↦ 2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * j + 1 : ℕ) : ℝ) ^ 2 * Real.sin (((2 * j + 1 : ℕ) : ℝ) * α)).continuousOn)
        |>.intervalIntegrable_of_Icc Real.pi_pos.le)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hcomb ⊢
    refine hcomb.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    rw [deriv_hurwitzG_div_sin_sq_even r hα]; ring
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 3 := ⟨(m - 3) / 2, by omega⟩
    have hsum : IntervalIntegrable (fun α ↦ f α * (2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * Real.sin (((2 * (j + 1) : ℕ) : ℝ) * α)))
        volume 0 Real.pi :=
      (hf_cont.fun_mul (by fun_prop : Continuous fun α ↦ 2 * ∑ j ∈ Finset.range (r + 1),
        ((2 * (j + 1) : ℕ) : ℝ) ^ 2 * Real.sin (((2 * (j + 1) : ℕ) : ℝ) * α)).continuousOn)
        |>.intervalIntegrable_of_Icc Real.pi_pos.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hsum ⊢
    refine hsum.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    rw [deriv_hurwitzG_div_sin_sq_odd r hα]

private theorem integral_cos_nat_mul_zero_pi_uniq {j : ℕ} (hj : 1 ≤ j) :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * α) = 0 := by
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x ↦ Real.sin ((j : ℝ) * x) / (j : ℝ)) (Real.cos ((j : ℝ) * α)) α :=
    fun α _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.sin ((j : ℝ) * x))
          (Real.cos ((j : ℝ) * α) * ((j : ℝ) * 1)) α :=
        (Real.hasDerivAt_sin ((j : ℝ) * α)).comp α ((hasDerivAt_id α).const_mul (j : ℝ))
      exact (h1.div_const (j : ℝ)).congr_deriv (by field_simp [hjne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ Real.cos ((j : ℝ) * x)).intervalIntegrable _ _)]
  simp [Real.sin_nat_mul_pi]

private theorem integral_mul_sin_nat_zero_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ α in (0 : ℝ)..Real.pi, α * Real.sin ((k : ℝ) * α) =
      -Real.pi * (-1 : ℝ) ^ k / (k : ℝ) := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x ↦ -(x * Real.cos ((k : ℝ) * x) / (k : ℝ)) +
        Real.sin ((k : ℝ) * x) / (k : ℝ) ^ 2) (α * Real.sin ((k : ℝ) * α)) α := fun α _ ↦ by
    have hc : HasDerivAt (fun x ↦ Real.cos ((k : ℝ) * x))
        (-Real.sin ((k : ℝ) * α) * ((k : ℝ) * 1)) α :=
      (Real.hasDerivAt_cos _).comp α ((hasDerivAt_id α).const_mul (k : ℝ))
    have hs : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x))
        (Real.cos ((k : ℝ) * α) * ((k : ℝ) * 1)) α :=
      (Real.hasDerivAt_sin _).comp α ((hasDerivAt_id α).const_mul (k : ℝ))
    have h1 := (((hasDerivAt_id α).fun_mul hc).div_const (k : ℝ)).fun_neg
    have h2 := hs.div_const ((k : ℝ) ^ 2)
    exact (h1.fun_add h2).congr_deriv (by dsimp only [id_eq]; field_simp [hkne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun α ↦ α * Real.sin ((k : ℝ) * α)).intervalIntegrable _ _)]
  simp [Real.cos_nat_mul_pi k, Real.sin_nat_mul_pi k]; ring

private theorem integral_sin_mul_sin_nat_zero_pi {k : ℕ} (hk : 1 ≤ k) :
    ∫ α in (0 : ℝ)..Real.pi, Real.sin α * Real.sin ((k : ℝ) * α) =
      if k = 1 then Real.pi / 2 else 0 := by
  have hprod : (fun α ↦ Real.sin α * Real.sin ((k : ℝ) * α)) =
      fun α ↦ (Real.cos (((k : ℝ) - 1) * α) - Real.cos (((k : ℝ) + 1) * α)) / 2 := funext fun α ↦ by
    have h1 := Real.cos_add ((k : ℝ) * α) α; have h2 := Real.cos_sub ((k : ℝ) * α) α
    rw [show ((k : ℝ) - 1) * α = (k : ℝ) * α - α by ring,
      show ((k : ℝ) + 1) * α = (k : ℝ) * α + α by ring]; linarith
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun α ↦ Real.cos (((k : ℝ) - 1) * α)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun α ↦ Real.cos (((k : ℝ) + 1) * α)).intervalIntegrable _ _),
    show ∫ α in (0 : ℝ)..Real.pi, Real.cos (((k : ℝ) + 1) * α) = 0 by
      simpa [Nat.cast_add, Nat.cast_one] using
        integral_cos_nat_mul_zero_pi_uniq (j := k + 1) (by omega),
    sub_zero]
  split_ifs with hk1
  · subst hk1; simp
  · have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
    rw [show ∫ α in (0 : ℝ)..Real.pi, Real.cos (((k : ℝ) - 1) * α) = 0 by
      simpa [hcast] using integral_cos_nat_mul_zero_pi_uniq (j := k - 1) (by omega), zero_div]

private theorem eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 Real.pi))
    (hg_ae : g =ᵐ[volume.restrict (Set.Ioc 0 Real.pi)] 0) :
    ∀ w ∈ Set.Icc 0 Real.pi, g w = 0 := by
  have hIoo : ∀ w ∈ Set.Ioo 0 Real.pi, g w = 0 := fun w hw ↦ by
    by_contra hne
    have hne_ev := (hg_cont.continuousAt (Icc_mem_nhds hw.1 hw.2)).eventually_ne hne
    rw [Metric.eventually_nhds_iff] at hne_ev
    obtain ⟨ε, hε, hne'⟩ := hne_ev
    set δ := min (ε / 2) (min (w / 2) ((Real.pi - w) / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hw.1]) (by linarith [hw.2]))
    have hsub : Set.Ioo (w - δ) (w + δ) ⊆ Set.Ioc 0 Real.pi := fun x hx ↦
      ⟨by linarith [hx.1, min_le_right (ε / 2) (min (w / 2) ((Real.pi - w) / 2)),
          min_le_left (w / 2) ((Real.pi - w) / 2)],
       by linarith [hx.2, min_le_right (ε / 2) (min (w / 2) ((Real.pi - w) / 2)),
          min_le_right (w / 2) ((Real.pi - w) / 2)]⟩
    have hsub_ne : Set.Ioo (w - δ) (w + δ) ⊆ {x | g x ≠ 0} := fun x hx ↦
      hne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2,
        min_le_left (ε / 2) (min (w / 2) ((Real.pi - w) / 2))])
    have hmeas0 : volume (Set.Ioo (w - δ) (w + δ)) = 0 := by
      have h1 : (volume.restrict (Set.Ioc 0 Real.pi)) {x | g x ≠ 0} = 0 := hg_ae
      rw [Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet] at h1
      exact measure_mono_null (Set.subset_inter hsub_ne hsub) h1
    rw [Real.volume_Ioo] at hmeas0
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hmeas0
  intro w hw
  have : (nhdsWithin w (Set.Ioo 0 Real.pi)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; exact hw)
  exact tendsto_nhds_unique ((hg_cont w hw).mono_left (nhdsWithin_mono w Set.Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx; exact (hIoo x hx).symm))

/-- **Theorem 2.1 (Uniqueness of Crofton's function)**: if `f : [0, π] → ℝ` is differentiable with
`f(w) = O(w³)` as `w → 0⁺` and `∫_{P ∉ K} f(w(P)) dP = a L² + b A` holds for every `C²` strictly
convex body `K`, then `f(w) = λ (w - sin w)` on `[0, π]` with `a = λ / 2` and `b = -π λ`. -/
theorem crofton_uniqueness {f : ℝ → ℝ} {a b : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Icc 0 Real.pi))
    (hf_bigO : f =O[nhdsWithin 0 (Set.Ici 0)] (fun w : ℝ ↦ w ^ 3))
    (hf_eq : ∀ γ : SupportConvexCurve,
      ∫ P in (γ.body)ᶜ, f (visualAngle γ P) = a * γ.perimeter ^ 2 + b * γ.area) :
    ∃ lam : ℝ, (∀ w ∈ Set.Icc 0 Real.pi, f w = lam * (w - Real.sin w)) ∧
      a = lam / 2 ∧ b = -Real.pi * lam := by
  have hf_cont : ContinuousOn f (Set.Icc 0 Real.pi) := hf_diff.continuousOn
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 Real.pi)) :=
    (hf_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hbase_int := intervalIntegrable_mul_cos_div_sin_cube hf_cont hf_bigO
  have hmoment : ∀ m : ℕ, 2 ≤ m →
      ∫ α in (0 : ℝ)..Real.pi, f α * deriv (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α =
        (b / 2) * ((m : ℝ) ^ 2 - 1) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    set t : ℝ := (2 * ((m : ℝ) ^ 2 - 1))⁻¹
    have ht_lt : t < ((m : ℝ) ^ 2 - 1)⁻¹ := by
      dsimp [t]; rw [inv_lt_inv₀ (by positivity) hm_pos]; linarith
    have hderiv_int := intervalIntegrable_mul_deriv_hurwitzG hf_cont hf_bigO hm
    have heval : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs : s < ((m : ℝ) ^ 2 - 1)⁻¹),
        Real.pi * (∫ α in (0 : ℝ)..Real.pi, f α * (Real.cos (α / 2) / Real.sin (α / 2) ^ 3)) -
          Real.pi * s ^ 2 *
            (∫ α in (0 : ℝ)..Real.pi, f α * deriv (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α) =
        a * (2 * Real.pi) ^ 2 + b * (Real.pi - (Real.pi / 2) * ((m : ℝ) ^ 2 - 1) * s ^ 2) :=
      fun s hs0 hs ↦ by
        let γ := testCurve m hm s hs0 hs
        have hcomb : IntervalIntegrable (fun α ↦ f α * (-deriv (isotopicArea γ) α))
            volume 0 Real.pi := by
          have h1 := (hbase_int.const_mul Real.pi).sub (hderiv_int.const_mul (Real.pi * s ^ 2))
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1 ⊢
          refine h1.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
          rw [testCurve_deriv_isotopicArea m hm s hs0 hs hα]; ring
        have hLHS := hf_eq γ
        rw [integral_compl_body_eq_integral_deriv_isotopicArea γ hf_meas hcomb,
          testCurve_perimeter, testCurve_area] at hLHS
        have hsplit : ∫ α in (0 : ℝ)..Real.pi, f α * (-deriv (isotopicArea γ) α) =
            Real.pi * (∫ α in (0 : ℝ)..Real.pi, f α * (Real.cos (α / 2) / Real.sin (α / 2) ^ 3)) -
              Real.pi * s ^ 2 *
                (∫ α in (0 : ℝ)..Real.pi,
                  f α * deriv (fun β ↦ hurwitzG m β / Real.sin β ^ 2) α) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub (hbase_int.const_mul Real.pi)
              (hderiv_int.const_mul (Real.pi * s ^ 2)),
            intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
          rw [testCurve_deriv_isotopicArea m hm s hs0 hs hα]; ring
        linarith
    have h0 := heval 0 le_rfl (inv_pos.mpr hm_pos)
    have ht' := heval t (by dsimp [t]; positivity) ht_lt
    exact mul_left_cancel₀ (by dsimp [t]; positivity : Real.pi * t ^ 2 ≠ 0) (by linarith)
  have hsine : ∀ n : ℕ, 2 ≤ n →
      ∫ α in (0 : ℝ)..Real.pi, f α * Real.sin ((n : ℝ) * α) =
        b * (-1 : ℝ) ^ n / (n : ℝ) := fun n hn ↦ by
    by_cases hn2 : n = 2
    · subst hn2
      have h3 := hmoment 3 (by omega)
      have hrew : ∫ α in (0 : ℝ)..Real.pi, f α * deriv (fun β ↦ hurwitzG 3 β / Real.sin β ^ 2) α =
          8 * ∫ α in (0 : ℝ)..Real.pi, f α * Real.sin ((2 : ℕ) * α) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
          intervalIntegral.integral_of_le Real.pi_pos.le,
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
        have hd := deriv_hurwitzG_div_sin_sq_odd 0 hα
        simp only [Finset.sum_range_one, mul_zero, zero_add] at hd
        rw [hd]; norm_num; ring
      rw [hrew] at h3; norm_num at h3 ⊢; linarith
    · by_cases hodd : n % 2 = 1
      · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * r + 3 := ⟨(n - 3) / 2, by omega⟩
        have h1 := hmoment (2 * (r + 1)) (by omega)
        have h2 := hmoment (2 * (r + 1 + 1)) (by omega)
        have hdiff : ∫ α in (0 : ℝ)..Real.pi,
            (f α * deriv (fun β ↦ hurwitzG (2 * (r + 1 + 1)) β / Real.sin β ^ 2) α -
              f α * deriv (fun β ↦ hurwitzG (2 * (r + 1)) β / Real.sin β ^ 2) α) =
            -(2 * ((2 * r + 3 : ℕ) : ℝ) ^ 2) *
              ∫ α in (0 : ℝ)..Real.pi, f α * Real.sin (((2 * r + 3 : ℕ) : ℝ) * α) := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
          rw [deriv_hurwitzG_div_sin_sq_even (r + 1) hα, deriv_hurwitzG_div_sin_sq_even r hα,
            Finset.sum_range_succ, show 2 * (r + 1) + 1 = 2 * r + 3 by omega]; ring
        rw [intervalIntegral.integral_sub
          (intervalIntegrable_mul_deriv_hurwitzG hf_cont hf_bigO (m := 2 * (r + 1 + 1)) (by omega))
          (intervalIntegrable_mul_deriv_hurwitzG hf_cont hf_bigO (m := 2 * (r + 1)) (by omega)),
          h1, h2] at hdiff
        have hpow : (-1 : ℝ) ^ (2 * r + 3) = -1 := by
          rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
          ring
        have hne : ((2 * r + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]; push_cast at hdiff hne ⊢
        have hfac : (2 * (r : ℝ) + 3) * ((2 * (r : ℝ) + 3) *
            (∫ α in (0 : ℝ)..Real.pi, f α * Real.sin ((2 * (r : ℝ) + 3) * α)) + b) = 0 := by
          linarith
        have := (mul_eq_zero.mp hfac).resolve_left hne
        field_simp [hne]; linarith
      · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * (r + 2) := ⟨(n - 4) / 2, by omega⟩
        have h1 := hmoment (2 * r + 3) (by omega)
        have h2 := hmoment (2 * (r + 1) + 3) (by omega)
        have hdiff : ∫ α in (0 : ℝ)..Real.pi,
            (f α * deriv (fun β ↦ hurwitzG (2 * (r + 1) + 3) β / Real.sin β ^ 2) α -
              f α * deriv (fun β ↦ hurwitzG (2 * r + 3) β / Real.sin β ^ 2) α) =
            (2 * ((2 * (r + 2) : ℕ) : ℝ) ^ 2) *
              ∫ α in (0 : ℝ)..Real.pi, f α * Real.sin (((2 * (r + 2) : ℕ) : ℝ) * α) := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
            intervalIntegral.integral_of_le Real.pi_pos.le,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
          rw [deriv_hurwitzG_div_sin_sq_odd (r + 1) hα, deriv_hurwitzG_div_sin_sq_odd r hα,
            Finset.sum_range_succ, show r + 1 + 1 = r + 2 by omega]; ring
        rw [intervalIntegral.integral_sub
          (intervalIntegrable_mul_deriv_hurwitzG hf_cont hf_bigO (m := 2 * (r + 1) + 3) (by omega))
          (intervalIntegrable_mul_deriv_hurwitzG hf_cont hf_bigO (m := 2 * r + 3) (by omega)),
          h1, h2] at hdiff
        have hne : ((2 * (r + 2) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [pow_mul, neg_one_sq, one_pow]; push_cast at hdiff hne ⊢
        have hfac : (2 * ((r : ℝ) + 2)) * ((2 * ((r : ℝ) + 2)) *
            (∫ α in (0 : ℝ)..Real.pi, f α * Real.sin (2 * ((r : ℝ) + 2) * α)) - b) = 0 := by
          linarith
        have := (mul_eq_zero.mp hfac).resolve_left hne
        field_simp [hne]; linarith
  set lam : ℝ := -b / Real.pi
  set c₁ : ℝ := (2 / Real.pi) * ∫ α in (0 : ℝ)..Real.pi, (f α - lam * α) * Real.sin α
  let g : ℝ → ℝ := fun α ↦ f α - lam * α - c₁ * Real.sin α
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) :=
    (hf_cont.sub (continuous_const.mul continuous_id).continuousOn).sub
      (continuous_const.mul Real.continuous_sin).continuousOn
  have hg_int : IntegrableOn g (Set.Ioc 0 Real.pi) volume :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hg_orth : ∀ k : ℕ, 0 < k →
      ∫ x in (0 : ℝ)..Real.pi, g x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0)) = 0 :=
    fun k hk ↦ by
      rw [show (fun x ↦ g x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (Real.pi - 0))) =
          fun x ↦ g x * Real.sin ((k : ℝ) * x) from funext fun x ↦ by
            congr 2; field_simp [Real.pi_ne_zero]; ring]
      have hf_s : IntervalIntegrable (fun x ↦ f x * Real.sin ((k : ℝ) * x)) volume 0 Real.pi :=
        (hf_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc
          Real.pi_pos.le
      have hl_s : IntervalIntegrable (fun x ↦ lam * (x * Real.sin ((k : ℝ) * x)))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hc_s : IntervalIntegrable (fun x ↦ c₁ * (Real.sin x * Real.sin ((k : ℝ) * x)))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [show (fun x ↦ g x * Real.sin ((k : ℝ) * x)) =
          fun x ↦ (f x * Real.sin ((k : ℝ) * x) - lam * (x * Real.sin ((k : ℝ) * x))) -
            c₁ * (Real.sin x * Real.sin ((k : ℝ) * x)) from funext fun x ↦ by dsimp [g]; ring,
        intervalIntegral.integral_sub (hf_s.sub hl_s) hc_s, intervalIntegral.integral_const_mul]
      by_cases hk1 : k = 1
      · subst hk1
        rw [integral_sin_mul_sin_nat_zero_pi le_rfl]; simp only [Nat.cast_one, one_mul, ite_true]
        rw [show (fun x ↦ f x * Real.sin x - lam * (x * Real.sin x)) =
            fun x ↦ (f x - lam * x) * Real.sin x from funext fun x ↦ by ring]
        dsimp only [c₁]; field_simp [Real.pi_ne_zero]; ring
      · rw [intervalIntegral.integral_sub hf_s hl_s, intervalIntegral.integral_const_mul,
          hsine k (by omega), integral_mul_sin_nat_zero_pi hk,
          integral_sin_mul_sin_nat_zero_pi hk,
          ite_eq_right_iff.mpr (fun h ↦ (hk1 h).elim), mul_zero, sub_zero]
        dsimp only [lam]; field_simp [Real.pi_ne_zero]; ring
  have hf_form : ∀ w ∈ Set.Icc 0 Real.pi, f w = lam * w + c₁ * Real.sin w := fun w hw ↦ by
    have h0 := eq_zero_on_Icc_of_continuousOn_of_ae_eq_zero hg_cont
      (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int hg_orth) w hw
    dsimp only [g] at h0; linarith
  have hc1_eq : c₁ = -lam := by
    have hlim0 : Tendsto (fun w : ℝ ↦ f w / w) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have h1 : (fun w : ℝ ↦ f w / w) =O[nhdsWithin 0 (Set.Ioi 0)] (fun w : ℝ ↦ w ^ 2) := by
        have hbig : f =O[nhdsWithin 0 (Set.Ioi 0)] (fun w : ℝ ↦ w ^ 3) :=
          hf_bigO.mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        refine (hbig.mul (isBigO_refl (fun w : ℝ ↦ w⁻¹) _)).congr'
          (Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [div_eq_mul_inv]) ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        field_simp [ne_of_gt hw]
      have hsq0 : Tendsto (fun w : ℝ ↦ w ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      exact h1.trans_tendsto hsq0
    have hlim1 : Tendsto (fun w : ℝ ↦ f w / w) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (lam + c₁)) := by
      have hsin_lim : Tendsto (fun w : ℝ ↦ Real.sin w / w) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
        simpa [Real.cos_zero, Real.sin_zero, div_eq_inv_mul] using
          (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      refine (by simpa using tendsto_const_nhds.add (hsin_lim.const_mul c₁) :
        Tendsto (fun w : ℝ ↦ lam + c₁ * (Real.sin w / w)) _ _).congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds Real.pi_pos] with w hwpi hw0
      rw [hf_form w ⟨hw0.le, hwpi.le⟩]; field_simp [ne_of_gt hw0]
    linarith [tendsto_nhds_unique hlim0 hlim1]
  have hf_final : ∀ w ∈ Set.Icc 0 Real.pi, f w = lam * (w - Real.sin w) := fun w hw ↦ by
    rw [hf_form w hw, hc1_eq]; ring
  have hb_eq : b = -Real.pi * lam := by dsimp only [lam]; field_simp [Real.pi_ne_zero]
  have ha_eq : a = lam / 2 := by
    let γ₀ := SupportConvexCurve.circle 1 zero_lt_one
    have h1 := hf_eq γ₀
    have hclosed : IsClosed γ₀.body := by
      rw [SupportConvexCurve.body_def,
        show {x : EuclideanSpace ℝ (Fin 2) | ∀ ψ : ℝ, ⟪x, unitOuterNormal ψ⟫ ≤ γ₀.h ψ} =
          ⋂ ψ : ℝ, {x | ⟪x, unitOuterNormal ψ⟫ ≤ γ₀.h ψ} by ext x; simp]
      exact isClosed_iInter fun ψ ↦ isClosed_le (continuous_id.inner continuous_const)
        continuous_const
    have hcongr : ∫ P in (γ₀.body)ᶜ, f (visualAngle γ₀ P) =
        lam * ∫ P in (γ₀.body)ᶜ, (visualAngle γ₀ P - Real.sin (visualAngle γ₀ P)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hclosed.measurableSet.compl fun P hP ↦ ?_
      have hm := visualAngle_mem_Ioo_of_notMem_body γ₀ hP
      exact hf_final _ ⟨hm.1.le, hm.2.le⟩
    rw [hcongr, crofton_formula γ₀, SupportConvexCurve.circle_perimeter,
      SupportConvexCurve.circle_area, hb_eq] at h1
    have hfac : (2 * a - lam) * Real.pi ^ 2 = 0 := by linarith
    have := (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 Real.pi_ne_zero)
    linarith
  exact ⟨lam, hf_final, ha_eq, hb_eq⟩

/-- Counterexample refuting the literal `2(k² + 1)` coefficient printed in Eq. `(2602)`
(`arxiv-org.tex:750`) on the strictly convex curve `testCurve 2` at `t = 1/6`, `α = π/2`: the true
series (`hasSum_isotopicArea_mul_sin_half_sq`) carries `2(k² - 1)` and differs by `π / 36 > 0`. -/
theorem erratum_eq_2602_counterexample :
    ∃ (γ : SupportConvexCurve) (α : ℝ), α ∈ Set.Ioo 0 Real.pi ∧
      ¬ HasSum
        (fun k : ℕ ↦
          (Real.pi / (4 * Real.cos (α / 2) ^ 2)) *
            (2 * (((k + 2 : ℕ) : ℝ) ^ 2 + 1) * Real.cos (α / 2) ^ 2 + hurwitzG (k + 2) α) *
            fourierAmpSq γ (k + 2))
        (isotopicArea γ α * Real.sin (α / 2) ^ 2 - γ.area) := by
  let γ : SupportConvexCurve :=
    testCurve 2 (by omega) (1 / 6) (by norm_num) (by norm_num)
  have hα : Real.pi / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨γ, Real.pi / 2, hα, fun hbad ↦ ?_⟩
  have hgood := hasSum_isotopicArea_mul_sin_half_sq γ hα
  have hdiff := hbad.sub hgood
  rw [sub_self] at hdiff
  have hch : Real.cos (Real.pi / 2 / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  have hsimpl :
      HasSum (fun k : ℕ ↦ Real.pi * fourierAmpSq γ (k + 2)) 0 := by
    refine hdiff.congr_fun fun k ↦ ?_
    field_simp [hch]; ring
  have hle : Real.pi * fourierAmpSq γ (0 + 2) ≤ 0 :=
    le_hasSum hsimpl 0 fun k _ ↦ mul_nonneg Real.pi_pos.le (fourierAmpSq_nonneg γ _)
  have hamp : fourierAmpSq γ 2 = (1 / 6 : ℝ) ^ 2 := by
    simpa [γ] using
      testCurve_fourierAmpSq 2 (by omega) (1 / 6) (by norm_num) (by norm_num) (k := 2) (by omega)
  rw [zero_add, hamp] at hle
  linarith [Real.pi_pos]

end Papers.arxiv_2404_08349

end
