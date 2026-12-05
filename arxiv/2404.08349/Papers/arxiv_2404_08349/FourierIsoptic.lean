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

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2404_08349.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Fourier Analysis of Support Functions and Isoptic Areas

This module establishes the Fourier-analytic bridge between complex Fourier coefficients on
`[0, 2π]` and the real trigonometric Fourier coefficients of a planar convex curve's support
function, derives Parseval identities for the support function, its derivative, the enclosed area,
shifted products, and the directional width, and proves the exact Fourier expansion of the
`α`-isoptic enclosed area `F(α)` together with Hurwitz's trigonometric identities, direct integral
representation, translation invariance, and evaluation on circles.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Geometry MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2404_08349

/-! ### Private Fourier and Summation Helpers -/

private theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private theorem fourier_coe_two_pi (n : ℤ) (φ : ℝ) :
    (fourier n (φ : AddCircle (2 * Real.pi - 0)) : ℂ) =
      Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
  rw [fourier_coe_apply, sub_zero]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  congr 1; push_cast; field_simp [hpi]

private theorem memLp_two_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
  (hf.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc measurableSet_Ioc
    (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).mono_exponent le_top

private theorem hasSum_int_pair {f : ℤ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun k : ℕ ↦ f (k + 1 : ℤ) + f (-(k + 1 : ℤ))) (S - f 0) := by
  let ι₁ : ℕ → ℤ := fun k ↦ (k + 1 : ℤ)
  let ι₂ : ℕ → ℤ := fun k ↦ -(k + 1 : ℤ)
  have hι₁ : Function.Injective ι₁ := fun _ _ h ↦ by dsimp [ι₁] at h; omega
  have hι₂ : Function.Injective ι₂ := fun _ _ h ↦ by dsimp [ι₂] at h; omega
  have hs₁ := hf.summable.comp_injective hι₁
  have hs₂ := hf.summable.comp_injective hι₂
  have h1 : HasSum ((Set.range ι₁).indicator f) (∑' k : ℕ, f (ι₁ k)) := by
    rw [← hι₁.hasSum_iff (fun _ hx ↦ Set.indicator_of_notMem hx f)]
    simpa [Function.comp_def, Set.indicator_of_mem (Set.mem_range_self _)] using hs₁.hasSum
  have h2 : HasSum ((Set.range ι₂).indicator f) (∑' k : ℕ, f (ι₂ k)) := by
    rw [← hι₂.hasSum_iff (fun _ hx ↦ Set.indicator_of_notMem hx f)]
    simpa [Function.comp_def, Set.indicator_of_mem (Set.mem_range_self _)] using hs₂.hasSum
  have hr₁ : Set.range ι₁ = {n : ℤ | 0 < n} := Set.ext fun n ↦ by
    simp only [Set.mem_range, Set.mem_ofPred_eq, ι₁]
    exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hn ↦ ⟨(n - 1).toNat, by omega⟩⟩
  have hr₂ : Set.range ι₂ = {n : ℤ | n < 0} := Set.ext fun n ↦ by
    simp only [Set.mem_range, Set.mem_ofPred_eq, ι₂]
    exact ⟨fun ⟨k, hk⟩ ↦ by omega, fun hn ↦ ⟨(-n - 1).toNat, by omega⟩⟩
  have heq := ((((hasSum_pi_single (0 : ℤ) (f 0)).add h1).add h2).congr_fun fun n ↦ by
    rw [hr₁, hr₂]; rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [Pi.single_eq_of_ne hn.ne, hn, not_lt.mpr hn.le]
    · simp
    · simp [Pi.single_eq_of_ne hn.ne', hn, not_lt.mpr hn.le]).unique hf
  have hadd : (∑' k : ℕ, (f ∘ ι₁) k) + (∑' k : ℕ, (f ∘ ι₂) k) = S - f 0 := by
    simp only [Function.comp_def]; linarith
  exact hadd ▸ (hs₁.hasSum.add hs₂.hasSum)

private theorem hasSum_odd_of_even_eq_zero {g : ℕ → ℝ} {S : ℝ} (hg : HasSum g S)
    (heven : ∀ m : ℕ, g (2 * m) = 0) : HasSum (fun m : ℕ ↦ g (2 * m + 1)) S := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  exact (hinj.hasSum_iff (f := g) fun k hk ↦ by
    have : k % 2 = 0 := by by_contra h; exact hk ⟨k / 2, by dsimp; omega⟩
    rw [show k = 2 * (k / 2) by omega]; exact heven (k / 2)).mpr hg

private theorem cexp_int_mul_pi (k : ℤ) :
    Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show Complex.I * (k : ℂ) * (Real.pi : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem cexp_I_mul_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem re_ofReal_mul_exp_mul_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

private theorem norm_sq_one_add_sub_one_sub (w : ℂ) :
    ‖1 + w‖ ^ 2 - ‖1 - w‖ ^ 2 = 4 * w.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]; ring

private theorem sin_half_sq_div_sin_sq {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    Real.sin (α / 2) ^ 2 / Real.sin α ^ 2 = 1 / (4 * Real.cos (α / 2) ^ 2) := by
  have hsh : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
  have hch : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩).ne'
  rw [show Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]]
  field_simp [hsh, hch]; ring

private theorem two_add_two_cos_div_sin_sq {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    (2 + 2 * Real.cos α) / Real.sin α ^ 2 = 1 / Real.sin (α / 2) ^ 2 := by
  have hsh : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have h1p : 0 < 1 + Real.cos α := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hα.1.le (le_refl Real.pi) hα.2
    rw [Real.cos_pi] at this; linarith
  rw [show Real.sin α ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) by
      nlinarith [Real.sin_sq_add_cos_sq α],
    show 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 by linarith]
  field_simp [hsh.ne', h1p.ne']

/-! ### 1. Bridge Between Complex and Real Fourier Coefficients -/

/-- The zeroth cosine Fourier coefficient of `γ.h` equals `L / π`. -/
theorem realFourierCosCoeff_zero (γ : SupportConvexCurve) :
    realFourierCosCoeff γ 0 = γ.perimeter / Real.pi := by
  rw [realFourierCosCoeff_def, SupportConvexCurve.perimeter_def]; simp [div_eq_mul_inv, mul_comm]

/-- The zeroth complex Fourier coefficient of `γ.h` on `[0, 2π]` equals `L / (2π)`. -/
theorem fourierCoeffOn_h_zero (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi) :
    fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) 0 = ((γ.perimeter / (2 * Real.pi) : ℝ) : ℂ) := by
  rw [fourierCoeffOn_eq_integral, SupportConvexCurve.perimeter_def]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, Complex.real_smul]
  rw [intervalIntegral.integral_ofReal]; push_cast; ring

/-- Relation between the `k`-th complex Fourier coefficient of `γ.h` and its real cosine and sine
Fourier coefficients `a_k, b_k`. -/
theorem fourierCoeffOn_h_nat (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi)
    (k : ℕ) :
    fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k : ℤ) =
      (1 / 2 : ℂ) *
        ((realFourierCosCoeff γ k : ℂ) - Complex.I * (realFourierSinCoeff γ k : ℂ)) := by
  rw [fourierCoeffOn_eq_integral, realFourierCosCoeff_def, realFourierSinCoeff_def]
  have hint : (fun φ : ℝ ↦ fourier (-(k : ℤ)) (φ : AddCircle (2 * Real.pi - 0)) • (γ.h φ : ℂ)) =
      fun φ : ℝ ↦ ((γ.h φ * Real.cos ((k : ℝ) * φ) : ℝ) : ℂ) -
        Complex.I * ((γ.h φ * Real.sin ((k : ℝ) * φ) : ℝ) : ℂ) := funext fun φ ↦ by
    rw [smul_eq_mul, fourier_coe_two_pi, show Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (φ : ℂ) =
      Complex.I * ((-((k : ℝ) * φ) : ℝ) : ℂ) by push_cast; ring, cexp_I_mul_real,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hc : IntervalIntegrable (fun φ : ℝ ↦ ((γ.h φ * Real.cos ((k : ℝ) * φ) : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := (Complex.continuous_ofReal.comp (γ.continuous_h.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hs : IntervalIntegrable
      (fun φ : ℝ ↦ Complex.I * ((γ.h φ * Real.sin ((k : ℝ) * φ) : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := (continuous_const.mul (Complex.continuous_ofReal.comp
    (γ.continuous_h.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [hint, intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  simp only [sub_zero, Complex.real_smul]; push_cast; ring

/-- Conjugate symmetry of complex Fourier coefficients of the real-valued support function `γ.h`. -/
theorem fourierCoeffOn_h_neg (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi) (n : ℤ) :
    fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (-n) =
      starRingEnd ℂ (fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) n) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [neg_neg, sub_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]; congr 1
  have hint : IntervalIntegrable (fun φ : ℝ ↦ fourier (-n) (φ : AddCircle (2 * Real.pi - 0)) •
      (γ.h φ : ℂ)) volume 0 (2 * Real.pi) := ((Complex.continuous_ofReal.comp
    γ.continuous_h).intervalIntegrable (μ := volume) 0 (2 * Real.pi)).fourier_smul _ (-n)
  change _ = Complex.conjCLE.toContinuousLinearMap (∫ φ in (0 : ℝ)..(2 * Real.pi), _)
  rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint]
  congr 1; ext φ
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul,
    fourier_coe_two_pi, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_I, mul_comm]

/-- Squared modulus of the `k`-th complex Fourier coefficient equals `fourierAmpSq γ k / 4`. -/
theorem norm_sq_fourierCoeffOn_h_nat (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi)
    (k : ℕ) :
    ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k : ℤ)‖ ^ 2 = fourierAmpSq γ k / 4 := by
  rw [fourierCoeffOn_h_nat γ h2pi k, fourierAmpSq_def, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; ring

/-- Translation of the angle argument multiplies the `n`-th complex Fourier coefficient of `γ.h` by
`e^{i n c}`. -/
theorem fourierCoeffOn_h_shift (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi)
    (c : ℝ) (n : ℤ) :
    fourierCoeffOn h2pi (fun φ ↦ (γ.h (φ + c) : ℂ)) n =
      Complex.exp (Complex.I * (n : ℂ) * (c : ℂ)) *
        fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul, smul_eq_mul]
  let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ)) * (γ.h u : ℂ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp only [g, γ.periodic_h u]; congr 1
    rw [show Complex.I * ((-n : ℤ) : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [show (fun φ : ℝ ↦ (fourier (-n) (φ : AddCircle (2 * Real.pi - 0)) : ℂ) *
        (γ.h (φ + c) : ℂ)) = fun φ ↦ Complex.exp (Complex.I * (n : ℂ) * (c : ℂ)) * g (φ + c) from
      funext fun φ ↦ by rw [fourier_coe_two_pi]; simp only [g, ← mul_assoc, ← Complex.exp_add]
                        congr 2; push_cast; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right g c, zero_add,
    show ∫ x in c..(2 * Real.pi + c), g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g x by
      simpa [add_comm c (2 * Real.pi)] using hg_per.intervalIntegral_add_eq c 0,
    show g = fun φ : ℝ ↦ (fourier (-n) (φ : AddCircle (2 * Real.pi - 0)) : ℂ) * (γ.h φ : ℂ) from
      funext fun φ ↦ by rw [fourier_coe_two_pi]]; ring

/-! ### 2. Parseval Identities for Support Function, Derivative, Area, and Width -/

/-- Parseval identity for `γ.h`:
`∑_{k ≥ 1} π (a_k² + b_k²) = ∫₀²π h(φ)² dφ - L² / (2π)`. -/
theorem hasSum_integral_h_sq (γ : SupportConvexCurve) :
    HasSum (fun k : ℕ ↦ Real.pi * fourierAmpSq γ (k + 1))
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) - γ.perimeter ^ 2 / (2 * Real.pi)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  have hL2 : MemLp (fun φ : ℝ ↦ (γ.h φ : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    memLp_two_of_continuous (Complex.continuous_ofReal.comp γ.continuous_h)
  have hsum := hasSum_int_pair ((hasSum_sq_fourierCoeffOn h2pi hL2).mul_left (2 * Real.pi))
  rw [show 2 * Real.pi * ((2 * Real.pi - 0)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖(γ.h φ : ℂ)‖ ^ 2) -
      2 * Real.pi * ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) 0‖ ^ 2 =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) - γ.perimeter ^ 2 / (2 * Real.pi) by
    rw [fourierCoeffOn_h_zero γ h2pi, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
    congr 1
    · exact intervalIntegral.integral_congr fun φ _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · field_simp [Real.pi_ne_zero]] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, fourierCoeffOn_h_neg γ h2pi,
    Complex.norm_conj, norm_sq_fourierCoeffOn_h_nat γ h2pi (k + 1)]; ring

/-- Parseval identity for `deriv γ.h`:
`∑_{k ≥ 1} π k² (a_k² + b_k²) = ∫₀²π h'(φ)² dφ`. -/
theorem hasSum_integral_deriv_h_sq (γ : SupportConvexCurve) :
    HasSum (fun k : ℕ ↦ Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * fourierAmpSq γ (k + 1))
      (∫ φ in (0 : ℝ)..(2 * Real.pi), deriv γ.h φ ^ 2) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  have hcd : ContDiff ℝ 1 (fun φ ↦ (γ.h φ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hd : ∀ᵐ t, t ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      HasDerivAt (fun φ ↦ (γ.h φ : ℂ)) ((deriv γ.h t : ℝ) : ℂ) t :=
    Filter.Eventually.of_forall fun t _ ↦
      (((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero t).hasDerivAt).ofReal_comp
  have hL2 : MemLp (fun φ : ℝ ↦ ((deriv γ.h φ : ℝ) : ℂ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    memLp_two_of_continuous (Complex.continuous_ofReal.comp γ.continuous_deriv_h)
  have hsum := hasSum_int_pair ((TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn h2pi
    hcd.contDiffOn.absolutelyContinuousOnInterval hd
    (by simpa using congrArg ((↑) : ℝ → ℂ) (γ.periodic_h 0).symm) hL2).mul_left (2 * Real.pi))
  rw [show 2 * Real.pi * ((2 * Real.pi - 0)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖((deriv γ.h φ : ℝ) : ℂ)‖ ^ 2) -
      2 * Real.pi * ((2 * Real.pi * ((0 : ℤ) : ℝ) / (2 * Real.pi - 0)) ^ 2 *
        ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) 0‖ ^ 2) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), deriv γ.h φ ^ 2 by
    simp only [Int.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, fourierCoeffOn_h_neg γ h2pi,
    Complex.norm_conj, norm_sq_fourierCoeffOn_h_nat γ h2pi (k + 1), sub_zero]
  push_cast; field_simp [Real.pi_ne_zero]; ring

/-- Hurwitz's Fourier series for the isoperimetric deficit `L² / (4π) - A`. -/
theorem hasSum_area (γ : SupportConvexCurve) :
    HasSum (fun k : ℕ ↦ (Real.pi / 2) * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * fourierAmpSq γ (k + 2))
      (γ.perimeter ^ 2 / (4 * Real.pi) - γ.area) := by
  have hdiff := ((hasSum_integral_deriv_h_sq γ).sub (hasSum_integral_h_sq γ)).mul_left (1 / 2)
  rw [show (1 / 2 : ℝ) * ((∫ φ in (0 : ℝ)..(2 * Real.pi), deriv γ.h φ ^ 2) -
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) - γ.perimeter ^ 2 / (2 * Real.pi))) =
      γ.perimeter ^ 2 / (4 * Real.pi) - γ.area by
    rw [SupportConvexCurve.area_def, intervalIntegral.integral_sub
      (show IntervalIntegrable (fun φ ↦ γ.h φ ^ 2) volume 0 (2 * Real.pi) from
        (γ.continuous_h.pow 2).intervalIntegrable _ _)
      (show IntervalIntegrable (fun φ ↦ deriv γ.h φ ^ 2) volume 0 (2 * Real.pi) from
        (γ.continuous_deriv_h.pow 2).intervalIntegrable _ _)]; ring,
    ← hasSum_nat_add_iff' 1] at hdiff
  rw [show ∑ i ∈ Finset.range 1, (1 / 2 : ℝ) * (Real.pi * ((i + 1 : ℕ) : ℝ) ^ 2 *
      fourierAmpSq γ (i + 1) - Real.pi * fourierAmpSq γ (i + 1)) = 0 by simp, sub_zero] at hdiff
  exact hdiff.congr_fun fun _ ↦ by ring

/-- Shifted Parseval identity for `∫₀²π h(φ) h(φ + π - α) dφ` via polarization. -/
theorem hasSum_integral_h_mul_shift (γ : SupportConvexCurve) (α : ℝ) :
    HasSum (fun k : ℕ ↦ Real.pi * (-1 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α) *
        fourierAmpSq γ (k + 1))
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * γ.h (φ + Real.pi - α)) -
        γ.perimeter ^ 2 / (2 * Real.pi)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  let f₁ : ℝ → ℂ := fun φ ↦ (γ.h φ : ℂ)
  let f₂ : ℝ → ℂ := fun φ ↦ (γ.h (φ + (Real.pi - α)) : ℂ)
  have hf₁c : Continuous f₁ := Complex.continuous_ofReal.comp γ.continuous_h
  have hf₂c : Continuous f₂ :=
    Complex.continuous_ofReal.comp (γ.continuous_h.comp (continuous_id.add continuous_const))
  have hsum := hasSum_int_pair (((hasSum_sq_fourierCoeffOn (f := fun φ ↦ f₁ φ + f₂ φ) h2pi
      (memLp_two_of_continuous (hf₁c.add hf₂c))).sub
    (hasSum_sq_fourierCoeffOn (f := fun φ ↦ f₁ φ - f₂ φ) h2pi
      (memLp_two_of_continuous (hf₁c.sub hf₂c)))).mul_left (Real.pi / 2))
  have hcoeff : ∀ n : ℤ, ‖fourierCoeffOn h2pi (fun φ ↦ f₁ φ + f₂ φ) n‖ ^ 2 -
      ‖fourierCoeffOn h2pi (fun φ ↦ f₁ φ - f₂ φ) n‖ ^ 2 =
      4 * (Complex.exp (Complex.I * (n : ℂ) * ((Real.pi - α : ℝ) : ℂ))).re *
        ‖fourierCoeffOn h2pi f₁ n‖ ^ 2 := fun n ↦ by
    set c := fourierCoeffOn h2pi f₁ n
    set w := Complex.exp (Complex.I * (n : ℂ) * ((Real.pi - α : ℝ) : ℂ))
    rw [TauCeti.fourierCoeffOn_add h2pi (hf₁c.intervalIntegrable _ _) (hf₂c.intervalIntegrable _ _),
      TauCeti.fourierCoeffOn_sub h2pi (hf₁c.intervalIntegrable _ _) (hf₂c.intervalIntegrable _ _),
      fourierCoeffOn_h_shift γ h2pi (Real.pi - α) n, show c + w * c = (1 + w) * c by ring,
      show c - w * c = (1 - w) * c by ring, norm_mul, norm_mul, mul_pow, mul_pow, ← sub_mul,
      norm_sq_one_add_sub_one_sub]
  rw [show Real.pi / 2 *
      (((2 * Real.pi - 0)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f₁ φ + f₂ φ‖ ^ 2) -
       ((2 * Real.pi - 0)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖f₁ φ - f₂ φ‖ ^ 2)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * γ.h (φ + Real.pi - α) by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, ← mul_sub, ← intervalIntegral.integral_sub
      (show IntervalIntegrable (fun φ ↦ ‖f₁ φ + f₂ φ‖ ^ 2) volume 0 (2 * Real.pi) from
        (((hf₁c.add hf₂c).norm).pow 2).intervalIntegrable _ _)
      (show IntervalIntegrable (fun φ ↦ ‖f₁ φ - f₂ φ‖ ^ 2) volume 0 (2 * Real.pi) from
        (((hf₁c.sub hf₂c).norm).pow 2).intervalIntegrable _ _),
      show (fun φ ↦ ‖f₁ φ + f₂ φ‖ ^ 2 - ‖f₁ φ - f₂ φ‖ ^ 2) =
        fun φ ↦ 4 * (γ.h φ * γ.h (φ + Real.pi - α)) from funext fun φ ↦ by
        simp only [f₁, f₂, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, add_sub_assoc]; ring,
      intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero]; ring,
    show Real.pi / 2 * (‖fourierCoeffOn h2pi (fun φ ↦ f₁ φ + f₂ φ) 0‖ ^ 2 -
      ‖fourierCoeffOn h2pi (fun φ ↦ f₁ φ - f₂ φ) 0‖ ^ 2) = γ.perimeter ^ 2 / (2 * Real.pi) by
    rw [hcoeff 0]; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.one_re,
      mul_one]
    rw [show f₁ = fun φ ↦ (γ.h φ : ℂ) from rfl, fourierCoeffOn_h_zero γ h2pi,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]; field_simp [Real.pi_ne_zero]; ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [hcoeff (k + 1 : ℤ), hcoeff (-(k + 1 : ℤ))]
  have hre : (Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * ((Real.pi - α : ℝ) : ℂ))).re =
      (-1 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α) := by
    rw [show Complex.I * ((k + 1 : ℤ) : ℂ) * ((Real.pi - α : ℝ) : ℂ) =
        Complex.I * ((k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) +
          ((-(((k + 1 : ℕ) : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, cexp_int_mul_pi,
      show (-1 : ℂ) ^ (k + 1 : ℤ) = (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) by
        rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; push_cast; rfl,
      re_ofReal_mul_exp_mul_I, Real.cos_neg]
  rw [show (Complex.exp (Complex.I * ((-(k + 1 : ℤ) : ℤ) : ℂ) * ((Real.pi - α : ℝ) : ℂ))).re =
      (-1 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α) by
    rw [show Complex.exp (Complex.I * ((-(k + 1 : ℤ) : ℤ) : ℂ) * ((Real.pi - α : ℝ) : ℂ)) =
        starRingEnd ℂ (Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * ((Real.pi - α : ℝ) : ℂ))) by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]; ring, Complex.conj_re, hre],
    hre, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, fourierCoeffOn_h_neg γ h2pi,
    Complex.norm_conj, norm_sq_fourierCoeffOn_h_nat γ h2pi (k + 1)]; ring

/-- Parseval identity for the squared directional width `width γ φ ^ 2`:
`∑_{m ≥ 1} 8π² (a_{2m}² + b_{2m}²) = 2π ∫₀²π a(φ)² dφ - 4 L²`. -/
theorem hasSum_integral_width_sq (γ : SupportConvexCurve) :
    HasSum (fun m : ℕ ↦ 8 * Real.pi ^ 2 * fourierAmpSq γ (2 * (m + 1)))
      (2 * Real.pi * (∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2) - 4 * γ.perimeter ^ 2) := by
  have hadd := ((hasSum_integral_h_sq γ).mul_left (4 * Real.pi)).add
    ((hasSum_integral_h_mul_shift γ 0).mul_left (4 * Real.pi))
  have hint_w : ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2 =
      2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) +
        2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * γ.h (φ + Real.pi - 0)) := by
    have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h (φ + Real.pi) ^ 2 =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2 := by
      rw [intervalIntegral.integral_comp_add_right (fun φ ↦ γ.h φ ^ 2) Real.pi, zero_add]
      have hper : Function.Periodic (fun φ ↦ γ.h φ ^ 2) (2 * Real.pi) := fun φ ↦ by
        simp [γ.periodic_h φ]
      simpa [add_comm Real.pi (2 * Real.pi)] using hper.intervalIntegral_add_eq Real.pi 0
    have hi1 : IntervalIntegrable (fun φ ↦ γ.h φ ^ 2) volume 0 (2 * Real.pi) :=
      (γ.continuous_h.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ ↦ γ.h (φ + Real.pi) ^ 2) volume 0 (2 * Real.pi) :=
      ((γ.continuous_h.comp (continuous_id.add continuous_const)).pow 2).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun φ ↦ 2 * (γ.h φ * γ.h (φ + Real.pi - 0)))
        volume 0 (2 * Real.pi) := (continuous_const.mul (γ.continuous_h.mul (γ.continuous_h.comp
      ((continuous_id.add continuous_const).sub continuous_const)))).intervalIntegrable _ _
    rw [show (fun φ ↦ width γ φ ^ 2) = fun φ ↦ (γ.h φ ^ 2 + γ.h (φ + Real.pi) ^ 2) +
        2 * (γ.h φ * γ.h (φ + Real.pi - 0)) from funext fun φ ↦ by
          simp only [width_apply, sub_zero]; ring,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      hshift, intervalIntegral.integral_const_mul]; ring
  rw [show 4 * Real.pi * ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ ^ 2) -
        γ.perimeter ^ 2 / (2 * Real.pi)) +
      4 * Real.pi * ((∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * γ.h (φ + Real.pi - 0)) -
        γ.perimeter ^ 2 / (2 * Real.pi)) =
      2 * Real.pi * (∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2) - 4 * γ.perimeter ^ 2 by
      rw [hint_w]; field_simp [Real.pi_ne_zero]; ring] at hadd
  refine (hasSum_odd_of_even_eq_zero hadd fun m ↦ by
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring).congr_fun fun m ↦ ?_
  simp only [mul_zero, Real.cos_zero, mul_one]
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]; ring

/-- If `γ.h` is `(2π / n)`-periodic, then `fourierAmpSq γ k = 0` whenever `n ∤ k`. -/
theorem fourierAmpSq_eq_zero_of_periodic (γ : SupportConvexCurve) (n : ℕ) (hn : 0 < n)
    (hper : Function.Periodic γ.h (2 * Real.pi / n)) (k : ℕ) (hndiv : ¬ n ∣ k) :
    fourierAmpSq γ k = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  set ζ : ℂ := Complex.exp (Complex.I * ((k : ℤ) : ℂ) * ((2 * Real.pi / n : ℝ) : ℂ))
  have hsh := fourierCoeffOn_h_shift γ h2pi (2 * Real.pi / n) (k : ℤ)
  rw [show (fun φ : ℝ ↦ (γ.h (φ + 2 * Real.pi / n) : ℂ)) = fun φ : ℝ ↦ (γ.h φ : ℂ) from
    funext fun φ ↦ congrArg ((↑) : ℝ → ℂ) (hper φ)] at hsh
  have hζ : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hkmZ : (k : ℤ) = m * (n : ℤ) := by
      exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mp
        (mul_right_cancel₀ h2piI (by push_cast at hm ⊢; linear_combination hm) :
          ((k : ℂ) / (n : ℂ)) = (m : ℂ))
    have hm_nn : 0 ≤ m := by
      by_contra hlt
      have : m * (n : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast hn)
      omega
    exact hndiv ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm_nn]; linarith [hkmZ]⟩
  have hc0 : fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k : ℤ) = 0 :=
    (mul_eq_zero.mp (show (ζ - 1) * fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k : ℤ) = 0 by
      linear_combination -hsh)).resolve_left (sub_ne_zero.mpr hζ)
  have hsq := norm_sq_fourierCoeffOn_h_nat γ h2pi k
  rw [hc0, norm_zero, zero_pow two_ne_zero] at hsq; linarith

/-! ### 3. Exact Parseval Formula for `isotopicArea` -/

/-- Exact formula for the `(k + 1)`-st complex Fourier coefficient of the `α`-isoptic curve
`z_α(φ) = toComplex (isotopicPoint γ φ α)`. -/
theorem fourierCoeffOn_isotopicPoint (γ : SupportConvexCurve) (h2pi : (0 : ℝ) < 2 * Real.pi)
    (α : ℝ) (k : ℤ) :
    fourierCoeffOn h2pi (fun φ ↦ toComplex (isotopicPoint γ φ α)) (k + 1) =
      (Complex.I / (Real.sin α : ℂ)) *
        (Complex.exp (-Complex.I * (α : ℂ)) +
          (-1 : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))) *
        fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) k := by
  let C : ℂ := Complex.I / (Real.sin α : ℂ)
  let g₁ : ℝ → ℂ := fun φ ↦ Complex.exp (-Complex.I * (α : ℂ)) * (γ.h φ : ℂ)
  let g₂ : ℝ → ℂ := fun φ ↦ (γ.h (φ + (Real.pi - α)) : ℂ)
  have h1 : IntervalIntegrable g₁ volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp γ.continuous_h)).intervalIntegrable _ _
  have h2 : IntervalIntegrable g₂ volume 0 (2 * Real.pi) := (Complex.continuous_ofReal.comp
    (γ.continuous_h.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  rw [fourierCoeffOn_eq_integral]
  have hint : (fun φ : ℝ ↦ fourier (-(k + 1)) (φ : AddCircle (2 * Real.pi - 0)) •
        toComplex (isotopicPoint γ φ α)) =
      fun φ : ℝ ↦ C * (fourier (-k) (φ : AddCircle (2 * Real.pi - 0)) • (g₁ φ + g₂ φ)) :=
    funext fun φ ↦ by
      rw [toComplex_isotopicPoint, smul_eq_mul, smul_eq_mul, fourier_coe_two_pi, fourier_coe_two_pi]
      simp only [C, g₁, g₂, add_sub_assoc]
      have he1 : Complex.exp (Complex.I * (-(k + 1) : ℤ) * (φ : ℂ)) *
          Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (φ : ℂ)) *
            Complex.exp (-Complex.I * (α : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (-(k + 1) : ℤ) * (φ : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ)) =
          Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (C * (γ.h φ : ℂ)) * he1 + (C * (γ.h (φ + (Real.pi - α)) : ℂ)) * he2
  rw [hint, intervalIntegral.integral_const_mul, Complex.real_smul, mul_left_comm,
    ← Complex.real_smul, ← fourierCoeffOn_eq_integral (hab := h2pi),
    TauCeti.fourierCoeffOn_add h2pi h1 h2, fourierCoeffOn.const_mul,
    fourierCoeffOn_h_shift γ h2pi (Real.pi - α) k,
    show Complex.exp (Complex.I * (k : ℂ) * ((Real.pi - α : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) by
      rw [show Complex.I * (k : ℂ) * ((Real.pi - α : ℝ) : ℂ) =
          Complex.I * (k : ℂ) * (Real.pi : ℂ) + (-Complex.I * (k : ℂ) * (α : ℂ)) by
        push_cast; ring, Complex.exp_add, cexp_int_mul_pi]]; ring

private theorem norm_sq_iso_factor (α : ℝ) (k : ℤ) :
    ‖Complex.exp (-Complex.I * (α : ℂ)) +
        (-1 : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))‖ ^ 2 =
      2 + 2 * (-1 : ℝ) ^ k * Real.cos (((k : ℝ) - 1) * α) := by
  let u : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  let v : ℂ := (-1 : ℂ) ^ k * Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ))
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-α)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    rw [show -Complex.I * (k : ℂ) * (α : ℂ) = ((-(k : ℝ) * α : ℝ) : ℂ) * Complex.I by
      push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I (-(k : ℝ) * α)
  rw [show ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring, hu, hv,
    show (u * starRingEnd ℂ v).re = (-1 : ℝ) ^ k * Real.cos (((k : ℝ) - 1) * α) by
      rw [show starRingEnd ℂ v = (-1 : ℂ) ^ k * Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) by
          simp only [v, map_mul, map_zpow₀, map_neg, map_one, ← Complex.exp_conj]
          congr 2; simp [Complex.conj_I],
        show u * ((-1 : ℂ) ^ k * Complex.exp (Complex.I * (k : ℂ) * (α : ℂ))) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (((((k : ℝ) - 1) * α : ℝ) : ℂ) * Complex.I) by
          rw [show (((-1 : ℝ) ^ k : ℝ) : ℂ) = (-1 : ℂ) ^ k by
            rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]]
          dsimp only [u]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring,
        re_ofReal_mul_exp_mul_I]]; ring

private theorem contDiff_toComplex_isotopicPoint (γ : SupportConvexCurve) (α : ℝ) :
    ContDiff ℝ 1 (fun φ ↦ toComplex (isotopicPoint γ φ α)) := by
  rw [show (fun φ ↦ toComplex (isotopicPoint γ φ α)) = fun φ ↦ (Complex.I / (Real.sin α : ℂ)) *
      ((γ.h φ : ℂ) * Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) +
        (γ.h (φ + Real.pi - α) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) from
    funext fun φ ↦ toComplex_isotopicPoint γ φ α]
  have h1 : ContDiff ℝ 1 (fun φ : ℝ ↦ (γ.h φ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  exact contDiff_const.mul
    ((h1.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))))).add
    ((h1.comp ((contDiff_id.add contDiff_const).sub contDiff_const)).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))))

/-- Exact Fourier–Parseval series for the `α`-isoptic enclosed area `F(α)`. -/
theorem hasSum_isotopicArea (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun k : ℕ ↦ (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α * fourierAmpSq γ (k + 2))
      (isotopicArea γ α - γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  let z : ℝ → ℂ := fun φ ↦ toComplex (isotopicPoint γ φ α)
  have hcd : ContDiff ℝ 1 z := contDiff_toComplex_isotopicPoint γ α
  have hab : z 0 = z (2 * Real.pi) := by
    simp only [z, toComplex_isotopicPoint]
    rw [show γ.h (2 * Real.pi) = γ.h 0 by simpa using γ.periodic_h 0,
      show γ.h (2 * Real.pi + Real.pi - α) = γ.h (0 + Real.pi - α) by
        rw [show 2 * Real.pi + Real.pi - α = (0 + Real.pi - α) + 2 * Real.pi by ring]
        exact γ.periodic_h _,
      show Complex.exp (Complex.I * ((2 * Real.pi - α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((0 - α : ℝ) : ℂ)) by
        rw [show Complex.I * ((2 * Real.pi - α : ℝ) : ℂ) =
            Complex.I * ((0 - α : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one],
      show Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) by
        rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero]]
  have harea : HasSum (fun n : ℤ ↦ Real.pi * (n : ℝ) * ‖fourierCoeffOn h2pi z n‖ ^ 2)
      (isotopicArea γ α) := by
    rw [isotopicArea_def]
    exact TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea h2pi
      hcd.contDiffOn.absolutelyContinuousOnInterval
      (Filter.Eventually.of_forall fun t _ ↦ (hcd.differentiable one_ne_zero t).hasDerivAt)
      hab (memLp_two_of_continuous (hcd.continuous_deriv le_rfl))
  have hshift : HasSum (fun k : ℤ ↦ Real.pi * ((k + 1 : ℤ) : ℝ) *
      ‖fourierCoeffOn h2pi z (k + 1)‖ ^ 2) (isotopicArea γ α) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr harea
  have hterm : ∀ k : ℤ, (Real.pi / Real.sin α ^ 2) * ((k : ℝ) + 1) *
      (2 + 2 * (-1 : ℝ) ^ k * Real.cos (((k : ℝ) - 1) * α)) *
      ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) k‖ ^ 2 =
      Real.pi * ((k + 1 : ℤ) : ℝ) * ‖fourierCoeffOn h2pi z (k + 1)‖ ^ 2 := fun k ↦ by
    rw [show z = fun φ ↦ toComplex (isotopicPoint γ φ α) from rfl,
      fourierCoeffOn_isotopicPoint γ h2pi α k, norm_mul, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, div_pow, one_pow, sq_abs,
      norm_sq_iso_factor]; push_cast; ring
  have hpair := hasSum_int_pair (hshift.congr_fun hterm)
  have h0 : (Real.pi / Real.sin α ^ 2) * ((0 : ℤ) + 1 : ℝ) *
      (2 + 2 * (-1 : ℝ) ^ (0 : ℤ) * Real.cos (((0 : ℤ) - 1 : ℝ) * α)) *
      ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) 0‖ ^ 2 =
      γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2) := by
    rw [fourierCoeffOn_h_zero γ h2pi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Int.cast_zero, zero_add, zero_sub, zpow_zero, mul_one, neg_one_mul, Real.cos_neg]
    have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
    calc Real.pi / Real.sin α ^ 2 * (2 + 2 * Real.cos α) * (γ.perimeter / (2 * Real.pi)) ^ 2
        = ((2 + 2 * Real.cos α) / Real.sin α ^ 2) * (γ.perimeter ^ 2 / (4 * Real.pi)) := by
            field_simp [Real.pi_ne_zero, hsin]; ring
      _ = γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2) := by
            rw [two_add_two_cos_div_sin_sq hα]; ring
  rw [h0] at hpair
  have hpair_g : ∀ k : ℕ, (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 1) α * fourierAmpSq γ (k + 1) =
      (Real.pi / Real.sin α ^ 2) * (((k + 1 : ℤ) : ℝ) + 1) *
          (2 + 2 * (-1 : ℝ) ^ (k + 1 : ℤ) * Real.cos ((((k + 1 : ℤ) : ℝ) - 1) * α)) *
          ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k + 1 : ℤ)‖ ^ 2 +
        (Real.pi / Real.sin α ^ 2) * (((-(k + 1 : ℤ) : ℤ) : ℝ) + 1) *
          (2 + 2 * (-1 : ℝ) ^ (-(k + 1 : ℤ)) * Real.cos ((((-(k + 1 : ℤ) : ℤ) : ℝ) - 1) * α)) *
          ‖fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (-(k + 1 : ℤ))‖ ^ 2 := fun k ↦ by
    have hpow2 : (-1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    have hcos2 : Real.cos ((((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1) * α) =
        Real.cos ((((k + 1 : ℕ) : ℝ) + 1) * α) := by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, fourierCoeffOn_h_neg γ h2pi,
      Complex.norm_conj, norm_sq_fourierCoeffOn_h_nat γ h2pi (k + 1),
      zpow_natCast, hpow2, hcos2, hurwitzG_def]; push_cast; ring
  have hpair' := hpair.congr_fun hpair_g
  rw [← hasSum_nat_add_iff' 1] at hpair'
  have h1 : ∑ i ∈ Finset.range 1, (Real.pi / Real.sin α ^ 2) * hurwitzG (i + 1) α *
      fourierAmpSq γ (i + 1) = 0 := by rw [Finset.sum_range_one, hurwitzG_def]; norm_num
  rwa [h1, sub_zero] at hpair'

/-- Exact Fourier series for `F(α) sin²(α/2) - A`. -/
theorem hasSum_isotopicArea_mul_sin_half_sq (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun k : ℕ ↦ (Real.pi / (4 * Real.cos (α / 2) ^ 2)) *
        (2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * Real.cos (α / 2) ^ 2 + hurwitzG (k + 2) α) *
        fourierAmpSq γ (k + 2))
      (isotopicArea γ α * Real.sin (α / 2) ^ 2 - γ.area) := by
  have hadd := ((hasSum_isotopicArea γ hα).mul_right (Real.sin (α / 2) ^ 2)).add (hasSum_area γ)
  have hsh : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
  have hch : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩).ne'
  rw [show (isotopicArea γ α - γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2)) *
      Real.sin (α / 2) ^ 2 + (γ.perimeter ^ 2 / (4 * Real.pi) - γ.area) =
      isotopicArea γ α * Real.sin (α / 2) ^ 2 - γ.area by
      field_simp [Real.pi_ne_zero, hsh]; ring] at hadd
  refine hadd.congr_fun fun k ↦ Eq.symm ?_
  calc Real.pi / Real.sin α ^ 2 * hurwitzG (k + 2) α * fourierAmpSq γ (k + 2) *
          Real.sin (α / 2) ^ 2 +
        Real.pi / 2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * fourierAmpSq γ (k + 2)
      = (Real.pi * (Real.sin (α / 2) ^ 2 / Real.sin α ^ 2) * hurwitzG (k + 2) α +
          Real.pi / 2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1)) * fourierAmpSq γ (k + 2) := by ring
    _ = Real.pi / (4 * Real.cos (α / 2) ^ 2) *
          (2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * Real.cos (α / 2) ^ 2 + hurwitzG (k + 2) α) *
          fourierAmpSq γ (k + 2) := by rw [sin_half_sq_div_sin_sq hα]; field_simp [hch]; ring

/-! ### 4. Hurwitz Trigonometric Identities -/

/-- Step-2 recurrence for Hurwitz's function `g_k(α)`. -/
theorem hurwitzG_add_two (k : ℕ) (α : ℝ) :
    hurwitzG (k + 2) α - hurwitzG k α =
      (-1 : ℝ) ^ k * 2 * ((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * α) * Real.sin α ^ 2 := by
  rw [hurwitzG_def, hurwitzG_def, pow_add, neg_one_sq, mul_one]; push_cast
  have hcos_sum : Real.cos (((k : ℝ) + 3) * α) + Real.cos (((k : ℝ) - 1) * α) =
      2 * Real.cos (((k : ℝ) + 1) * α) * Real.cos (2 * α) := by
    rw [show ((k : ℝ) + 3) * α = ((k : ℝ) + 1) * α + 2 * α by ring,
      show ((k : ℝ) - 1) * α = ((k : ℝ) + 1) * α - 2 * α by ring,
      Real.cos_add, Real.cos_sub]; ring
  have hcos2 : 1 - Real.cos (2 * α) = 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq α]
  rw [show ((k : ℝ) + 2 - 1) * α = ((k : ℝ) + 1) * α by ring,
    show ((k : ℝ) + 2 + 1) * α = ((k : ℝ) + 3) * α by ring]
  linear_combination -((-1 : ℝ) ^ k / 2 * ((k : ℝ) + 1)) * hcos_sum +
    ((-1 : ℝ) ^ k * ((k : ℝ) + 1) * Real.cos (((k : ℝ) + 1) * α)) * hcos2

/-- Factored cosine polynomial expression for `hurwitzG 2 α`. -/
theorem hurwitzG_two (α : ℝ) :
    hurwitzG 2 α = (1 + Real.cos α) * (1 + 2 * Real.cos α - 2 * Real.cos α ^ 2) := by
  rw [hurwitzG_def, show (((2 : ℕ) : ℝ) + 1) * α = 3 * α by norm_num,
    show (((2 : ℕ) : ℝ) - 1) * α = α by norm_num, Real.cos_three_mul]; norm_num; ring

/-- Evaluation of `hurwitzG 2 α / sin² α` for `sin α ≠ 0`. -/
theorem hurwitzG_two_div_sin_sq {α : ℝ} (hsin : Real.sin α ≠ 0) :
    hurwitzG 2 α / Real.sin α ^ 2 = (1 - Real.cos α)⁻¹ + 2 * Real.cos α := by
  rw [hurwitzG_two]
  have hsq : Real.sin α ^ 2 = (1 - Real.cos α) * (1 + Real.cos α) := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hne : (1 - Real.cos α) * (1 + Real.cos α) ≠ 0 := hsq ▸ pow_ne_zero 2 hsin
  rw [hsq]; field_simp [left_ne_zero_of_mul hne, right_ne_zero_of_mul hne]; ring

/-- Trigonometric factorization for `hurwitzG 3 α`. -/
theorem hurwitzG_three (α : ℝ) :
    hurwitzG 3 α = -4 * Real.sin α ^ 2 * Real.cos (2 * α) := by
  rw [hurwitzG_def, show (((3 : ℕ) : ℝ) + 1) * α = 2 * (2 * α) by norm_num; ring,
    show (((3 : ℕ) : ℝ) - 1) * α = 2 * α by norm_num, Real.cos_two_mul (2 * α)]
  have hc2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq α]
  norm_num; linear_combination (2 * Real.cos (2 * α)) * hc2

/-- Evaluation of `hurwitzG 3 α / sin² α` for `sin α ≠ 0`. -/
theorem hurwitzG_three_div_sin_sq {α : ℝ} (hsin : Real.sin α ≠ 0) :
    hurwitzG 3 α / Real.sin α ^ 2 = -4 * Real.cos (2 * α) := by
  rw [hurwitzG_three]; field_simp [hsin]

/-- Telescoping cosine-sum expansion of `hurwitzG (2(m + 1)) α / sin² α`. -/
theorem hurwitzG_div_sin_sq_even (m : ℕ) {α : ℝ} (hsin : Real.sin α ≠ 0) :
    hurwitzG (2 * (m + 1)) α / Real.sin α ^ 2 =
      (1 - Real.cos α)⁻¹ +
        2 * ∑ j ∈ Finset.range (m + 1),
          ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α) := by
  induction m with
  | zero => simpa [Finset.sum_range_one] using hurwitzG_two_div_sin_sq hsin
  | succ m ih =>
    have hstep := hurwitzG_add_two (2 * (m + 1)) α
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at hstep
    rw [show hurwitzG (2 * (m + 1 + 1)) α / Real.sin α ^ 2 =
        hurwitzG (2 * (m + 1)) α / Real.sin α ^ 2 +
          2 * ((2 * (m + 1) + 1 : ℕ) : ℝ) * Real.cos (((2 * (m + 1) + 1 : ℕ) : ℝ) * α) by
        rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega]
        field_simp [pow_ne_zero 2 hsin]; push_cast at hstep ⊢; linarith [hstep], ih]
    conv_rhs => rw [Finset.sum_range_succ, mul_add]
    ring

/-- Telescoping cosine-sum expansion of `hurwitzG (2m + 3) α / sin² α`. -/
theorem hurwitzG_div_sin_sq_odd (m : ℕ) {α : ℝ} (hsin : Real.sin α ≠ 0) :
    hurwitzG (2 * m + 3) α / Real.sin α ^ 2 =
      -2 * ∑ j ∈ Finset.range (m + 1),
        ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α) := by
  induction m with
  | zero => rw [Finset.sum_range_one, hurwitzG_three_div_sin_sq hsin]; norm_num; ring
  | succ m ih =>
    have hstep := hurwitzG_add_two (2 * m + 3) α
    rw [show (-1 : ℝ) ^ (2 * m + 3) = -1 by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
        one_mul]] at hstep
    rw [show hurwitzG (2 * (m + 1) + 3) α / Real.sin α ^ 2 =
        hurwitzG (2 * m + 3) α / Real.sin α ^ 2 -
          2 * ((2 * (m + 1 + 1) : ℕ) : ℝ) * Real.cos (((2 * (m + 1 + 1) : ℕ) : ℝ) * α) by
        rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by omega]
        field_simp [pow_ne_zero 2 hsin]
        rw [show ((2 * (m + 1 + 1) : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) + 1 by push_cast; ring]
        linarith [hstep], ih]
    conv_rhs => rw [Finset.sum_range_succ, mul_add]
    ring

private theorem cos_int_mul_pi_add (z : ℤ) (θ : ℝ) :
    Real.cos ((z : ℝ) * Real.pi + θ) = (-1 : ℝ) ^ z * Real.cos θ := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℤ) : ℝ) * Real.pi + θ = ((k : ℤ) : ℝ) * Real.pi + θ + Real.pi by
      push_cast; ring, Real.cos_add_pi, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred k ih =>
    rw [show ((-k - 1 : ℤ) : ℝ) * Real.pi + θ = ((-k : ℤ) : ℝ) * Real.pi + θ - Real.pi by
      push_cast; ring, Real.cos_sub_pi, ih, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num

/-- Evaluation of `hurwitzG (μ * n) α` at rational angles `α = π - (m / n) π` with `m` odd. -/
theorem hurwitzG_mul_of_odd_rat (m n μ : ℕ) (hm : Odd m) (hn : 0 < n) :
    hurwitzG (μ * n) (Real.pi - (m : ℝ) / (n : ℝ) * Real.pi) =
      1 + (-1 : ℝ) ^ μ * Real.cos (Real.pi - (m : ℝ) / (n : ℝ) * Real.pi) := by
  set α : ℝ := Real.pi - (m : ℝ) / (n : ℝ) * Real.pi
  let z : ℤ := ((μ * n : ℕ) : ℤ) - ((μ * m : ℕ) : ℤ)
  have hka : ((μ * n : ℕ) : ℝ) * α = (z : ℝ) * Real.pi := by
    simp only [α, z, Nat.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have hz_pow : (-1 : ℝ) ^ z = (-1 : ℝ) ^ (μ * n) * (-1 : ℝ) ^ μ := by
    dsimp only [z]
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
      div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
    congr 1; rw [mul_comm μ m, pow_mul, hm.neg_one_pow]
  rw [hurwitzG_def,
    show Real.cos ((((μ * n : ℕ) : ℝ) - 1) * α) = (-1 : ℝ) ^ (μ * n) * (-1 : ℝ) ^ μ * Real.cos α by
      rw [show ((((μ * n : ℕ) : ℝ) - 1) * α) = (z : ℝ) * Real.pi + (-α) by linarith [hka],
        cos_int_mul_pi_add, hz_pow, Real.cos_neg],
    show Real.cos ((((μ * n : ℕ) : ℝ) + 1) * α) = (-1 : ℝ) ^ (μ * n) * (-1 : ℝ) ^ μ * Real.cos α by
      rw [show ((((μ * n : ℕ) : ℝ) + 1) * α) = (z : ℝ) * Real.pi + α by linarith [hka],
        cos_int_mul_pi_add, hz_pow]]
  have hsq : (-1 : ℝ) ^ (μ * n) * (-1 : ℝ) ^ (μ * n) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (Real.cos α * (-1 : ℝ) ^ μ) * hsq

/-! ### 5. Direct Integral, Translation Invariance, and Circle Evaluation -/

/-- Direct integral formula for `isotopicArea γ α` in terms of `γ.h` and `deriv γ.h`. -/
theorem isotopicArea_eq_integral (γ : SupportConvexCurve) (α : ℝ) :
    isotopicArea γ α =
      (1 / (2 * Real.sin α ^ 2)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
            2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α +
            (γ.h φ * deriv γ.h (φ + Real.pi - α) -
              deriv γ.h φ * γ.h (φ + Real.pi - α)) * Real.sin α) := by
  let C : ℂ := Complex.I / (Real.sin α : ℂ)
  let e : ℝ → ℂ := fun φ ↦ Complex.exp (Complex.I * (φ : ℂ))
  let z : ℝ → ℂ := fun φ ↦ toComplex (isotopicPoint γ φ α)
  let w : ℝ → ℂ := fun φ ↦ ((γ.h φ * Real.cos α + γ.h (φ + Real.pi - α) : ℝ) : ℂ) +
    ((-(γ.h φ * Real.sin α) : ℝ) : ℂ) * Complex.I
  let w' : ℝ → ℂ := fun φ ↦ ((deriv γ.h φ * Real.cos α + deriv γ.h (φ + Real.pi - α) : ℝ) : ℂ) +
    ((-(deriv γ.h φ * Real.sin α) : ℝ) : ℂ) * Complex.I
  let z' : ℝ → ℂ := fun φ ↦ C * e φ * (Complex.I * w φ + w' φ)
  have hz_eq : ∀ φ : ℝ, z φ = C * e φ * w φ := fun φ ↦ by
    simp only [z, toComplex_isotopicPoint, C, e, w]
    rw [show Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) *
        ((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) by
      rw [show Complex.I * ((φ - α : ℝ) : ℂ) = Complex.I * (φ : ℂ) + Complex.I * ((-α : ℝ) : ℂ) by
        push_cast; ring, Complex.exp_add, cexp_I_mul_real (-α), Real.cos_neg, Real.sin_neg]
      push_cast; ring]; push_cast; ring
  have hdz : ∀ φ : ℝ, HasDerivAt z (z' φ) φ := fun φ ↦ by
    have hdh1 := ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero φ).hasDerivAt
    have hdh2 : HasDerivAt (fun ψ ↦ γ.h (ψ + Real.pi - α)) (deriv γ.h (φ + Real.pi - α)) φ :=
      ((((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero (φ + Real.pi - α)).hasDerivAt).comp φ
        (((hasDerivAt_id φ).add_const Real.pi).sub_const α)).congr_deriv (mul_one _)
    have hdw : HasDerivAt w (w' φ) φ := ((hdh1.mul_const (Real.cos α)).add hdh2).ofReal_comp.add
      (((hdh1.mul_const (Real.sin α)).neg).ofReal_comp.mul_const Complex.I)
    have hde : HasDerivAt e (e φ * Complex.I) φ :=
      (by simpa [mul_one] using (hasDerivAt_id φ).ofReal_comp.const_mul Complex.I :
        HasDerivAt (fun ψ : ℝ ↦ Complex.I * (ψ : ℂ)) Complex.I φ).cexp
    exact (((hde.const_mul C).mul hdw).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hz_eq)).congr_deriv (by dsimp only [z']; ring)
  rw [isotopicArea_def,
    TauCeti.signedArea_eq_of_ae_hasDerivAt (Filter.Eventually.of_forall fun t _ ↦ hdz t)]
  have hpt : ∀ φ : ℝ, (z φ).re * (z' φ).im - (z φ).im * (z' φ).re = (1 / Real.sin α ^ 2) *
      (γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 + 2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α +
        (γ.h φ * deriv γ.h (φ + Real.pi - α) - deriv γ.h φ * γ.h (φ + Real.pi - α)) *
          Real.sin α) := fun φ ↦ by
    rw [show (z φ).re * (z' φ).im - (z φ).im * (z' φ).re =
        (starRingEnd ℂ (z φ) * z' φ).im by simp [Complex.mul_im]; ring, hz_eq φ]
    have hC : starRingEnd ℂ C * C = ((1 / Real.sin α ^ 2 : ℝ) : ℂ) := by
      simp only [C, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      rw [div_mul_div_comm, ← sq, neg_mul, Complex.I_mul_I, neg_neg, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_pow]
    have he : starRingEnd ℂ (e φ) * e φ = 1 := by
      simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← Complex.exp_add, show -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 by ring,
        Complex.exp_zero]
    rw [show starRingEnd ℂ (C * e φ * w φ) * z' φ =
        ((1 / Real.sin α ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (w φ) * (Complex.I * w φ + w' φ)) by
      simp only [map_mul, z']
      linear_combination
        (starRingEnd ℂ (e φ) * e φ * (starRingEnd ℂ (w φ) * (Complex.I * w φ + w' φ))) * hC +
        (((1 / Real.sin α ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (w φ) * (Complex.I * w φ + w' φ))) * he,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; congr 1
    simp only [w, w', Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination γ.h φ ^ 2 * Real.cos_sq_add_sin_sq α
  rw [intervalIntegral.integral_congr (fun φ _ ↦ hpt φ), intervalIntegral.integral_const_mul]; ring

private theorem fourierAmpSq_translate (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2))
    {k : ℕ} (hk : 2 ≤ k) : fourierAmpSq (translate γ c) k = fourierAmpSq γ k := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  let a₁ : ℂ := ((c.ofLp 0 : ℂ) - Complex.I * (c.ofLp 1 : ℂ)) / 2
  let a₂ : ℂ := ((c.ofLp 0 : ℂ) + Complex.I * (c.ofLp 1 : ℂ)) / 2
  have hrew : (fun φ : ℝ ↦ ((translate γ c).h φ : ℂ)) =
      fun φ : ℝ ↦ (γ.h φ : ℂ) + (a₁ * fourier 1 (φ : AddCircle (2 * Real.pi - 0)) +
        a₂ * fourier (-1) (φ : AddCircle (2 * Real.pi - 0))) := funext fun φ ↦ by
    rw [translate_h, inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
      fourier_coe_two_pi, fourier_coe_two_pi,
      show Complex.I * ((1 : ℤ) : ℂ) * (φ : ℂ) = Complex.I * (φ : ℂ) by push_cast; ring,
      show Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring,
      cexp_I_mul_real, cexp_I_mul_real, Real.cos_neg, Real.sin_neg]
    dsimp only [a₁, a₂]; push_cast; ring_nf; simp [Complex.I_sq]
  have hf1 : IntervalIntegrable (fun φ : ℝ ↦ (γ.h φ : ℂ)) volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp γ.continuous_h).intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun φ : ℝ ↦ a₁ * fourier 1 (φ : AddCircle (2 * Real.pi - 0)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((fourier 1).continuous.comp
      (AddCircle.continuous_mk' _))).intervalIntegrable _ _
  have hf3 : IntervalIntegrable (fun φ : ℝ ↦ a₂ * fourier (-1) (φ : AddCircle (2 * Real.pi - 0)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((fourier (-1)).continuous.comp
      (AddCircle.continuous_mk' _))).intervalIntegrable _ _
  have hcoeff : fourierCoeffOn h2pi (fun φ ↦ ((translate γ c).h φ : ℂ)) (k : ℤ) =
      fourierCoeffOn h2pi (fun φ ↦ (γ.h φ : ℂ)) (k : ℤ) := by
    rw [hrew, TauCeti.fourierCoeffOn_add h2pi hf1 (hf2.add hf3),
      TauCeti.fourierCoeffOn_add h2pi hf2 hf3, fourierCoeffOn.const_mul, fourierCoeffOn.const_mul,
      TauCeti.fourierCoeffOn_fourier, TauCeti.fourierCoeffOn_fourier]
    simp [show (k : ℤ) ≠ 1 by omega, show (k : ℤ) ≠ -1 by omega]
  have hsq1 := norm_sq_fourierCoeffOn_h_nat (translate γ c) h2pi k
  have hsq2 := norm_sq_fourierCoeffOn_h_nat γ h2pi k
  rw [hcoeff] at hsq1; linarith

/-- Translation invariance of the `α`-isoptic enclosed area `F(α)`. -/
theorem isotopicArea_translate (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicArea (translate γ c) α = isotopicArea γ α := by
  have h1 := hasSum_isotopicArea (translate γ c) hα
  have h2 := hasSum_isotopicArea γ hα
  rw [show (fun k : ℕ ↦ (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α *
        fourierAmpSq (translate γ c) (k + 2)) =
      fun k : ℕ ↦ (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α * fourierAmpSq γ (k + 2) from
    funext fun k ↦ by rw [fourierAmpSq_translate γ c (by omega)], translate_perimeter] at h1
  linarith [h1.unique h2]

/-- The `α`-isoptic enclosed area of a circle of radius `r > 0` equals `π r² / sin²(α/2)`. -/
theorem isotopicArea_circle (r : ℝ) (hr : 0 < r) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicArea (SupportConvexCurve.circle r hr) α =
      Real.pi * r ^ 2 / Real.sin (α / 2) ^ 2 := by
  rw [isotopicArea_eq_integral (SupportConvexCurve.circle r hr) α]
  have hd : deriv (SupportConvexCurve.circle r hr).h = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ deriv_const t r
  simp only [SupportConvexCurve.circle_h, hd, mul_zero, zero_mul, sub_self, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  calc 1 / (2 * Real.sin α ^ 2) * (2 * Real.pi * (r ^ 2 + r ^ 2 + 2 * r * r * Real.cos α))
      = Real.pi * r ^ 2 * ((2 + 2 * Real.cos α) / Real.sin α ^ 2) := by field_simp [hsin]; ring
    _ = Real.pi * r ^ 2 / Real.sin (α / 2) ^ 2 := by rw [two_add_two_cos_div_sin_sq hα]; ring

end Papers.arxiv_2404_08349

end
