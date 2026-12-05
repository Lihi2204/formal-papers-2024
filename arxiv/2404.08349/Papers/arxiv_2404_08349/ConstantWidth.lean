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

public import Papers.arxiv_2404_08349.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Characterization of Constant-Width Curves via Isoptic Asymptotics

This module formalizes Section 4 of J. Bruna, J. Cufí, and A. Reventós, *On some relations between
the Perimeter, the Area and the Visual Angle of a Convex Set* (`arXiv:2404.08349`), proved under
standard Lean axioms:

* `Papers.«arxiv-2404.08349».isotopicSpeedSq`, `isotopicLength_eq_integral_sqrt_speedSq`:
  the arc-length integrand `Δ(φ, α)` and the integral formula for the isoptic length `L(α)`.
* `Papers.«arxiv-2404.08349».tendsto_isotopicLength_mul_sin`,
  `Papers.«arxiv-2404.08349».tendsto_isotopicArea_mul_sin_sq`,
  `Papers.«arxiv-2404.08349».tendsto_isoperimetric_ratio_isotopic`:
  the limits of `L(α) sin α`, `F(α) sin² α`, and `L(α)² / (4π F(α))` as `α → 0⁺`.
* `Papers.«arxiv-2404.08349».polar_isoperimetric_rigidity`:
  equality in the polar isoperimetric inequality for positive `π`-periodic `C¹` functions forces
  constancy, proved via Wirtinger's inequality.
* `Papers.«arxiv-2404.08349».tendsto_isotopic_isoperimetric_ratio_iff_hasConstantWidth`:
  the isoptic curves `C_α` tend to a circle as `α → 0⁺` if and only if `γ` has constant width.
-/

public section

noncomputable section

open Geometry MeasureTheory Metric Set Filter
open scoped Real Topology

namespace Papers.arxiv_2404_08349

/-! ### Isoptic Arc-Length Integrand and Velocity Formula -/

/-- The squared rescaled speed `Δ(φ, α) = sin²(α) ‖∂_φ P(φ, α)‖²` along the `α`-isoptic curve. -/
def isotopicSpeedSq (γ : SupportConvexCurve) (φ α : ℝ) : ℝ :=
  γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
    deriv γ.h φ ^ 2 + deriv γ.h (φ + Real.pi - α) ^ 2 +
    2 * (γ.h φ * γ.h (φ + Real.pi - α) +
      deriv γ.h φ * deriv γ.h (φ + Real.pi - α)) * Real.cos α +
    2 * (γ.h φ * deriv γ.h (φ + Real.pi - α) -
      deriv γ.h φ * γ.h (φ + Real.pi - α)) * Real.sin α

/-- Definitional unfolding of `isotopicSpeedSq`. -/
theorem isotopicSpeedSq_def (γ : SupportConvexCurve) (φ α : ℝ) :
    isotopicSpeedSq γ φ α =
      γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
        deriv γ.h φ ^ 2 + deriv γ.h (φ + Real.pi - α) ^ 2 +
        2 * (γ.h φ * γ.h (φ + Real.pi - α) +
          deriv γ.h φ * deriv γ.h (φ + Real.pi - α)) * Real.cos α +
        2 * (γ.h φ * deriv γ.h (φ + Real.pi - α) -
          deriv γ.h φ * γ.h (φ + Real.pi - α)) * Real.sin α := by
  rfl

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

private theorem exp_neg_I_mul_ofReal (α : ℝ) :
    Complex.exp (-(Complex.I * (α : ℂ))) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Complex velocity factor `(h'(φ) + i h(φ)) e^{-iα} + (h'(φ + π - α) + i h(φ + π - α))`. -/
private def isotopicVelocityFactor (γ : SupportConvexCurve) (φ α : ℝ) : ℂ :=
  (((deriv γ.h φ : ℝ) : ℂ) + Complex.I * (γ.h φ : ℂ)) *
      Complex.exp (-(Complex.I * (α : ℂ))) +
    (((deriv γ.h (φ + Real.pi - α) : ℝ) : ℂ) + Complex.I * (γ.h (φ + Real.pi - α) : ℂ))

private theorem normSq_isotopicVelocityFactor (γ : SupportConvexCurve) (φ α : ℝ) :
    Complex.normSq (isotopicVelocityFactor γ φ α) = isotopicSpeedSq γ φ α := by
  have hexp := exp_neg_I_mul_ofReal α
  have hre : (isotopicVelocityFactor γ φ α).re =
      deriv γ.h φ * Real.cos α + γ.h φ * Real.sin α + deriv γ.h (φ + Real.pi - α) := by
    simp only [isotopicVelocityFactor, hexp, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (isotopicVelocityFactor γ φ α).im =
      -deriv γ.h φ * Real.sin α + γ.h φ * Real.cos α + γ.h (φ + Real.pi - α) := by
    simp only [isotopicVelocityFactor, hexp, Complex.add_im, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [Complex.normSq_apply, hre, him, isotopicSpeedSq_def]
  linear_combination (γ.h φ ^ 2 + deriv γ.h φ ^ 2) * Real.cos_sq_add_sin_sq α

/-- The squared rescaled speed `Δ(φ, α)` is everywhere nonnegative. -/
theorem isotopicSpeedSq_nonneg (γ : SupportConvexCurve) (φ α : ℝ) :
    0 ≤ isotopicSpeedSq γ φ α := by
  rw [← normSq_isotopicVelocityFactor]
  exact Complex.normSq_nonneg _

private theorem hasDerivAt_ofReal_h (γ : SupportConvexCurve) (ψ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (γ.h t : ℂ)) ((deriv γ.h ψ : ℝ) : ℂ) ψ :=
  (((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero ψ).hasDerivAt).ofReal_comp

private theorem hasDerivAt_exp_I_ofReal (c : ℝ) (ψ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t + c : ℝ) : ℂ)))
      (Complex.I * Complex.exp (Complex.I * ((ψ + c : ℝ) : ℂ))) ψ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + c : ℝ)) 1 ψ := by
    simpa using (hasDerivAt_id ψ).add_const c
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t + c : ℝ) : ℂ)) Complex.I ψ := by
    simpa using h1.ofReal_comp.const_mul Complex.I
  simpa [mul_comm] using hlin.cexp

private theorem hasDerivAt_toComplex_isotopicPoint (γ : SupportConvexCurve) (φ α : ℝ) :
    HasDerivAt (fun ψ ↦ toComplex (isotopicPoint γ ψ α))
      ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
        isotopicVelocityFactor γ φ α) φ := by
  have heq : (fun ψ ↦ toComplex (isotopicPoint γ ψ α)) =
      fun ψ ↦ (Complex.I / (Real.sin α : ℂ)) *
        ((γ.h ψ : ℂ) * Complex.exp (Complex.I * ((ψ + (-α) : ℝ) : ℂ)) +
         (γ.h (ψ + (Real.pi - α)) : ℂ) * Complex.exp (Complex.I * ((ψ + 0 : ℝ) : ℂ))) := by
    funext ψ
    rw [toComplex_isotopicPoint]
    simp only [sub_eq_add_neg, add_zero, add_assoc]
  rw [heq]
  have hd2 : HasDerivAt (fun ψ : ℝ ↦ (γ.h (ψ + (Real.pi - α)) : ℂ))
      ((deriv γ.h (φ + (Real.pi - α)) : ℝ) : ℂ) φ := by
    have hshift : HasDerivAt (fun ψ : ℝ ↦ ψ + (Real.pi - α)) 1 φ := by
      simpa using (hasDerivAt_id φ).add_const (Real.pi - α)
    have hr : HasDerivAt γ.h (deriv γ.h (φ + (Real.pi - α))) (φ + (Real.pi - α)) :=
      ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        one_ne_zero _).hasDerivAt
    simpa using (hr.comp φ hshift).ofReal_comp
  have hprod := (((hasDerivAt_ofReal_h γ φ).mul (hasDerivAt_exp_I_ofReal (-α) φ)).add
    (hd2.mul (hasDerivAt_exp_I_ofReal 0 φ))).const_mul (Complex.I / (Real.sin α : ℂ))
  refine hprod.congr_deriv ?_
  have hexp_split : Complex.exp (Complex.I * ((φ + -α : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show φ + (Real.pi - α) = φ + Real.pi - α by ring, hexp_split]
  simp only [isotopicVelocityFactor, add_zero]
  ring

/-- Euclidean speed of the `α`-isoptic curve parametrization for `α ∈ (0, π)`. -/
theorem norm_deriv_isotopicPoint (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    ‖deriv (fun ψ ↦ isotopicPoint γ ψ α) φ‖ =
      Real.sqrt (isotopicSpeedSq γ φ α) / Real.sin α := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hdp : HasDerivAt (fun ψ ↦ isotopicPoint γ ψ α)
      (fromComplex ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
        isotopicVelocityFactor γ φ α)) φ := by
    have hcomp := toComplexCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_toComplex_isotopicPoint γ φ α)
    have heq : (toComplexCLE.symm.toContinuousLinearMap ∘
        fun ψ ↦ toComplex (isotopicPoint γ ψ α)) = fun ψ ↦ isotopicPoint γ ψ α := by
      funext ψ
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, toComplexCLE_symm_apply,
        fromComplex_toComplex]
    rw [heq] at hcomp
    exact hcomp.congr_deriv (toComplexCLE_symm_apply _)
  rw [hdp.deriv, ← norm_toComplex, toComplex_fromComplex, norm_mul, norm_mul, norm_div,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hsin.le, norm_exp_I_mul_ofReal,
    mul_one, Complex.norm_def, normSq_isotopicVelocityFactor]
  ring

/-- Arc-length formula for the `α`-isoptic curve `C_α` when `α ∈ (0, π)`. -/
theorem isotopicLength_eq_integral_sqrt_speedSq (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicLength γ α =
      (Real.sin α)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (isotopicSpeedSq γ φ α) := by
  rw [isotopicLength_def,
    show (fun φ ↦ ‖deriv (fun ψ ↦ isotopicPoint γ ψ α) φ‖) =
      fun φ ↦ (Real.sin α)⁻¹ * Real.sqrt (isotopicSpeedSq γ φ α) from
      funext fun φ ↦ by rw [norm_deriv_isotopicPoint γ hα φ, div_eq_inv_mul],
    intervalIntegral.integral_const_mul]

/-! ### Asymptotics as `α → 0⁺` -/

private theorem continuousAt_intervalIntegral_of_continuous {a b x₀ : ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ContinuousAt (fun α ↦ ∫ φ in a..b, F φ α) x₀ := by
  have hK : IsCompact (Set.uIcc a b ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)) :=
    isCompact_uIcc.prod isCompact_Icc
  have hne : (Set.uIcc a b ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)).Nonempty :=
    ⟨(a, x₀), Set.left_mem_uIcc, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p, _, hpmax⟩ := hK.exists_isMaxOn hne hF.norm.continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ‖Function.uncurry F p‖) ?_ ?_ intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun α ↦
      (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)]
      with α hα
    refine Filter.Eventually.of_forall fun φ hφ ↦ ?_
    have hmemK : (φ, α) ∈ Set.uIcc a b ×ˢ Set.Icc (x₀ - 1) (x₀ + 1) :=
      ⟨Set.uIoc_subset_uIcc hφ, hα⟩
    exact hpmax hmemK
  · exact Filter.Eventually.of_forall fun φ _ ↦
      (hF.comp (continuous_const.prodMk continuous_id)).continuousAt

private theorem continuous_isotopicSpeedSq (γ : SupportConvexCurve) :
    Continuous (Function.uncurry (isotopicSpeedSq γ)) := by
  have hshift : Continuous fun p : ℝ × ℝ ↦ p.1 + Real.pi - p.2 := by fun_prop
  have hh1 : Continuous fun p : ℝ × ℝ ↦ γ.h p.1 := γ.continuous_h.comp continuous_fst
  have hh2 : Continuous fun p : ℝ × ℝ ↦ γ.h (p.1 + Real.pi - p.2) := γ.continuous_h.comp hshift
  have hdh1 : Continuous fun p : ℝ × ℝ ↦ deriv γ.h p.1 := γ.continuous_deriv_h.comp continuous_fst
  have hdh2 : Continuous fun p : ℝ × ℝ ↦ deriv γ.h (p.1 + Real.pi - p.2) :=
    γ.continuous_deriv_h.comp hshift
  change Continuous fun p : ℝ × ℝ ↦ isotopicSpeedSq γ p.1 p.2
  simp_rw [isotopicSpeedSq_def]
  fun_prop

/-- Limit of `L(α) sin α` as `α → 0⁺`. -/
theorem tendsto_isotopicLength_mul_sin (γ : SupportConvexCurve) :
    Filter.Tendsto (fun α ↦ isotopicLength γ α * Real.sin α) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (width γ φ ^ 2 + deriv (width γ) φ ^ 2))) := by
  have hcont : ContinuousAt
      (fun α ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (isotopicSpeedSq γ φ α)) 0 :=
    continuousAt_intervalIntegral_of_continuous
      (Real.continuous_sqrt.comp (continuous_isotopicSpeedSq γ))
  have htend : Filter.Tendsto
      (fun α ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (isotopicSpeedSq γ φ α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (isotopicSpeedSq γ φ 0))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hval : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (isotopicSpeedSq γ φ 0)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (width γ φ ^ 2 + deriv (width γ) φ ^ 2) := by
    congr 1; funext φ; congr 1
    rw [isotopicSpeedSq_def, width_apply, deriv_width]
    simp only [sub_zero, Real.cos_zero, Real.sin_zero]; ring
  rw [hval] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with α hα
  have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  rw [isotopicLength_eq_integral_sqrt_speedSq γ hα]
  field_simp [hsin]

/-- Area integrand `G(φ, α)` such that `F(α) sin² α = (1 / 2) ∫₀²π G(φ, α) dφ`. -/
private def isotopicAreaIntegrand (γ : SupportConvexCurve) (φ α : ℝ) : ℝ :=
  γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
    2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α +
    (γ.h φ * deriv γ.h (φ + Real.pi - α) -
      deriv γ.h φ * γ.h (φ + Real.pi - α)) * Real.sin α

private theorem isotopicArea_mul_sin_sq_eq (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicArea γ α * Real.sin α ^ 2 =
      (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), isotopicAreaIntegrand γ φ α := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  rw [isotopicArea_def, TauCeti.signedArea_eq_of_ae_hasDerivAt (a := (0 : ℝ)) (b := 2 * Real.pi)
    (Filter.Eventually.of_forall fun φ _ ↦ hasDerivAt_toComplex_isotopicPoint γ φ α)]
  have hpt : ∀ φ : ℝ,
      ((toComplex (isotopicPoint γ φ α)).re *
          ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            isotopicVelocityFactor γ φ α).im -
        (toComplex (isotopicPoint γ φ α)).im *
          ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            isotopicVelocityFactor γ φ α).re) =
        (Real.sin α ^ 2)⁻¹ * isotopicAreaIntegrand γ φ α := by
    intro φ
    set z : ℂ := toComplex (isotopicPoint γ φ α)
    set u : ℂ := (Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))
    set A : ℂ := (γ.h φ : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) +
      (γ.h (φ + Real.pi - α) : ℂ)
    set w : ℂ := u * isotopicVelocityFactor γ φ α
    have him_eq : z.re * w.im - z.im * w.re = (starRingEnd ℂ z * w).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hz_fac : z = u * A := by
      simp only [z, u, A]; rw [toComplex_isotopicPoint]
      have hexp : Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have hu_sq : starRingEnd ℂ u * u = (((Real.sin α ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      have hnu : ‖u‖ = (Real.sin α)⁻¹ := by
        simp only [u, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hsin_pos.le, norm_exp_I_mul_ofReal, mul_one, one_div]
      rw [hnu, ← Complex.ofReal_pow, inv_pow]
    have hprod : starRingEnd ℂ z * w =
        (((Real.sin α ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ A * isotopicVelocityFactor γ φ α) := by
      rw [hz_fac, show w = u * isotopicVelocityFactor γ φ α from rfl, map_mul]
      calc starRingEnd ℂ u * starRingEnd ℂ A * (u * isotopicVelocityFactor γ φ α)
          = (starRingEnd ℂ u * u) * (starRingEnd ℂ A * isotopicVelocityFactor γ φ α) := by ring
        _ = _ := by rw [hu_sq]
    rw [him_eq, hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    have hexp_neg := exp_neg_I_mul_ofReal α
    have hA_conj : starRingEnd ℂ A =
        (γ.h φ : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) +
          (γ.h (φ + Real.pi - α) : ℂ) := by
      simp only [A, hexp_neg, map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hA_conj]
    simp only [isotopicVelocityFactor, hexp_neg, isotopicAreaIntegrand, Complex.add_im,
      Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination γ.h φ ^ 2 * Real.cos_sq_add_sin_sq α
  rw [show (fun φ ↦
      (toComplex (isotopicPoint γ φ α)).re *
          ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            isotopicVelocityFactor γ φ α).im -
        (toComplex (isotopicPoint γ φ α)).im *
          ((Complex.I / (Real.sin α : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
            isotopicVelocityFactor γ φ α).re) =
      fun φ ↦ (Real.sin α ^ 2)⁻¹ * isotopicAreaIntegrand γ φ α from funext hpt,
    intervalIntegral.integral_const_mul]
  field_simp [hsin_pos.ne']

private theorem continuous_isotopicAreaIntegrand (γ : SupportConvexCurve) :
    Continuous (Function.uncurry (isotopicAreaIntegrand γ)) := by
  have hshift : Continuous fun p : ℝ × ℝ ↦ p.1 + Real.pi - p.2 := by fun_prop
  have hh1 : Continuous fun p : ℝ × ℝ ↦ γ.h p.1 := γ.continuous_h.comp continuous_fst
  have hh2 : Continuous fun p : ℝ × ℝ ↦ γ.h (p.1 + Real.pi - p.2) := γ.continuous_h.comp hshift
  have hdh1 : Continuous fun p : ℝ × ℝ ↦ deriv γ.h p.1 := γ.continuous_deriv_h.comp continuous_fst
  have hdh2 : Continuous fun p : ℝ × ℝ ↦ deriv γ.h (p.1 + Real.pi - p.2) :=
    γ.continuous_deriv_h.comp hshift
  change Continuous fun p : ℝ × ℝ ↦ isotopicAreaIntegrand γ p.1 p.2
  simp only [isotopicAreaIntegrand]
  fun_prop

/-- Limit of `F(α) sin² α` as `α → 0⁺`. -/
theorem tendsto_isotopicArea_mul_sin_sq (γ : SupportConvexCurve) :
    Filter.Tendsto (fun α ↦ isotopicArea γ α * Real.sin α ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2)) := by
  have htend : Filter.Tendsto
      (fun α ↦ (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), isotopicAreaIntegrand γ φ α)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), isotopicAreaIntegrand γ φ 0)) :=
    (continuousAt_const.mul (continuousAt_intervalIntegral_of_continuous
      (continuous_isotopicAreaIntegrand γ))).tendsto.mono_left nhdsWithin_le_nhds
  have hval : (∫ φ in (0 : ℝ)..(2 * Real.pi), isotopicAreaIntegrand γ φ 0) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2 := by
    congr 1; funext φ
    simp only [isotopicAreaIntegrand, width_apply, sub_zero, Real.cos_zero, Real.sin_zero]; ring
  rw [hval] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with α hα
  exact (isotopicArea_mul_sin_sq_eq γ hα).symm

private theorem integral_width_sq_pos (γ : SupportConvexCurve) :
    0 < ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2 :=
  intervalIntegral.integral_pos (by positivity) ((continuous_width γ).pow 2).continuousOn
    (fun φ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, by positivity⟩, sq_pos_of_pos (width_pos γ 0)⟩

/-- Limit of the isoperimetric ratio `L(α)² / (4π F(α))` as `α → 0⁺`. -/
theorem tendsto_isoperimetric_ratio_isotopic (γ : SupportConvexCurve) :
    Filter.Tendsto
      (fun α ↦ isotopicLength γ α ^ 2 / (4 * Real.pi * isotopicArea γ α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (width γ φ ^ 2 + deriv (width γ) φ ^ 2)) ^ 2 /
        (2 * Real.pi * ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2))) := by
  have hden := (tendsto_isotopicArea_mul_sin_sq γ).const_mul (4 * Real.pi)
  rw [show 4 * Real.pi * ((1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2) =
      2 * Real.pi * ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2 by ring] at hden
  have hdiv := ((tendsto_isotopicLength_mul_sin γ).pow 2).div hden
    (mul_pos (by positivity) (integral_width_sq_pos γ)).ne'
  refine hdiv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with α hα
  have hsin2 : Real.sin α ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  calc (isotopicLength γ α * Real.sin α) ^ 2 /
          (4 * Real.pi * (isotopicArea γ α * Real.sin α ^ 2))
      = (isotopicLength γ α ^ 2 * Real.sin α ^ 2) /
          ((4 * Real.pi * isotopicArea γ α) * Real.sin α ^ 2) := by ring
    _ = isotopicLength γ α ^ 2 / (4 * Real.pi * isotopicArea γ α) :=
        mul_div_mul_right _ _ hsin2

/-! ### Polar Isoperimetric Rigidity via Wirtinger's Inequality -/

private theorem norm_sub_I_mul_sq (u w : ℂ) :
    ‖w - Complex.I * u‖ ^ 2 =
      ‖w‖ ^ 2 + ‖u‖ ^ 2 - 2 * (u.re * w.im - u.im * w.re) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem periodic_two_pi_of_pi {f : ℝ → ℝ} (hf : Function.Periodic f Real.pi) :
    Function.Periodic f (2 * Real.pi) := fun x ↦ by
  rw [show x + 2 * Real.pi = (x + Real.pi) + Real.pi by ring, hf, hf]

private theorem periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) : Function.Periodic (deriv f) T := fun x ↦ by
  have hcomp : deriv (fun t ↦ f (t + T)) x = deriv f (x + T) := by simp [deriv_comp_add_const]
  rw [← hcomp, show (fun t ↦ f (t + T)) = f from funext hf]

private theorem eq_zero_of_norm_polar_sub_const {a : ℝ → ℝ} {m : ℂ} {r : ℝ}
    (ha_per : Function.Periodic a Real.pi) (ha_pos : ∀ φ : ℝ, 0 < a φ)
    (h : ∀ u : ℝ, ‖(a u : ℂ) * Complex.exp (Complex.I * (u : ℂ)) - m‖ = r) : m = 0 := by
  have horth : ∀ u : ℝ,
      ((a u : ℂ) * Complex.exp (Complex.I * (u : ℂ))).re * m.re +
        ((a u : ℂ) * Complex.exp (Complex.I * (u : ℂ))).im * m.im = 0 := by
    intro u
    set w : ℂ := (a u : ℂ) * Complex.exp (Complex.I * (u : ℂ))
    have h1 : ‖w - m‖ ^ 2 = r ^ 2 := by rw [h u]
    have h2 : ‖-w - m‖ ^ 2 = r ^ 2 := by
      have hu := h (u + Real.pi)
      have he : Complex.exp (Complex.I * ((u + Real.pi : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (u : ℂ)) := by
        push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
          mul_neg_one]
      rw [ha_per u, he, mul_neg] at hu
      rw [hu]
    have hsq : ‖w - m‖ ^ 2 = ‖-w - m‖ ^ 2 := h1.trans h2.symm
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im] at hsq
    linarith
  have hm_re : m.re = 0 := by
    have h0 := horth 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (ha_pos 0).ne'
  have hm_im : m.im = 0 := by
    have hp := horth (Real.pi / 2)
    have he : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
      exact Complex.exp_pi_div_two_mul_I
    rw [he] at hp
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero, zero_add] at hp
    exact (mul_eq_zero.mp hp).resolve_left (ha_pos (Real.pi / 2)).ne'
  exact Complex.ext hm_re hm_im

/-- Polar isoperimetric rigidity for positive `π`-periodic `C¹` functions: equality
`(∫₀²π √(a² + a'²))² = 2π ∫₀²π a²` holds if and only if `a` is constant. -/
theorem polar_isoperimetric_rigidity {a : ℝ → ℝ} (ha_diff : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a Real.pi) (ha_pos : ∀ φ : ℝ, 0 < a φ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (a φ ^ 2 + deriv a φ ^ 2)) ^ 2 =
        2 * Real.pi * ∫ φ in (0 : ℝ)..(2 * Real.pi), a φ ^ 2 ↔
      ∃ c : ℝ, ∀ φ : ℝ, a φ = c := by
  constructor
  · intro heq
    have ha_per2 : Function.Periodic a (2 * Real.pi) := periodic_two_pi_of_pi ha_per
    have hda_per2 : Function.Periodic (deriv a) (2 * Real.pi) := periodic_deriv_of_periodic ha_per2
    have ha_cont : Continuous a := ha_diff.continuous
    have hda_cont : Continuous (deriv a) := ha_diff.continuous_deriv le_rfl
    have hda_deriv : ∀ u : ℝ, HasDerivAt a (deriv a u) u :=
      fun u ↦ (ha_diff.differentiable one_ne_zero u).hasDerivAt
    -- Arc-length speed `v(u) = √(a(u)² + a'(u)²)` and total length `ℓ = ∫₀²π v`.
    set v : ℝ → ℝ := fun u ↦ Real.sqrt (a u ^ 2 + deriv a u ^ 2)
    have hv_cont : Continuous v := by fun_prop
    have hv_pos : ∀ u : ℝ, 0 < v u := fun u ↦
      Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos (ha_pos u), sq_nonneg (deriv a u)])
    have hv_per : Function.Periodic v (2 * Real.pi) := fun u ↦ by
      simp only [v, ha_per2 u, hda_per2 u]
    set ℓ : ℝ := ∫ u in (0 : ℝ)..(2 * Real.pi), v u
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hℓ_pos : 0 < ℓ :=
      intervalIntegral.integral_pos h2pi_pos hv_cont.continuousOn (fun u _ ↦ (hv_pos u).le)
        ⟨0, ⟨le_rfl, h2pi_pos.le⟩, hv_pos 0⟩
    -- Rescaled arc-length parameter `σ(u) = (2π / ℓ) ∫₀ᵘ v` and its inverse `φ = σ⁻¹`.
    set σ : ℝ → ℝ := fun u ↦ (2 * Real.pi / ℓ) * ∫ s in (0 : ℝ)..u, v s
    have hσ_deriv : ∀ u : ℝ, HasDerivAt σ ((2 * Real.pi / ℓ) * v u) u := fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 u)
        (hv_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hv_cont.continuousAt).const_mul _
    have hσ_mono : StrictMono σ := strictMono_of_deriv_pos fun u ↦ by
      rw [(hσ_deriv u).deriv]; exact mul_pos (div_pos h2pi_pos hℓ_pos) (hv_pos u)
    have hσ_zero : σ 0 = 0 := by simp [σ]
    have hσ_add : ∀ u : ℝ, σ (u + 2 * Real.pi) = σ u + 2 * Real.pi := fun u ↦ by
      simp only [σ]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hv_cont.intervalIntegrable (μ := volume) 0 u)
        (hv_cont.intervalIntegrable (μ := volume) u (u + 2 * Real.pi))
      have hshift : ∫ s in u..(u + 2 * Real.pi), v s = ℓ := by
        simpa [ℓ] using hv_per.intervalIntegral_add_eq u 0
      rw [← hsplit, hshift]; field_simp [hℓ_pos.ne']
    have hσ_two_pi : σ (2 * Real.pi) = 2 * Real.pi := by simpa [hσ_zero] using hσ_add 0
    have hσ_int_mul : ∀ k : ℤ, σ ((k : ℝ) * (2 * Real.pi)) = (k : ℝ) * (2 * Real.pi) := by
      intro k
      induction k using Int.induction_on with
      | zero => simp [hσ_zero]
      | succ n ih =>
        rw [show ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi by
          push_cast; ring, hσ_add]
        push_cast at ih ⊢; linarith
      | pred n ih =>
        have h1 := hσ_add (((-n - 1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [show ((-n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at h1
        push_cast at h1 ⊢; linarith
    have hσ_surj : Function.Surjective σ := fun t ↦ by
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      have hk1 : (k : ℝ) * (2 * Real.pi) ≤ t :=
        (le_div_iff₀ h2pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
      have hk2 : t ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        have hlt := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
        push_cast; linarith
      have hσ_cont : Continuous σ :=
        continuous_iff_continuousAt.mpr fun u ↦ (hσ_deriv u).continuousAt
      have hmem : t ∈ Set.Icc (σ ((k : ℝ) * (2 * Real.pi)))
          (σ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) := by
        rw [hσ_int_mul k, hσ_int_mul (k + 1)]; exact ⟨hk1, hk2⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by push_cast; linarith) hσ_cont.continuousOn hmem
      exact ⟨u, hu⟩
    let e : ℝ ≃ₜ ℝ := (hσ_mono.orderIsoOfSurjective σ hσ_surj).toHomeomorph
    set φ : ℝ → ℝ := fun t ↦ e.symm t
    have hφσ : ∀ u : ℝ, φ (σ u) = u := fun u ↦ e.symm_apply_apply u
    have hφ_cont : Continuous φ := e.symm.continuous
    have hφ_zero : φ 0 = 0 := by
      calc φ 0 = φ (σ 0) := by rw [hσ_zero]
        _ = 0 := hφσ 0
    have hφ_two_pi : φ (2 * Real.pi) = 2 * Real.pi := by
      calc φ (2 * Real.pi) = φ (σ (2 * Real.pi)) := by rw [hσ_two_pi]
        _ = 2 * Real.pi := hφσ (2 * Real.pi)
    set φ' : ℝ → ℝ := fun t ↦ ℓ / (2 * Real.pi * v (φ t))
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
      have hs : (2 * Real.pi / ℓ) * v (φ t) ≠ 0 :=
        (mul_pos (div_pos h2pi_pos hℓ_pos) (hv_pos (φ t))).ne'
      refine ((hσ_deriv (φ t)).of_local_left_inverse hφ_cont.continuousAt hs
        (Filter.Eventually.of_forall fun y ↦ e.apply_symm_apply y)).congr_deriv ?_
      simp only [φ']; field_simp [hℓ_pos.ne', h2pi_pos.ne', (hv_pos (φ t)).ne']
    have hφ'_cont : Continuous φ' :=
      continuous_const.div (continuous_const.mul (hv_cont.comp hφ_cont))
        (fun t ↦ (mul_pos h2pi_pos (hv_pos (φ t))).ne')
    -- Reparametrized polar curve `z(t) = a(φ(t)) e^{i φ(t)}` with constant speed `ℓ / (2π)`.
    set z : ℝ → ℂ := fun t ↦ (a (φ t) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))
    set z' : ℝ → ℂ := fun t ↦
      (((deriv a (φ t) : ℝ) : ℂ) + Complex.I * (a (φ t) : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ)) * (φ' t : ℂ)
    have hz_deriv : ∀ t : ℝ, HasDerivAt z (z' t) t := fun t ↦ by
      have haφ := ((hda_deriv (φ t)).comp t (hφ_deriv t)).ofReal_comp
      have heφ := ((hφ_deriv t).ofReal_comp.const_mul Complex.I).cexp
      refine (haφ.mul heφ).congr_deriv ?_
      simp only [z', Complex.ofReal_mul, Function.comp_apply]; ring
    have hz_cont : Continuous z := by fun_prop
    have hz'_cont : Continuous z' := by fun_prop
    have hz_end : z 0 = z (2 * Real.pi) := by
      simp only [z, hφ_zero, hφ_two_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [show a (2 * Real.pi) = a 0 by simpa using ha_per2 0,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    have hz'_norm : ∀ t : ℝ, ‖z' t‖ = ℓ / (2 * Real.pi) := fun t ↦ by
      simp only [z', norm_mul, norm_exp_I_mul_ofReal, mul_one]
      have h1 : ‖((deriv a (φ t) : ℝ) : ℂ) + Complex.I * (a (φ t) : ℂ)‖ = v (φ t) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [v, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        congr 1; ring
      have hφ'_pos : 0 < φ' t := div_pos hℓ_pos (mul_pos h2pi_pos (hv_pos (φ t)))
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hφ'_pos.le]
      simp only [φ']
      field_simp [h2pi_pos.ne', (hv_pos (φ t)).ne']
    have hint_z'_sq : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z' t‖ ^ 2 = ℓ ^ 2 / (2 * Real.pi) := by
      rw [show (fun t ↦ ‖z' t‖ ^ 2) = fun _ ↦ (ℓ / (2 * Real.pi)) ^ 2 from
        funext fun t ↦ by rw [hz'_norm t], intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [h2pi_pos.ne']
    -- Cross-product area integral via change of variables.
    have hint_cross : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((z t).re * (z' t).im - (z t).im * (z' t).re) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), a u ^ 2 := by
      have hcross_pt : ∀ t : ℝ, (z t).re * (z' t).im - (z t).im * (z' t).re =
          a (φ t) ^ 2 * φ' t := fun t ↦ by
        have hexp : Complex.exp (Complex.I * (φ t : ℂ)) =
            (Real.cos (φ t) : ℂ) + (Real.sin (φ t) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [z, z', hexp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        linear_combination (a (φ t) ^ 2 * φ' t) * Real.cos_sq_add_sin_sq (φ t)
      rw [show (fun t ↦ (z t).re * (z' t).im - (z t).im * (z' t).re) =
          fun t ↦ a (φ t) ^ 2 * φ' t from funext hcross_pt]
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := 2 * Real.pi) (f := φ) (f' := φ') (g := fun u ↦ a u ^ 2)
        (fun t _ ↦ hφ_deriv t) hφ'_cont.continuousOn (ha_cont.pow 2)
      rwa [hφ_zero, hφ_two_pi] at hsub
    -- Apply Wirtinger's inequality on `[0, 2π]`.
    set m : ℂ := ⨍ y in (0 : ℝ)..(2 * Real.pi), z y
    have hwirt : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖z t - m‖ ^ 2 ≤ ℓ ^ 2 / (2 * Real.pi) := by
      have hac := hz_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t _ ↦ hz_deriv t) (hz'_cont.intervalIntegrable 0 (2 * Real.pi))
      have hmem : MemLp z' 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hz'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
          Ioc_subset_Icc_self 2
      have hw := TauCeti.integral_norm_sub_average_sq_le h2pi_pos hac
        (Filter.Eventually.of_forall fun t _ ↦ hz_deriv t) hz_end hmem
      rwa [sub_zero, div_self h2pi_pos.ne', one_pow, one_mul, hint_z'_sq] at hw
    -- Combine Wirtinger with the cross-product identity to get `z' = i (z - m)` on `[0, 2π]`.
    have hint_z'_re : ∫ t in (0 : ℝ)..(2 * Real.pi), (z' t).re = 0 := by
      have hre : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s ↦ (z s).re) (z' t).re t := fun t _ ↦
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hre
        ((Complex.continuous_re.comp hz'_cont).intervalIntegrable 0 (2 * Real.pi)), hz_end,
        sub_self]
    have hint_z'_im : ∫ t in (0 : ℝ)..(2 * Real.pi), (z' t).im = 0 := by
      have him : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s ↦ (z s).im) (z' t).im t := fun t _ ↦
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt him
        ((Complex.continuous_im.comp hz'_cont).intervalIntegrable 0 (2 * Real.pi)), hz_end,
        sub_self]
    have hint_cross_m : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((z t - m).re * (z' t).im - (z t - m).im * (z' t).re) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), a u ^ 2 := by
      have hdecomp : (fun t ↦ (z t - m).re * (z' t).im - (z t - m).im * (z' t).re) =
          fun t ↦ ((z t).re * (z' t).im - (z t).im * (z' t).re) -
            (m.re * (z' t).im - m.im * (z' t).re) :=
        funext fun t ↦ by simp only [Complex.sub_re, Complex.sub_im]; ring
      have hi1 : IntervalIntegrable
          (fun t ↦ (z t).re * (z' t).im - (z t).im * (z' t).re) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      have hi2 : IntervalIntegrable (fun t ↦ m.re * (z' t).im) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      have hi3 : IntervalIntegrable (fun t ↦ m.im * (z' t).re) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      rw [hdecomp, intervalIntegral.integral_sub hi1 (hi2.sub hi3),
        intervalIntegral.integral_sub hi2 hi3, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hint_z'_im, hint_z'_re, mul_zero, mul_zero,
        sub_self, sub_zero, hint_cross]
    have hint_diff_zero : ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖z' t - Complex.I * (z t - m)‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ ↦ sq_nonneg _)
      have hi_z' : IntervalIntegrable (fun t ↦ ‖z' t‖ ^ 2) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      have hi_zm : IntervalIntegrable (fun t ↦ ‖z t - m‖ ^ 2) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      have hi_cr : IntervalIntegrable
          (fun t ↦ 2 * ((z t - m).re * (z' t).im - (z t - m).im * (z' t).re))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 _
      rw [show (fun t ↦ ‖z' t - Complex.I * (z t - m)‖ ^ 2) =
          fun t ↦ (‖z' t‖ ^ 2 + ‖z t - m‖ ^ 2) -
            2 * ((z t - m).re * (z' t).im - (z t - m).im * (z' t).re) from
          funext fun t ↦ norm_sub_I_mul_sq (z t - m) (z' t),
        intervalIntegral.integral_sub (hi_z'.add hi_zm) hi_cr,
        intervalIntegral.integral_add hi_z' hi_zm, intervalIntegral.integral_const_mul,
        hint_z'_sq, hint_cross_m]
      have hrel : ℓ ^ 2 / (2 * Real.pi) + ℓ ^ 2 / (2 * Real.pi) -
          2 * ∫ u in (0 : ℝ)..(2 * Real.pi), a u ^ 2 = 0 := by
        have h1 : ℓ ^ 2 = 2 * Real.pi * ∫ u in (0 : ℝ)..(2 * Real.pi), a u ^ 2 := heq
        field_simp [Real.pi_pos.ne']; linarith
      linarith
    have hode : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), z' t = Complex.I * (z t - m) := fun t ht ↦ by
      have hcont_d : Continuous fun s ↦ ‖z' s - Complex.I * (z s - m)‖ ^ 2 := by fun_prop
      have hsq0 : ‖z' t - Complex.I * (z t - m)‖ ^ 2 = 0 := by
        by_contra hne
        have hgt := intervalIntegral.integral_pos h2pi_pos hcont_d.continuousOn
          (fun _ _ ↦ sq_nonneg _) ⟨t, ht, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)⟩
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    -- Solve `z' t = i (z t - m)` on `[0, 2π]` via `g(t) = e^{-it} (z(t) - m)`.
    set g : ℝ → ℂ := fun t ↦ Complex.exp (-(Complex.I * (t : ℂ))) * (z t - m)
    have hg_const : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), g t = g 0 := fun t ht ↦ by
      have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g 0 s := fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
        have hlin : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (x : ℂ))) (-Complex.I) s := by
          convert (by simpa using (hasDerivAt_id s).ofReal_comp.const_mul (-Complex.I) :
            HasDerivAt (fun x : ℝ ↦ (-Complex.I) * (x : ℂ)) (-Complex.I) s) using 1
          funext x; ring
        refine (hlin.cexp.mul ((hz_deriv s).sub_const m)).congr_deriv ?_
        rw [hode s hsIcc]; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      exact sub_eq_zero.mp hftc.symm
    set c₀ : ℂ := g 0
    have hnorm_Icc : ∀ u ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖(a u : ℂ) * Complex.exp (Complex.I * (u : ℂ)) - m‖ = ‖c₀‖ := fun u hu ↦ by
      have ht_mem : σ u ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by rw [← hσ_zero]; exact hσ_mono.monotone hu.1,
         by rw [← hσ_two_pi]; exact hσ_mono.monotone hu.2⟩
      have hmul := congrArg (fun w : ℂ ↦ Complex.exp (Complex.I * ((σ u : ℝ) : ℂ)) * w)
        (hg_const (σ u) ht_mem)
      dsimp only [g, c₀] at hmul
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
        mul_comm] at hmul
      rw [show (a u : ℂ) * Complex.exp (Complex.I * (u : ℂ)) = z (σ u) by simp only [z, hφσ u],
        hmul, norm_mul, norm_exp_I_mul_ofReal, mul_one]
    have hnorm_all : ∀ u : ℝ,
        ‖(a u : ℂ) * Complex.exp (Complex.I * (u : ℂ)) - m‖ = ‖c₀‖ := fun u ↦ by
      let k : ℤ := ⌊u / (2 * Real.pi)⌋
      set s : ℝ := u - (k : ℝ) * (2 * Real.pi)
      have hs : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (u / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (u / (2 * Real.pi)))
        exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
      have hu : u = s + (k : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
      have he_eq : Complex.exp (Complex.I * (u : ℂ)) = Complex.exp (Complex.I * (s : ℂ)) := by
        rw [hu]; push_cast; rw [mul_add, Complex.exp_add,
          show Complex.I * ((k : ℂ) * (2 * (Real.pi : ℂ))) =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [show a u = a s by rw [hu]; exact ha_per2.int_mul k s, he_eq]
      exact hnorm_Icc s hs
    have hm_zero : m = 0 := eq_zero_of_norm_polar_sub_const ha_per ha_pos hnorm_all
    refine ⟨‖c₀‖, fun u ↦ ?_⟩
    have hu := hnorm_all u
    rwa [hm_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_pos u).le,
      norm_exp_I_mul_ofReal, mul_one] at hu
  · rintro ⟨c, hc⟩
    have hc_pos : 0 < c := by rw [← hc 0]; exact ha_pos 0
    have hda : ∀ φ : ℝ, deriv a φ = 0 := fun φ ↦ by
      rw [show a = fun _ ↦ c from funext hc]; exact deriv_const φ c
    rw [show (fun φ ↦ Real.sqrt (a φ ^ 2 + deriv a φ ^ 2)) = fun _ ↦ c from
        funext fun φ ↦ by rw [hc φ, hda φ, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hc_pos.le],
      show (fun φ ↦ a φ ^ 2) = fun _ ↦ c ^ 2 from funext fun φ ↦ by rw [hc φ],
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      sub_zero]
    ring

/-! ### Theorem 4.1: Isoptic Limit Characterization of Constant Width -/

/-- A `SupportConvexCurve` has constant width if and only if the isoperimetric ratio
`L(α)² / (4π F(α))` of its `α`-isoptic curves tends to `1` as `α → 0⁺`. -/
theorem tendsto_isotopic_isoperimetric_ratio_iff_hasConstantWidth (γ : SupportConvexCurve) :
    Filter.Tendsto
        (fun α ↦ isotopicLength γ α ^ 2 / (4 * Real.pi * isotopicArea γ α))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ↔
      ∃ a : ℝ, HasConstantWidth γ a := by
  have htend := tendsto_isoperimetric_ratio_isotopic γ
  have hden_pos : 0 < 2 * Real.pi * ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ ^ 2 :=
    mul_pos (by positivity) (integral_width_sq_pos γ)
  have hrig := polar_isoperimetric_rigidity
    ((contDiff_width γ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    (width_periodic_pi γ) (width_pos γ)
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · intro h1
    have heq1 := tendsto_nhds_unique htend h1
    obtain ⟨a, ha⟩ := hrig.mp ((div_eq_one_iff_eq hden_pos.ne').mp heq1)
    exact ⟨a, hasConstantWidth_iff.mpr ha⟩
  · rintro ⟨a, ha⟩
    have heq1 := (div_eq_one_iff_eq hden_pos.ne').mpr (hrig.mpr ⟨a, hasConstantWidth_iff.mp ha⟩)
    rwa [heq1] at htend

end Papers.arxiv_2404_08349

end
