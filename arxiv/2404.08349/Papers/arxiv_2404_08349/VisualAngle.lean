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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Order.Basic

/-!
# Visual Angle and Isoptic Curves of Planar Convex Sets

Geometric properties of `visualAngle`, `isotopicPoint`, and `supportParamPoint` for a
`Geometry.SupportConvexCurve` (Sections 2–4 of Bruna–Cufí–Reventós), proved under standard Lean
axioms.
-/

public section

noncomputable section

open Geometry Metric Set
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2404_08349

/-! ### Helper Lemmas -/

private theorem not_exists_int_mul_two_pi_of_Ioo {a b : ℝ} (h1 : 0 < a - b)
    (h2 : a - b < 2 * Real.pi) : ¬ ∃ k : ℤ, a = b + (k : ℝ) * (2 * Real.pi) := fun ⟨k, hk⟩ ↦ by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < (k : ℝ))
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
  omega

private theorem exists_shift_Ico (x a : ℝ) :
    ∃ k : ℤ, x - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊(x - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x - a) / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x - a) / (2 * Real.pi)))]

private theorem le_of_sin_sub_nonneg {a b : ℝ} (hsin : 0 ≤ Real.sin (a - b))
    (h : b - a < Real.pi) : b ≤ a := by
  by_contra hlt; push Not at hlt
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < b - a) h
  rw [← neg_sub b a, Real.sin_neg] at hsin; linarith

private theorem unitOuterNormal_add_pi_sub (φ α : ℝ) :
    unitOuterNormal (φ + Real.pi - α) = -unitOuterNormal (φ - α) := by
  rw [show φ + Real.pi - α = (φ - α) + Real.pi by ring, unitOuterNormal_add_pi]

private theorem inner_eq_orthonormal_basis (v w : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    ⟪v, w⟫ = ⟪v, unitOuterNormal φ⟫ * ⟪w, unitOuterNormal φ⟫ +
      ⟪v, unitTangent φ⟫ * ⟪w, unitTangent φ⟫ := by
  rw [inner_finTwo, inner_finTwo, inner_finTwo, inner_finTwo, inner_finTwo,
    unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one, unitTangent_ofLp_zero,
    unitTangent_ofLp_one]
  linear_combination -(v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) * Real.cos_sq_add_sin_sq φ

private theorem sin_det (φ α : ℝ) :
    Real.sin φ * Real.cos (φ - α) - Real.cos φ * Real.sin (φ - α) = Real.sin α := by
  rw [← Real.sin_sub]; congr 1; ring

private theorem eq_isotopicPoint_of_inner_eq {γ : SupportConvexCurve}
    {P : EuclideanSpace ℝ (Fin 2)} {φ α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (h1 : ⟪P, unitOuterNormal φ⟫ = γ.h φ)
    (h2 : ⟪P, unitOuterNormal (φ + Real.pi - α)⟫ = γ.h (φ + Real.pi - α)) :
    P = isotopicPoint γ φ α := by
  have hs : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one] at h1
  rw [unitOuterNormal_add_pi_sub, inner_neg_right, inner_finTwo, unitOuterNormal_ofLp_zero,
    unitOuterNormal_ofLp_one] at h2
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, isotopicPoint_ofLp_zero]; field_simp [hs]
    linear_combination -P.ofLp 0 * sin_det φ α - Real.sin (φ - α) * h1 - Real.sin φ * h2
  · simp only [Fin.mk_one, Fin.isValue, isotopicPoint_ofLp_one]; field_simp [hs]
    linear_combination -P.ofLp 1 * sin_det φ α + Real.cos (φ - α) * h1 + Real.cos φ * h2

private theorem exists_inner_unitOuterNormal_eq_norm (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ ψ : ℝ, ⟪x, unitOuterNormal ψ⟫ = ‖x‖ := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  · refine ⟨Complex.arg (toComplex x), ?_⟩
    have hz_ne : toComplex x ≠ 0 :=
      fun h0 ↦ hx0 (norm_eq_zero.mp (by rw [← norm_toComplex x, h0, norm_zero]))
    rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one, Complex.cos_arg hz_ne,
      Complex.sin_arg, norm_toComplex, toComplex_re, toComplex_im]
    field_simp [(norm_pos_iff.mpr hx0).ne']; nlinarith [norm_sq_finTwo x]

private theorem abs_h_le_of_sq_lt {γ : SupportConvexCurve} {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (ψ : ℝ) : |γ.h ψ| ≤ R := by
  nlinarith [hR ψ, sq_nonneg (deriv γ.h ψ), sq_abs (γ.h ψ), abs_nonneg (γ.h ψ), hRpos]

/-! ### Supporting Lines and Tangent Rays for `isotopicPoint` -/

/-- `isotopicPoint γ φ α` lies on the supporting line with outer normal `φ`. -/
theorem inner_isotopicPoint_unitOuterNormal (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    ⟪isotopicPoint γ φ α, unitOuterNormal φ⟫ = γ.h φ := by
  rw [inner_finTwo, isotopicPoint_ofLp_zero, isotopicPoint_ofLp_one, unitOuterNormal_ofLp_zero,
    unitOuterNormal_ofLp_one]
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne']
  linear_combination γ.h φ * sin_det φ α

/-- `isotopicPoint γ φ α` lies on the supporting line with outer normal `φ + π - α`. -/
theorem inner_isotopicPoint_unitOuterNormal_shift (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    ⟪isotopicPoint γ φ α, unitOuterNormal (φ + Real.pi - α)⟫ = γ.h (φ + Real.pi - α) := by
  rw [unitOuterNormal_add_pi_sub, inner_neg_right, inner_finTwo, isotopicPoint_ofLp_zero,
    isotopicPoint_ofLp_one, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne']
  linear_combination γ.h (φ + Real.pi - α) * sin_det φ α

/-- The isoptic parametrization `φ ↦ isotopicPoint γ φ α` is `2π`-periodic. -/
theorem isotopicPoint_periodic (γ : SupportConvexCurve) (α : ℝ) :
    Function.Periodic (fun φ ↦ isotopicPoint γ φ α) (2 * Real.pi) := fun φ ↦ by
  have h1 : φ + 2 * Real.pi + Real.pi - α = (φ + Real.pi - α) + 2 * Real.pi := by ring
  have h2 : φ + 2 * Real.pi - α = (φ - α) + 2 * Real.pi := by ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, isotopicPoint_ofLp_zero, h1, h2, Real.sin_add_two_pi]
    rw [γ.periodic_h φ, γ.periodic_h (φ + Real.pi - α)]
  · simp only [Fin.mk_one, Fin.isValue, isotopicPoint_ofLp_one, h1, h2, Real.cos_add_two_pi]
    rw [γ.periodic_h φ, γ.periodic_h (φ + Real.pi - α)]

/-- Translating `γ` by `c` translates `isotopicPoint γ φ α` by `c`. -/
theorem isotopicPoint_translate (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    isotopicPoint (translate γ c) φ α = isotopicPoint γ φ α + c :=
  (eq_isotopicPoint_of_inner_eq hα
    (by rw [inner_add_left, inner_isotopicPoint_unitOuterNormal γ hα φ, translate_h])
    (by rw [inner_add_left, inner_isotopicPoint_unitOuterNormal_shift γ hα φ, translate_h])).symm

/-- Squared norm identity for `isotopicPoint γ φ α`:
`‖P(φ, α)‖² sin² α = h(φ)² + h(φ + π - α)² + 2 h(φ) h(φ + π - α) cos α`. -/
theorem norm_isotopicPoint_sq (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (φ : ℝ) :
    ‖isotopicPoint γ φ α‖ ^ 2 * Real.sin α ^ 2 =
      γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
        2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α := by
  have hs : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  rw [norm_sq_finTwo, isotopicPoint_ofLp_zero, isotopicPoint_ofLp_one]
  have h3 : Real.cos (φ - α) * Real.cos φ + Real.sin (φ - α) * Real.sin φ = Real.cos α := by
    rw [← Real.cos_sub, show φ - α - φ = -α by ring, Real.cos_neg]
  field_simp [hs]
  linear_combination γ.h φ ^ 2 * Real.cos_sq_add_sin_sq (φ - α) +
    γ.h (φ + Real.pi - α) ^ 2 * Real.cos_sq_add_sin_sq φ +
    2 * γ.h φ * γ.h (φ + Real.pi - α) * h3

/-- Forward tangent-ray distance from `γ.point φ` to `isotopicPoint γ φ α`. -/
def rayLen1 (γ : SupportConvexCurve) (φ α : ℝ) : ℝ :=
  (γ.h (φ + Real.pi - α) + γ.h φ * Real.cos α - deriv γ.h φ * Real.sin α) / Real.sin α

/-- Definitional unfolding of `rayLen1`. -/
theorem rayLen1_def (γ : SupportConvexCurve) (φ α : ℝ) :
    rayLen1 γ φ α =
      (γ.h (φ + Real.pi - α) + γ.h φ * Real.cos α - deriv γ.h φ * Real.sin α) / Real.sin α :=
  by rfl

/-- Backward tangent-ray distance from `γ.point (φ + π - α)` to `isotopicPoint γ φ α`. -/
def rayLen2 (γ : SupportConvexCurve) (φ α : ℝ) : ℝ :=
  (γ.h φ + γ.h (φ + Real.pi - α) * Real.cos α +
      deriv γ.h (φ + Real.pi - α) * Real.sin α) / Real.sin α

/-- Definitional unfolding of `rayLen2`. -/
theorem rayLen2_def (γ : SupportConvexCurve) (φ α : ℝ) :
    rayLen2 γ φ α =
      (γ.h φ + γ.h (φ + Real.pi - α) * Real.cos α +
          deriv γ.h (φ + Real.pi - α) * Real.sin α) / Real.sin α := by rfl

/-- The forward tangent-ray length `rayLen1 γ φ α` is strictly positive for `α ∈ (0, π)`. -/
theorem rayLen1_pos (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    0 < rayLen1 γ φ α := by
  have hlt := γ.inner_point_unitOuterNormal_lt (α := φ + Real.pi - α) (ψ := φ) fun ⟨k, hk⟩ ↦
    not_exists_int_mul_two_pi_of_Ioo (a := φ + Real.pi - α) (b := φ)
      (by linarith [hα.2]) (by linarith [hα.1, Real.pi_pos]) ⟨-k, by push_cast; linarith⟩
  rw [γ.inner_point_unitOuterNormal, show φ + Real.pi - α - φ = Real.pi - α by ring,
    Real.cos_pi_sub, Real.sin_pi_sub] at hlt
  rw [rayLen1_def]; exact div_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)

/-- The backward tangent-ray length `rayLen2 γ φ α` is strictly positive for `α ∈ (0, π)`. -/
theorem rayLen2_pos (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    0 < rayLen2 γ φ α := by
  have hlt := γ.inner_point_unitOuterNormal_lt (α := φ) (ψ := φ + Real.pi - α)
    (not_exists_int_mul_two_pi_of_Ioo (by linarith [hα.2]) (by linarith [hα.1, Real.pi_pos]))
  rw [γ.inner_point_unitOuterNormal, show φ - (φ + Real.pi - α) = -(Real.pi - α) by ring,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub] at hlt
  rw [rayLen2_def]; exact div_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)

/-- Forward tangent-ray formula for `isotopicPoint γ φ α`. -/
theorem isotopicPoint_eq_point_add_rayLen1 (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    isotopicPoint γ φ α = γ.point φ + rayLen1 γ φ α • unitTangent φ :=
  (eq_isotopicPoint_of_inner_eq hα
    (by rw [inner_add_left, inner_smul_left, γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero,
          Real.sin_zero, inner_unitTangent_unitOuterNormal, sub_self, Real.sin_zero]; ring)
    (by rw [inner_add_left, inner_smul_left, γ.inner_point_unitOuterNormal,
          inner_unitTangent_unitOuterNormal, show φ + Real.pi - α - φ = Real.pi - α by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, rayLen1_def, conj_trivial]
        field_simp [(Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne']; ring)).symm

/-- Backward tangent-ray formula for `isotopicPoint γ φ α`. -/
theorem isotopicPoint_eq_point_sub_rayLen2 (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    isotopicPoint γ φ α =
      γ.point (φ + Real.pi - α) - rayLen2 γ φ α • unitTangent (φ + Real.pi - α) :=
  (eq_isotopicPoint_of_inner_eq hα
    (by rw [inner_sub_left, inner_smul_left, γ.inner_point_unitOuterNormal,
          inner_unitTangent_unitOuterNormal, show φ - (φ + Real.pi - α) = -(Real.pi - α) by ring,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, rayLen2_def, conj_trivial]
        field_simp [(Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne']; ring)
    (by rw [inner_sub_left, inner_smul_left, γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero,
          Real.sin_zero, inner_unitTangent_unitOuterNormal, sub_self, Real.sin_zero]; ring)).symm

private theorem unitOuterNormal_combo (φ ψ₁ ψ : ℝ) :
    Real.sin (ψ₁ - φ) • unitOuterNormal ψ =
      Real.sin (ψ₁ - ψ) • unitOuterNormal φ + Real.sin (ψ - φ) • unitOuterNormal ψ₁ := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitOuterNormal_ofLp_zero]
    linear_combination Real.cos ψ * Real.sin_sub ψ₁ φ - Real.cos φ * Real.sin_sub ψ₁ ψ -
      Real.cos ψ₁ * Real.sin_sub ψ φ
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitOuterNormal_ofLp_one]
    linear_combination Real.sin ψ * Real.sin_sub ψ₁ φ - Real.sin φ * Real.sin_sub ψ₁ ψ -
      Real.sin ψ₁ * Real.sin_sub ψ φ

private theorem h_lt_inner_isotopicPoint_of_mem_Ioo (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) {φ ψ : ℝ} (hψ : ψ ∈ Set.Ioo φ (φ + Real.pi - α)) :
    γ.h ψ < ⟪isotopicPoint γ φ α, unitOuterNormal ψ⟫ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.2] : 0 < φ + Real.pi - α - ψ)
    (by linarith [hψ.1, hα.1])
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.1] : 0 < ψ - φ)
    (by linarith [hψ.2, hα.1])
  have h1 : 0 < ⟪isotopicPoint γ φ α - γ.point ψ, unitOuterNormal φ⟫ := by
    rw [inner_sub_left, inner_isotopicPoint_unitOuterNormal γ hα φ]
    linarith [γ.inner_point_unitOuterNormal_lt (not_exists_int_mul_two_pi_of_Ioo
      (a := ψ) (b := φ) (by linarith [hψ.1]) (by linarith [hψ.2, hα.1, Real.pi_pos]))]
  have h2 : 0 < ⟪isotopicPoint γ φ α - γ.point ψ, unitOuterNormal (φ + Real.pi - α)⟫ := by
    rw [inner_sub_left, inner_isotopicPoint_unitOuterNormal_shift γ hα φ]
    have hne : ¬ ∃ k : ℤ, ψ = (φ + Real.pi - α) + (k : ℝ) * (2 * Real.pi) := fun ⟨k, hk⟩ ↦
      not_exists_int_mul_two_pi_of_Ioo (a := φ + Real.pi - α) (b := ψ)
        (by linarith [hψ.2]) (by linarith [hψ.1, hα.1, Real.pi_pos]) ⟨-k, by push_cast; linarith⟩
    linarith [γ.inner_point_unitOuterNormal_lt hne]
  have hcombo := unitOuterNormal_combo φ (φ + Real.pi - α) ψ
  rw [show φ + Real.pi - α - φ = Real.pi - α by ring, Real.sin_pi_sub] at hcombo
  have hpt : ⟪γ.point ψ, unitOuterNormal ψ⟫ = γ.h ψ := by
    rw [γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero]; ring
  have hprod : Real.sin α * (⟪isotopicPoint γ φ α, unitOuterNormal ψ⟫ - γ.h ψ) =
      Real.sin (φ + Real.pi - α - ψ) * ⟪isotopicPoint γ φ α - γ.point ψ, unitOuterNormal φ⟫ +
      Real.sin (ψ - φ) * ⟪isotopicPoint γ φ α - γ.point ψ, unitOuterNormal (φ + Real.pi - α)⟫ := by
    rw [← hpt, ← inner_sub_left, ← inner_smul_right, hcombo, inner_add_right, inner_smul_right,
      inner_smul_right]
  nlinarith

private theorem inner_isotopicPoint_lt_h_of_mem_Ioo (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) {φ ψ : ℝ}
    (hψ : ψ ∈ Set.Ioo (φ + Real.pi - α) (φ + 2 * Real.pi)) :
    ⟪isotopicPoint γ φ α, unitOuterNormal ψ⟫ < γ.h ψ := by
  by_cases hle : ψ ≤ φ + Real.pi
  · rw [isotopicPoint_eq_point_sub_rayLen2 γ hα φ, inner_sub_left, inner_smul_left,
      inner_unitTangent_unitOuterNormal, conj_trivial]
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith [hψ.1] : 0 < ψ - (φ + Real.pi - α))
      (by linarith [hle, hα.2])
    nlinarith [γ.inner_point_unitOuterNormal_le (φ + Real.pi - α) ψ, rayLen2_pos γ hα φ]
  · push Not at hle
    rw [isotopicPoint_eq_point_add_rayLen1 γ hα φ, inner_add_left, inner_smul_left,
      inner_unitTangent_unitOuterNormal, conj_trivial]
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < ψ - φ - Real.pi)
      (by linarith [hψ.2])
    have heq : Real.sin (ψ - φ) = -Real.sin (ψ - φ - Real.pi) := by
      calc Real.sin (ψ - φ) = Real.sin ((ψ - φ - Real.pi) + Real.pi) := by ring_nf
        _ = -Real.sin (ψ - φ - Real.pi) := Real.sin_add_pi _
    nlinarith [γ.inner_point_unitOuterNormal_le φ ψ, rayLen1_pos γ hα φ]

/-- Every point `isotopicPoint γ φ α` (with `α ∈ (0, π)`) lies outside `γ.body`. -/
theorem isotopicPoint_notMem_body (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (φ : ℝ) : isotopicPoint γ φ α ∉ γ.body := fun hmem ↦ by
  linarith [h_lt_inner_isotopicPoint_of_mem_Ioo γ hα
    (show φ + (Real.pi - α) / 2 ∈ Set.Ioo φ (φ + Real.pi - α) from
      ⟨by linarith [hα.2], by linarith [hα.2]⟩),
    SupportConvexCurve.mem_body.mp hmem (φ + (Real.pi - α) / 2)]

/-! ### Exact Value of `visualAngle` at `isotopicPoint` -/

private theorem angle_le_of_nonpos_inners {α φ : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    {v w : EuclideanSpace ℝ (Fin 2)} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv1 : ⟪v, unitOuterNormal φ⟫ ≤ 0) (hv2 : ⟪v, unitOuterNormal (φ + Real.pi - α)⟫ ≤ 0)
    (hw1 : ⟪w, unitOuterNormal φ⟫ ≤ 0) (hw2 : ⟪w, unitOuterNormal (φ + Real.pi - α)⟫ ≤ 0) :
    InnerProductGeometry.angle v w ≤ α := by
  have hvec : Real.cos α • unitOuterNormal φ - Real.sin α • unitTangent φ =
      -unitOuterNormal (φ + Real.pi - α) := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, unitOuterNormal_ofLp_zero, unitTangent_ofLp_zero, unitOuterNormal_add_pi_sub,
        Real.cos_sub]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, unitOuterNormal_ofLp_one, unitTangent_ofLp_one, unitOuterNormal_add_pi_sub,
        Real.sin_sub]; ring
  have hcoord : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → ⟪u, unitOuterNormal φ⟫ ≤ 0 →
      ⟪u, unitOuterNormal (φ + Real.pi - α)⟫ ≤ 0 →
      ∃ θ ∈ Set.Icc 0 α, ⟪u, -unitTangent φ⟫ = ‖u‖ * Real.cos θ ∧
        ⟪u, -unitOuterNormal φ⟫ = ‖u‖ * Real.sin θ := fun u hu0 hu1 hu2 ↦ by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hsq : ⟪u, -unitTangent φ⟫ ^ 2 + ⟪u, -unitOuterNormal φ⟫ ^ 2 = ‖u‖ ^ 2 := by
      have hb := inner_eq_orthonormal_basis u u φ
      rw [real_inner_self_eq_norm_sq] at hb; simp only [inner_neg_right, neg_sq]; linarith
    have habs : |⟪u, -unitTangent φ⟫ / ‖u‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hu_pos, div_le_one hu_pos]
      nlinarith [sq_abs ⟪u, -unitTangent φ⟫, abs_nonneg ⟪u, -unitTangent φ⟫]
    set θ := Real.arccos (⟪u, -unitTangent φ⟫ / ‖u‖)
    have hcos := Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
    have hsin : Real.sin θ = ⟪u, -unitOuterNormal φ⟫ / ‖u‖ := by
      rw [Real.sin_arccos, show 1 - (⟪u, -unitTangent φ⟫ / ‖u‖) ^ 2 =
        (⟪u, -unitOuterNormal φ⟫ / ‖u‖) ^ 2 by field_simp [hu_pos.ne']; linarith,
        Real.sqrt_sq (div_nonneg (by rw [inner_neg_right]; linarith) hu_pos.le)]
    have hlin : 0 ≤ ⟪u, -unitTangent φ⟫ * Real.sin α - ⟪u, -unitOuterNormal φ⟫ * Real.cos α := by
      have : ⟪u, -unitTangent φ⟫ * Real.sin α - ⟪u, -unitOuterNormal φ⟫ * Real.cos α =
          ⟪u, Real.cos α • unitOuterNormal φ - Real.sin α • unitTangent φ⟫ := by
        rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_neg_right, inner_neg_right]
        ring
      rw [this, hvec, inner_neg_right]; linarith
    have hsin_sub : 0 ≤ Real.sin (α - θ) := by
      rw [Real.sin_sub, hcos, hsin, show Real.sin α * (⟪u, -unitTangent φ⟫ / ‖u‖) -
        Real.cos α * (⟪u, -unitOuterNormal φ⟫ / ‖u‖) =
        (⟪u, -unitTangent φ⟫ * Real.sin α - ⟪u, -unitOuterNormal φ⟫ * Real.cos α) / ‖u‖ by ring]
      exact div_nonneg hlin hu_pos.le
    exact ⟨θ, ⟨Real.arccos_nonneg _, le_of_sin_sub_nonneg hsin_sub
        (by linarith [Real.arccos_le_pi (⟪u, -unitTangent φ⟫ / ‖u‖), hα.1])⟩,
      by field_simp [hu_pos.ne'] at hcos; linarith,
      by field_simp [hu_pos.ne'] at hsin; linarith⟩
  obtain ⟨θv, hθv, hv_c, hv_s⟩ := hcoord v hv0 hv1 hv2
  obtain ⟨θw, hθw, hw_c, hw_s⟩ := hcoord w hw0 hw1 hw2
  have hinner : ⟪v, w⟫ = ⟪v, -unitTangent φ⟫ * ⟪w, -unitTangent φ⟫ +
      ⟪v, -unitOuterNormal φ⟫ * ⟪w, -unitOuterNormal φ⟫ := by
    have hb := inner_eq_orthonormal_basis v w φ
    simp only [inner_neg_right, neg_mul, mul_neg, neg_neg]; linarith
  have hratio : ⟪v, w⟫ / (‖v‖ * ‖w‖) = Real.cos |θv - θw| := by
    rw [hinner, hv_c, hv_s, hw_c, hw_s, Real.cos_abs, Real.cos_sub]
    field_simp [(norm_pos_iff.mpr hv0).ne', (norm_pos_iff.mpr hw0).ne']
  have habs_le : |θv - θw| ≤ α :=
    abs_le.mpr ⟨by linarith [hθv.1, hθw.2], by linarith [hθv.2, hθw.1]⟩
  rw [InnerProductGeometry.angle, hratio, Real.arccos_cos (abs_nonneg _) (habs_le.trans hα.2.le)]
  exact habs_le

/-- The visual angle of `γ.body` from `isotopicPoint γ φ α` equals `α`. -/
theorem visualAngle_isotopicPoint (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (φ : ℝ) : visualAngle γ (isotopicPoint γ φ α) = α := by
  set P := isotopicPoint γ φ α
  have hnotmem : P ∉ γ.body := isotopicPoint_notMem_body γ hα φ
  rw [visualAngle_def]
  apply le_antisymm
  · refine csSup_le ⟨_, γ.point φ, γ.point_mem_body φ, γ.point φ, γ.point_mem_body φ, rfl⟩ ?_
    rintro θ ⟨x, hx, y, hy, rfl⟩
    have hpt : ∀ z ∈ γ.body, z - P ≠ 0 ∧ ⟪z - P, unitOuterNormal φ⟫ ≤ 0 ∧
        ⟪z - P, unitOuterNormal (φ + Real.pi - α)⟫ ≤ 0 := fun z hz ↦
      ⟨sub_ne_zero.mpr (fun h ↦ hnotmem (h ▸ hz)),
        by rw [inner_sub_left, inner_isotopicPoint_unitOuterNormal γ hα φ]
           linarith [SupportConvexCurve.mem_body.mp hz φ],
        by rw [inner_sub_left, inner_isotopicPoint_unitOuterNormal_shift γ hα φ]
           linarith [SupportConvexCurve.mem_body.mp hz (φ + Real.pi - α)]⟩
    exact angle_le_of_nonpos_inners hα (hpt x hx).1 (hpt y hy).1 (hpt x hx).2.1 (hpt x hx).2.2
      (hpt y hy).2.1 (hpt y hy).2.2
  · refine le_csSup ⟨Real.pi,
      by rintro _ ⟨_, _, _, _, rfl⟩; exact InnerProductGeometry.angle_le_pi _ _⟩ ?_
    refine ⟨γ.point φ, γ.point_mem_body φ, γ.point (φ + Real.pi - α), γ.point_mem_body _, ?_⟩
    have h1 : γ.point φ - P = rayLen1 γ φ α • (-unitTangent φ) := by
      rw [show P = γ.point φ + rayLen1 γ φ α • unitTangent φ from
        isotopicPoint_eq_point_add_rayLen1 γ hα φ, smul_neg]; abel
    have h2 : γ.point (φ + Real.pi - α) - P = rayLen2 γ φ α • unitTangent (φ + Real.pi - α) := by
      rw [show P = γ.point (φ + Real.pi - α) - rayLen2 γ φ α • unitTangent (φ + Real.pi - α)
        from isotopicPoint_eq_point_sub_rayLen2 γ hα φ]; abel
    rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos _ _ (rayLen1_pos γ hα φ),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (rayLen2_pos γ hα φ),
      InnerProductGeometry.angle, inner_neg_left, inner_unitTangent_unitTangent, norm_neg,
      norm_unitTangent, norm_unitTangent, mul_one, div_one,
      show φ + Real.pi - α - φ = Real.pi - α by ring, Real.cos_pi_sub, neg_neg,
      Real.arccos_cos hα.1.le hα.2.le]

/-! ### Bijectivity of the Isoptic Parametrization -/

private theorem exists_isotopicPoint_of_notMem_body (γ : SupportConvexCurve)
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∉ γ.body) :
    ∃ φ ∈ Set.Ico 0 (2 * Real.pi), ∃ α ∈ Set.Ioo 0 Real.pi, isotopicPoint γ φ α = P := by
  let g : ℝ → ℝ := fun ψ ↦ ⟪P, unitOuterNormal ψ⟫ - γ.h ψ
  have hg_cont : Continuous g := by
    have hu : (fun ψ ↦ ⟪P, unitOuterNormal ψ⟫) =
        fun ψ ↦ P.ofLp 0 * Real.cos ψ + P.ofLp 1 * Real.sin ψ := by
      ext ψ; rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
    exact (hu ▸ by fun_prop : Continuous fun ψ ↦ ⟪P, unitOuterNormal ψ⟫).sub γ.continuous_h
  have hg_anti : ∀ ψ, g ψ + g (ψ + Real.pi) < 0 := fun ψ ↦ by
    dsimp only [g]; rw [unitOuterNormal_add_pi, inner_neg_right]
    have hw := width_pos γ ψ; rw [width_apply] at hw; linarith
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : ℝ, 0 < g ψ₀ := by
    by_contra h; push Not at h
    exact hP (SupportConvexCurve.mem_body.mpr (fun ψ ↦ sub_nonpos.mp (h ψ)))
  let A : Set ℝ := {ψ | ψ ≤ ψ₀ ∧ g ψ ≤ 0}; let B : Set ℝ := {ψ | ψ₀ ≤ ψ ∧ g ψ ≤ 0}
  have hA_ne : A.Nonempty := ⟨ψ₀ - Real.pi, by linarith [Real.pi_pos], by
    have := hg_anti (ψ₀ - Real.pi); rw [sub_add_cancel] at this; linarith⟩
  have hB_ne : B.Nonempty := ⟨ψ₀ + Real.pi, by linarith [Real.pi_pos], by linarith [hg_anti ψ₀]⟩
  have hA_bdd : BddAbove A := ⟨ψ₀, fun _ h ↦ h.1⟩; have hB_bdd : BddBelow B := ⟨ψ₀, fun _ h ↦ h.1⟩
  let φ₁ := sSup A; let ψ₁ := sInf B
  have hφ₁_mem : φ₁ ∈ A :=
    (isClosed_Iic.inter (isClosed_le hg_cont continuous_const)).csSup_mem hA_ne hA_bdd
  have hψ₁_mem : ψ₁ ∈ B :=
    (isClosed_Ici.inter (isClosed_le hg_cont continuous_const)).csInf_mem hB_ne hB_bdd
  have hφ₁_lt : φ₁ < ψ₀ := lt_of_le_of_ne hφ₁_mem.1 (fun h ↦ by linarith [hφ₁_mem.2, h ▸ hψ₀])
  have hψ₁_gt : ψ₀ < ψ₁ := lt_of_le_of_ne hψ₁_mem.1 (fun h ↦ by linarith [hψ₁_mem.2, h ▸ hψ₀])
  have hpos_Ioo : ∀ ψ ∈ Set.Ioo φ₁ ψ₁, 0 < g ψ := fun ψ hψ ↦ by
    by_contra hle; push Not at hle
    rcases le_total ψ ψ₀ with h | h
    · exact absurd (le_csSup hA_bdd ⟨h, hle⟩) (not_le_of_gt hψ.1)
    · exact absurd (csInf_le hB_bdd ⟨h, hle⟩) (not_le_of_gt hψ.2)
  have hcl : Set.Icc φ₁ ψ₁ ⊆ {ψ | 0 ≤ g ψ} := by
    rw [← closure_Ioo (by linarith : φ₁ ≠ ψ₁)]
    exact (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr fun ψ h ↦ (hpos_Ioo ψ h).le
  have hgφ₁ : g φ₁ = 0 := le_antisymm hφ₁_mem.2 (hcl ⟨le_rfl, by linarith⟩)
  have hgψ₁ : g ψ₁ = 0 := le_antisymm hψ₁_mem.2 (hcl ⟨by linarith, le_rfl⟩)
  have hdiff_lt : ψ₁ - φ₁ < Real.pi := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have h1 := hg_anti φ₁; rw [show φ₁ + Real.pi = ψ₁ by linarith, hgφ₁, hgψ₁] at h1; linarith
    · let m := (φ₁ + (ψ₁ - Real.pi)) / 2
      linarith [hpos_Ioo m ⟨by dsimp [m]; linarith, by dsimp [m]; linarith [Real.pi_pos]⟩,
        hpos_Ioo (m + Real.pi) ⟨by dsimp [m]; linarith [Real.pi_pos], by dsimp [m]; linarith⟩,
        hg_anti m]
  let α := Real.pi - (ψ₁ - φ₁)
  have hα : α ∈ Set.Ioo 0 Real.pi := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hPeq : P = isotopicPoint γ φ₁ α := eq_isotopicPoint_of_inner_eq hα (sub_eq_zero.mp hgφ₁)
    (by rw [show φ₁ + Real.pi - α = ψ₁ by dsimp [α]; ring]; exact sub_eq_zero.mp hgψ₁)
  obtain ⟨k, hk⟩ := exists_shift_Ico φ₁ 0; rw [zero_add] at hk
  set φ := φ₁ - (k : ℝ) * (2 * Real.pi)
  have hφ₁_eq : φ₁ = φ + (k : ℝ) * (2 * Real.pi) := by dsimp [φ]; ring
  exact ⟨φ, hk, α, hα, by rw [hPeq, hφ₁_eq]; exact ((isotopicPoint_periodic γ α).int_mul k φ).symm⟩

private theorem eq_mod_two_pi_of_inner_eq_and_tangent_pos {γ : SupportConvexCurve}
    {φ₀ α φ : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (h1 : ⟪isotopicPoint γ φ₀ α, unitOuterNormal φ⟫ = γ.h φ)
    (h2 : 0 < ⟪isotopicPoint γ φ₀ α - γ.point φ, unitTangent φ⟫) :
    ∃ k : ℤ, φ = φ₀ + (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hψ_mem⟩ := exists_shift_Ico φ φ₀
  set ψ := φ - (k : ℝ) * (2 * Real.pi)
  have hshift : φ = ψ + (k : ℝ) * (2 * Real.pi) := by dsimp [ψ]; ring
  have ht_eq : unitTangent ψ = unitTangent φ :=
    hshift ▸ (Function.Periodic.int_mul unitTangent_add_two_pi k ψ).symm
  have hpt_eq : γ.point ψ = γ.point φ := hshift ▸ (γ.periodic_point.int_mul k ψ).symm
  have hψ_eq : ⟪isotopicPoint γ φ₀ α, unitOuterNormal ψ⟫ = γ.h ψ := by
    rw [(hshift ▸ (Function.Periodic.int_mul unitOuterNormal_add_two_pi k ψ).symm :
        unitOuterNormal ψ = unitOuterNormal φ),
      (hshift ▸ (γ.periodic_h.int_mul k ψ).symm : γ.h ψ = γ.h φ), h1]
  have hψ_cases : ψ = φ₀ ∨ ψ = φ₀ + Real.pi - α := by
    by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.2 with hlt | hgt
    · linarith [h_lt_inner_isotopicPoint_of_mem_Ioo γ hα
        ⟨lt_of_le_of_ne hψ_mem.1 (Ne.symm hne.1), hlt⟩]
    · linarith [inner_isotopicPoint_lt_h_of_mem_Ioo γ hα ⟨hgt, hψ_mem.2⟩]
  rcases hψ_cases with hgood | hbad
  · exact ⟨k, by linarith⟩
  · exfalso
    have hneg : ⟪isotopicPoint γ φ₀ α - γ.point ψ, unitTangent ψ⟫ = -rayLen2 γ φ₀ α := by
      rw [isotopicPoint_eq_point_sub_rayLen2 γ hα φ₀, hbad, sub_sub_cancel_left,
        inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
        conj_trivial]; ring
    rw [hpt_eq, ht_eq] at hneg; linarith [rayLen2_pos γ hα φ₀]

/-- Every exterior point `P ∉ γ.body` has a unique coordinate `(φ, α) ∈ [0, 2π) × (0, π)`. -/
theorem exists_unique_isotopicPoint_of_notMem_body (γ : SupportConvexCurve)
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∉ γ.body) :
    ∃! q : ℝ × ℝ, q ∈ Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi ∧
      isotopicPoint γ q.1 q.2 = P := by
  obtain ⟨φ, hφ, α, hα, hPeq⟩ := exists_isotopicPoint_of_notMem_body γ hP
  refine ⟨(φ, α), ⟨⟨hφ, hα⟩, hPeq⟩, ?_⟩
  rintro ⟨φ', α'⟩ ⟨⟨hφ', hα'⟩, hPeq'⟩
  have hα_eq : α' = α := by
    linarith [hPeq ▸ visualAngle_isotopicPoint γ hα φ, hPeq' ▸ visualAngle_isotopicPoint γ hα' φ']
  subst hα_eq
  have hinner : ⟪isotopicPoint γ φ α', unitOuterNormal φ'⟫ = γ.h φ' := by
    rw [hPeq, ← hPeq', inner_isotopicPoint_unitOuterNormal γ hα' φ']
  have htan : 0 < ⟪isotopicPoint γ φ α' - γ.point φ', unitTangent φ'⟫ := by
    rw [hPeq, ← hPeq', isotopicPoint_eq_point_add_rayLen1 γ hα' φ', add_sub_cancel_left,
      inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent, conj_trivial]
    simpa using rayLen1_pos γ hα' φ'
  obtain ⟨k, hk⟩ := eq_mod_two_pi_of_inner_eq_and_tangent_pos hα' hinner htan
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [hφ.2, hφ'.1] : (-1 : ℝ) < (k : ℝ))
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [hφ.1, hφ'.2] : (k : ℝ) < 1)
  exact Prod.ext (by rw [hk, show k = 0 by omega]; simp) rfl

/-- The isoptic map `(φ, α) ↦ isotopicPoint γ φ α` is a bijection onto `(γ.body)ᶜ`. -/
theorem isotopicPoint_bijOn (γ : SupportConvexCurve) :
    Set.BijOn (fun q : ℝ × ℝ ↦ isotopicPoint γ q.1 q.2)
      (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi) (γ.body)ᶜ :=
  ⟨fun q hq ↦ isotopicPoint_notMem_body γ hq.2 q.1,
   fun q₁ h1 q₂ h2 heq ↦ by
     obtain ⟨_, _, hu⟩ :=
       exists_unique_isotopicPoint_of_notMem_body γ (isotopicPoint_notMem_body γ h2.2 q₂.1)
     exact (hu q₁ ⟨h1, heq⟩).trans (hu q₂ ⟨h2, rfl⟩).symm,
   fun P hP ↦ by
     obtain ⟨q, ⟨hq, hPeq⟩, _⟩ := exists_unique_isotopicPoint_of_notMem_body γ hP
     exact ⟨q, hq, hPeq⟩⟩

/-- For `α ∈ (0, π)`, the `α`-isotopic set equals the range of `φ ↦ isotopicPoint γ φ α`. -/
theorem isotopicSet_eq_range (γ : SupportConvexCurve) {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    isotopicSet γ α = Set.range (fun φ ↦ isotopicPoint γ φ α) := by
  ext P; simp only [mem_isotopicSet, Set.mem_range]
  refine ⟨fun ⟨hP, hvis⟩ ↦ ?_, fun ⟨φ, h⟩ ↦ h ▸ ⟨isotopicPoint_notMem_body γ hα φ,
    visualAngle_isotopicPoint γ hα φ⟩⟩
  obtain ⟨φ, _, α', hα', hPeq⟩ := exists_isotopicPoint_of_notMem_body γ hP
  have hα_eq : α' = α := by
    have h1 := visualAngle_isotopicPoint γ hα' φ; rw [hPeq, hvis] at h1; exact h1.symm
  exact ⟨φ, hα_eq ▸ hPeq⟩

/-- Every exterior point `P ∉ γ.body` has visual angle strictly in `(0, π)`. -/
theorem visualAngle_mem_Ioo_of_notMem_body (γ : SupportConvexCurve)
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∉ γ.body) :
    visualAngle γ P ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨φ, _, α, hα, hPeq⟩ := exists_isotopicPoint_of_notMem_body γ hP
  rwa [← hPeq, visualAngle_isotopicPoint γ hα φ]

/-! ### Translation Invariance and Ball Bound for `visualAngle` -/

/-- The visual angle is invariant under simultaneous translation of the body and viewpoint. -/
theorem visualAngle_translate (γ : SupportConvexCurve) (c P : EuclideanSpace ℝ (Fin 2)) :
    visualAngle (translate γ c) (P + c) = visualAngle γ P := by
  rw [visualAngle_def, visualAngle_def]; congr 1; ext θ
  refine ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x - c, (mem_translate_body_iff γ c x).mp hx,
      y - c, (mem_translate_body_iff γ c y).mp hy, by
        rwa [show x - c - P = x - (P + c) by abel, show y - c - P = y - (P + c) by abel]⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x + c, (mem_translate_body_iff γ c (x + c)).mpr (by simpa using hx),
      y + c, (mem_translate_body_iff γ c (y + c)).mpr (by simpa using hy), by
        rwa [show x + c - (P + c) = x - P by abel, show y + c - (P + c) = y - P by abel]⟩⟩

/-- Translating `γ` by `d` translates any isotopic circle of center `c` to center `c + d`. -/
theorem isIsotopicCircle_translate_iff (γ : SupportConvexCurve) (α : ℝ)
    (c d : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsIsotopicCircle (translate γ d) α (c + d) R ↔ IsIsotopicCircle γ α c R := by
  simp only [isIsotopicCircle_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmem : ∀ P, (P + d ∈ isotopicSet (translate γ d) α ↔ P + d ∈ Metric.sphere (c + d) R) ↔
      (P ∈ isotopicSet γ α ↔ P ∈ Metric.sphere c R) := fun P ↦ by
    simp only [mem_isotopicSet, mem_translate_body_iff, add_sub_cancel_right,
      visualAngle_translate, Metric.mem_sphere, dist_eq_norm,
      show P + d - (c + d) = P - c by abel]
  exact ⟨fun h ↦ Set.ext fun P ↦ (hmem P).mp (by rw [h]),
    fun h ↦ Set.ext fun P ↦ by have := (hmem (P - d)).mpr (by rw [h]); rwa [sub_add_cancel] at this⟩

/-- If `γ.body ⊆ ball 0 R₀` and `R₀ < ‖P‖`, then `visualAngle γ P ≤ 2 arcsin (R₀ / ‖P‖)`. -/
theorem visualAngle_le_two_arcsin (γ : SupportConvexCurve) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hsub : γ.body ⊆ Metric.ball 0 R₀) {P : EuclideanSpace ℝ (Fin 2)} (hP : R₀ < ‖P‖) :
    visualAngle γ P ≤ 2 * Real.arcsin (R₀ / ‖P‖) := by
  have hP_pos : 0 < ‖P‖ := by linarith
  have hbound : ∀ x ∈ γ.body,
      InnerProductGeometry.angle (x - P) (-P) ≤ Real.arcsin (R₀ / ‖P‖) := fun x hx ↦ by
    have hx_norm : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hsub hx
    have hdiff_pos : 0 < ‖x - P‖ := by
      have := norm_sub_norm_le P x; rw [norm_sub_rev] at this; linarith
    have hin : ⟪x - P, -P⟫ = ‖P‖ ^ 2 - ⟪x, P⟫ := by
      rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]; ring
    have hinner_pos : 0 < ⟪x - P, -P⟫ := by rw [hin]; nlinarith [real_inner_le_norm x P]
    have hangle_le : InnerProductGeometry.angle (x - P) (-P) ≤ Real.pi / 2 := by
      rw [InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
      exact div_nonneg hinner_pos.le (by positivity)
    have hsin_sq : Real.sin (InnerProductGeometry.angle (x - P) (-P)) ^ 2 ≤ (R₀ / ‖P‖) ^ 2 := by
      rw [Real.sin_sq, InnerProductGeometry.cos_angle, norm_neg]
      have hident : ‖x - P‖ ^ 2 * ‖P‖ ^ 2 - ⟪x - P, -P⟫ ^ 2 =
          ‖x‖ ^ 2 * ‖x - P‖ ^ 2 - (‖x‖ ^ 2 - ⟪x, P⟫) ^ 2 := by
        rw [hin]; linear_combination (‖P‖ ^ 2 - ‖x‖ ^ 2) * norm_sub_sq_real x P
      have hxsq : ‖x‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg x]
      have hnum : ‖x - P‖ ^ 2 * ‖P‖ ^ 2 - ⟪x - P, -P⟫ ^ 2 ≤ R₀ ^ 2 * ‖x - P‖ ^ 2 := by
        rw [hident]; nlinarith [sq_nonneg (‖x‖ ^ 2 - ⟪x, P⟫), sq_nonneg ‖x - P‖]
      have hden : 0 < ‖x - P‖ ^ 2 * ‖P‖ ^ 2 := by positivity
      rw [div_pow, div_pow, mul_pow, one_sub_div hden.ne', div_le_div_iff₀ hden (by positivity)]
      nlinarith
    have hsin_le : Real.sin (InnerProductGeometry.angle (x - P) (-P)) ≤ R₀ / ‖P‖ := by
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg (x - P) (-P))
        (InnerProductGeometry.angle_le_pi (x - P) (-P)), div_nonneg hR₀.le hP_pos.le]
    calc InnerProductGeometry.angle (x - P) (-P)
        = Real.arcsin (Real.sin (InnerProductGeometry.angle (x - P) (-P))) :=
            (Real.arcsin_sin (by linarith [InnerProductGeometry.angle_nonneg (x - P) (-P),
              Real.pi_pos]) hangle_le).symm
      _ ≤ Real.arcsin (R₀ / ‖P‖) := Real.arcsin_le_arcsin hsin_le
  rw [visualAngle_def]
  refine csSup_le ⟨_, γ.point 0, γ.point_mem_body 0, γ.point 0, γ.point_mem_body 0, rfl⟩ ?_
  rintro θ ⟨x, hx, y, hy, rfl⟩
  have htri := InnerProductGeometry.angle_le_angle_add_angle (x - P) (-P) (y - P)
  rw [InnerProductGeometry.angle_comm (-P) (y - P)] at htri
  linarith [hbound x hx, hbound y hy]

/-! ### Fundamental Relations for `supportParamPoint` and Isotopic Circles -/

/-- Every support-parametrized circle point `supportParamPoint γ R φ` has norm `R`. -/
theorem norm_supportParamPoint (γ : SupportConvexCurve) {R : ℝ} (hR : ∀ ψ, |γ.h ψ| ≤ R)
    (hRpos : 0 ≤ R) (φ : ℝ) : ‖supportParamPoint γ R φ‖ = R := by
  have hsq_le : γ.h φ ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs (γ.h φ), hR φ, abs_nonneg (γ.h φ)]
  have hsq : ‖supportParamPoint γ R φ‖ ^ 2 = R ^ 2 := by
    rw [supportParamPoint_def, norm_sq_finTwo]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitOuterNormal_ofLp_zero,
      unitOuterNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one]
    linear_combination (γ.h φ ^ 2 + Real.sqrt (R ^ 2 - γ.h φ ^ 2) ^ 2) *
      Real.cos_sq_add_sin_sq φ + Real.sq_sqrt (sub_nonneg.mpr hsq_le)
  nlinarith [norm_nonneg (supportParamPoint γ R φ), hRpos]

/-- Polar-coordinate expression `supportParamPoint γ R φ = polarPoint R (φ + arccos (h(φ) / R))`. -/
theorem supportParamPoint_eq_polarPoint (γ : SupportConvexCurve) {R : ℝ} (hR : ∀ ψ, |γ.h ψ| ≤ R)
    (hRpos : 0 < R) (φ : ℝ) :
    supportParamPoint γ R φ = polarPoint R (φ + Real.arccos (γ.h φ / R)) := by
  have habs : |γ.h φ / R| ≤ 1 := by rw [abs_div, abs_of_pos hRpos, div_le_one hRpos]; exact hR φ
  have hcos := Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2
  have hsin : Real.sin (Real.arccos (γ.h φ / R)) = Real.sqrt (R ^ 2 - γ.h φ ^ 2) / R := by
    rw [Real.sin_arccos, show 1 - (γ.h φ / R) ^ 2 = (R ^ 2 - γ.h φ ^ 2) / R ^ 2 by
      field_simp [hRpos.ne'],
      Real.sqrt_div (by nlinarith [sq_abs (γ.h φ), hR φ, abs_nonneg (γ.h φ)]),
      Real.sqrt_sq hRpos.le]
  rw [supportParamPoint_def, polarPoint_def]; ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitOuterNormal_ofLp_zero, unitTangent_ofLp_zero, Real.cos_add, hcos, hsin]
    field_simp [hRpos.ne']; ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitOuterNormal_ofLp_one, unitTangent_ofLp_one, Real.sin_add, hcos, hsin]
    field_simp [hRpos.ne']

/-- If `γ.body ⊆ ball 0 R`, then `supportParamPoint γ R φ ∉ γ.body`. -/
theorem supportParamPoint_notMem_body (γ : SupportConvexCurve) {R : ℝ}
    (hsub : γ.body ⊆ Metric.ball 0 R) (hR : ∀ ψ, |γ.h ψ| ≤ R) (hRpos : 0 ≤ R) (φ : ℝ) :
    supportParamPoint γ R φ ∉ γ.body := fun hmem ↦ by
  have hlt : ‖supportParamPoint γ R φ‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hsub hmem
  linarith [norm_supportParamPoint γ hR hRpos φ]

/-- Under `h² + h'² < R²` and `γ.body ⊆ ball 0 R`, `supportParamPoint γ R φ` equals
`isotopicPoint γ φ (supportVisualAngle γ R φ)`. -/
theorem supportParamPoint_eq_isotopicPoint (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    supportParamPoint γ R φ = isotopicPoint γ φ (supportVisualAngle γ R φ) := by
  have habs := abs_h_le_of_sq_lt hRpos hR
  obtain ⟨φ₀, _, α, hα, hPeq⟩ :=
    exists_isotopicPoint_of_notMem_body γ (supportParamPoint_notMem_body γ hsub habs hRpos.le φ)
  have hvis : supportVisualAngle γ R φ = α := by
    rw [supportVisualAngle_def, ← hPeq, visualAngle_isotopicPoint γ hα φ₀]
  have h1 : ⟪isotopicPoint γ φ₀ α, unitOuterNormal φ⟫ = γ.h φ := by
    rw [hPeq, supportParamPoint_def, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, norm_unitOuterNormal, inner_unitTangent_unitOuterNormal,
      sub_self, Real.sin_zero, conj_trivial, conj_trivial]; ring
  have h2 : 0 < ⟪isotopicPoint γ φ₀ α - γ.point φ, unitTangent φ⟫ := by
    rw [hPeq, show supportParamPoint γ R φ - γ.point φ =
      (Real.sqrt (R ^ 2 - γ.h φ ^ 2) - deriv γ.h φ) • unitTangent φ by
      rw [supportParamPoint_def, SupportConvexCurve.point_apply, sub_smul]; abel,
      inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent, conj_trivial, one_pow, mul_one]
    have hrt := Real.sq_sqrt
      (show 0 ≤ R ^ 2 - γ.h φ ^ 2 by nlinarith [hR φ, sq_nonneg (deriv γ.h φ)])
    nlinarith [hR φ, Real.sqrt_nonneg (R ^ 2 - γ.h φ ^ 2)]
  obtain ⟨k, hk⟩ := eq_mod_two_pi_of_inner_eq_and_tangent_pos hα h1 h2
  have hper : isotopicPoint γ φ α = isotopicPoint γ φ₀ α :=
    hk ▸ (isotopicPoint_periodic γ α).int_mul k φ₀
  rw [hvis, hper, hPeq]

/-- Fundamental arccos identity (Section 3):
`arccos (h(φ) / R) + arccos (h(φ + π - w(R, φ)) / R) = π - w(R, φ)`. -/
theorem arccos_add_arccos_eq_pi_sub_supportVisualAngle (γ : SupportConvexCurve) {R : ℝ}
    (hRpos : 0 < R) (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2)
    (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    Real.arccos (γ.h φ / R) +
      Real.arccos (γ.h (φ + Real.pi - supportVisualAngle γ R φ) / R) =
      Real.pi - supportVisualAngle γ R φ := by
  have habs := abs_h_le_of_sq_lt hRpos hR
  set P := supportParamPoint γ R φ; set α := supportVisualAngle γ R φ
  set ψ₁ := φ + Real.pi - α; set θ₁ := Real.arccos (γ.h φ / R)
  have hα : α ∈ Set.Ioo 0 Real.pi := by
    dsimp only [α]; rw [supportVisualAngle_def]
    exact visualAngle_mem_Ioo_of_notMem_body γ
      (supportParamPoint_notMem_body γ hsub habs hRpos.le φ)
  have hP_iso : P = isotopicPoint γ φ α := supportParamPoint_eq_isotopicPoint γ hRpos hR hsub φ
  have hP_pol : P = polarPoint R (φ + θ₁) := supportParamPoint_eq_polarPoint γ habs hRpos φ
  have hu : ⟪P, unitOuterNormal ψ₁⟫ = γ.h ψ₁ :=
    hP_iso ▸ inner_isotopicPoint_unitOuterNormal_shift γ hα φ
  have hcos : Real.cos (Real.pi - α - θ₁) = γ.h ψ₁ / R := by
    have h2 : ⟪P, unitOuterNormal ψ₁⟫ = R * Real.cos (Real.pi - α - θ₁) := by
      rw [hP_pol, polarPoint_def, inner_smul_left, inner_unitOuterNormal_unitOuterNormal,
        conj_trivial, show ψ₁ - (φ + θ₁) = Real.pi - α - θ₁ by dsimp [ψ₁]; ring]
    field_simp [hRpos.ne']; linarith
  have htan_neg : ⟪P, unitTangent ψ₁⟫ < 0 := by
    have hnorm := inner_eq_orthonormal_basis P P ψ₁
    rw [real_inner_self_eq_norm_sq, norm_supportParamPoint γ habs hRpos.le φ, hu] at hnorm
    have htn : ⟪P, unitTangent ψ₁⟫ = deriv γ.h ψ₁ - rayLen2 γ φ α := by
      rw [hP_iso, isotopicPoint_eq_point_sub_rayLen2 γ hα φ, inner_sub_left, inner_smul_left,
        SupportConvexCurve.point_apply, inner_add_left, inner_smul_left, inner_smul_left,
        inner_unitOuterNormal_unitTangent, real_inner_self_eq_norm_sq, norm_unitTangent,
        conj_trivial, conj_trivial, conj_trivial]; ring
    by_contra hge; push Not at hge; nlinarith [hR ψ₁, rayLen2_pos γ hα φ]
  have hsin_pos : 0 < Real.sin (Real.pi - α - θ₁) := by
    have h1 : ⟪P, unitTangent ψ₁⟫ = -R * Real.sin (Real.pi - α - θ₁) := by
      rw [hP_pol, polarPoint_def, inner_smul_left, real_inner_comm,
        inner_unitTangent_unitOuterNormal, conj_trivial,
        show φ + θ₁ - ψ₁ = -(Real.pi - α - θ₁) by dsimp [ψ₁]; ring, Real.sin_neg]; ring
    nlinarith
  have harg_nn : 0 ≤ Real.pi - α - θ₁ := by
    linarith [le_of_sin_sub_nonneg (a := Real.pi - α) (b := θ₁) hsin_pos.le
      (by linarith [Real.arccos_le_pi (γ.h φ / R), hα.2])]
  have harc : Real.arccos (γ.h ψ₁ / R) = Real.pi - α - θ₁ := by
    rw [← hcos, Real.arccos_cos harg_nn (by linarith [hα.1, Real.arccos_nonneg (γ.h φ / R)])]
  linarith

/-- Fundamental squared trigonometric identity for `supportVisualAngle` (eq. (2202c)). -/
theorem supportVisualAngle_fundamental_sq (γ : SupportConvexCurve) {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ ψ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2) (hsub : γ.body ⊆ Metric.ball 0 R) (φ : ℝ) :
    γ.h φ ^ 2 + γ.h (φ + Real.pi - supportVisualAngle γ R φ) ^ 2 +
      2 * γ.h φ * γ.h (φ + Real.pi - supportVisualAngle γ R φ) *
        Real.cos (supportVisualAngle γ R φ) =
      R ^ 2 * Real.sin (supportVisualAngle γ R φ) ^ 2 := by
  have habs := abs_h_le_of_sq_lt hRpos hR
  have hα : supportVisualAngle γ R φ ∈ Set.Ioo 0 Real.pi := by
    rw [supportVisualAngle_def]
    exact visualAngle_mem_Ioo_of_notMem_body γ
      (supportParamPoint_notMem_body γ hsub habs hRpos.le φ)
  have h1 := norm_isotopicPoint_sq γ hα φ
  rw [← supportParamPoint_eq_isotopicPoint γ hRpos hR hsub φ,
    norm_supportParamPoint γ habs hRpos.le φ] at h1
  linarith

/-- If `γ` has an isotopic circle centered at the origin of radius `R`, then `γ.body ⊆ ball 0 R`. -/
theorem body_subset_ball_of_isIsotopicCircle_zero (γ : SupportConvexCurve) {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) : γ.body ⊆ Metric.ball 0 R := by
  rcases isIsotopicCircle_iff.mp hiso with ⟨hα0, hαpi, _, hset⟩
  have hα : α ∈ Set.Ioo 0 Real.pi := ⟨hα0, hαpi⟩
  have hh_le : ∀ ψ, γ.h ψ ≤ R := fun ψ ↦ by
    have hnorm : ‖isotopicPoint γ ψ α‖ = R := by
      have hmem : isotopicPoint γ ψ α ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R :=
        hset ▸ mem_isotopicSet.mpr ⟨isotopicPoint_notMem_body γ hα ψ,
          visualAngle_isotopicPoint γ hα ψ⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hmem
    calc γ.h ψ = ⟪isotopicPoint γ ψ α, unitOuterNormal ψ⟫ :=
          (inner_isotopicPoint_unitOuterNormal γ hα ψ).symm
      _ ≤ ‖isotopicPoint γ ψ α‖ * ‖unitOuterNormal ψ‖ := real_inner_le_norm _ _
      _ = R := by rw [hnorm, norm_unitOuterNormal, mul_one]
  intro x hx; rw [Metric.mem_ball, dist_zero_right]
  obtain ⟨ψ, hψ⟩ := exists_inner_unitOuterNormal_eq_norm x
  exact lt_of_le_of_ne (hψ ▸ (SupportConvexCurve.mem_body.mp hx ψ).trans (hh_le ψ)) fun heq ↦
    (mem_isotopicSet.mp (by rw [hset, Metric.mem_sphere, dist_zero_right]; exact heq)).1 hx

/-- For an isotopic circle centered at `0` of radius `R`, `h(ψ)² + h'(ψ)² < R²`. -/
theorem h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero (γ : SupportConvexCurve) {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (ψ : ℝ) : γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R ^ 2 := by
  have hlt : ‖γ.point ψ‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using
      body_subset_ball_of_isIsotopicCircle_zero γ hiso (γ.point_mem_body ψ)
  rw [← norm_point_sq γ ψ]
  nlinarith [norm_nonneg (γ.point ψ), (isIsotopicCircle_iff.mp hiso).2.2.1]

/-- For an isotopic circle centered at `0` of radius `R`, `supportVisualAngle γ R φ = α`. -/
theorem supportVisualAngle_of_isIsotopicCircle_zero (γ : SupportConvexCurve) {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (φ : ℝ) : supportVisualAngle γ R φ = α := by
  have hRpos := (isIsotopicCircle_iff.mp hiso).2.2.1
  have habs := abs_h_le_of_sq_lt hRpos (h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero γ hiso)
  have hmem : supportParamPoint γ R φ ∈ isotopicSet γ α := by
    rw [(isIsotopicCircle_iff.mp hiso).2.2.2, Metric.mem_sphere, dist_zero_right]
    exact norm_supportParamPoint γ habs hRpos.le φ
  rw [supportVisualAngle_def]; exact (mem_isotopicSet.mp hmem).2

/-- Arccos identity for an isotopic circle centered at `0` of radius `R`. -/
theorem arccos_add_arccos_of_isIsotopicCircle_zero (γ : SupportConvexCurve) {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (φ : ℝ) :
    Real.arccos (γ.h φ / R) + Real.arccos (γ.h (φ + Real.pi - α) / R) = Real.pi - α := by
  simpa [supportVisualAngle_of_isIsotopicCircle_zero γ hiso φ] using
    arccos_add_arccos_eq_pi_sub_supportVisualAngle γ (isIsotopicCircle_iff.mp hiso).2.2.1
      (h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero γ hiso)
      (body_subset_ball_of_isIsotopicCircle_zero γ hiso) φ

/-- Squared trigonometric identity for an isotopic circle centered at `0` of radius `R`. -/
theorem fundamental_sq_of_isIsotopicCircle_zero (γ : SupportConvexCurve) {α R : ℝ}
    (hiso : IsIsotopicCircle γ α 0 R) (φ : ℝ) :
    γ.h φ ^ 2 + γ.h (φ + Real.pi - α) ^ 2 +
      2 * γ.h φ * γ.h (φ + Real.pi - α) * Real.cos α = R ^ 2 * Real.sin α ^ 2 := by
  simpa [supportVisualAngle_of_isIsotopicCircle_zero γ hiso φ] using
    supportVisualAngle_fundamental_sq γ (isIsotopicCircle_iff.mp hiso).2.2.1
      (h_sq_add_deriv_sq_lt_of_isIsotopicCircle_zero γ hiso)
      (body_subset_ball_of_isIsotopicCircle_zero γ hiso) φ

end Papers.arxiv_2404_08349

end
