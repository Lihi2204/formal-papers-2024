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

public import PaperLib.Geometry.PlanarCurve.SupportFunction
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Core Definitions for Perimeter, Area, and Visual Angle of Planar Convex Sets

This module defines the geometric and Fourier-analytic quantities studied in J. Bruna, J. Cufí,
and A. Reventós, *On some relations between the Perimeter, the Area and the Visual Angle of a
Convex Set* (`arXiv:2404.08349`), built directly on the canonical carrier
`Geometry.SupportConvexCurve` for planar compact convex sets with `C²` strictly convex boundary.

## Main definitions

* `Papers.«arxiv-2404.08349».width`, `Papers.«arxiv-2404.08349».HasConstantWidth`: directional
  width `a(φ) = h(φ) + h(φ + π)` and the constant-width property.
* `Papers.«arxiv-2404.08349».translate`: translation of a `SupportConvexCurve` by a planar vector.
* `Papers.«arxiv-2404.08349».visualAngle`: the geometric visual angle `w(P)` of `γ.body` from `P`.
* `Papers.«arxiv-2404.08349».isotopicPoint`, `Papers.«arxiv-2404.08349».isotopicSet`,
  `Papers.«arxiv-2404.08349».isotopicLength`, `Papers.«arxiv-2404.08349».isotopicArea`,
  `Papers.«arxiv-2404.08349».IsIsotopicCircle`: isoptic curve parametrization, level set, length,
  enclosed area, and isotopic circle predicate.
* `Papers.«arxiv-2404.08349».supportParamPoint`, `Papers.«arxiv-2404.08349».supportVisualAngle`,
  `Papers.«arxiv-2404.08349».polarPoint`, `Papers.«arxiv-2404.08349».polarVisualAngle`: circle
  parametrizations `(R, φ)` and `(R, θ)` and their visual angles.
* `Papers.«arxiv-2404.08349».realFourierCosCoeff`, `Papers.«arxiv-2404.08349».realFourierSinCoeff`,
  `Papers.«arxiv-2404.08349».fourierAmpSq`, `Papers.«arxiv-2404.08349».hurwitzG`: real Fourier
  coefficients of the support function and Hurwitz's trigonometric functions `g_k(α)`.
-/

public section

noncomputable section

open Geometry MeasureTheory Metric Set
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2404_08349

/-! ### Planar Complex Identification -/

/-- Canonical identification of `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨x.ofLp 0, x.ofLp 1⟩

/-- Definitional unfolding of `toComplex`. -/
theorem toComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex x = ⟨x.ofLp 0, x.ofLp 1⟩ := by rfl

@[simp]
theorem toComplex_re (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).re = x.ofLp 0 := by rfl

@[simp]
theorem toComplex_im (x : EuclideanSpace ℝ (Fin 2)) : (toComplex x).im = x.ofLp 1 := by rfl

/-- Inverse identification from `ℂ` to `EuclideanSpace ℝ (Fin 2)`. -/
def fromComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

/-- Definitional unfolding of `fromComplex`. -/
theorem fromComplex_def (z : ℂ) :
    fromComplex z = WithLp.toLp 2 ![z.re, z.im] := by rfl

@[simp]
theorem fromComplex_ofLp_zero (z : ℂ) : (fromComplex z).ofLp 0 = z.re := by rfl

@[simp]
theorem fromComplex_ofLp_one (z : ℂ) : (fromComplex z).ofLp 1 = z.im := by rfl

@[simp]
theorem toComplex_fromComplex (z : ℂ) : toComplex (fromComplex z) = z := by
  apply Complex.ext <;> rfl

@[simp]
theorem fromComplex_toComplex (x : EuclideanSpace ℝ (Fin 2)) : fromComplex (toComplex x) = x := by
  ext i; fin_cases i <;> rfl

/-- Coordinate expansion of the inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Coordinate expansion of the squared norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo]
  ring

/-- `toComplex` preserves the Euclidean norm. -/
@[simp]
theorem norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ := by
  have hsq : ‖toComplex x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, norm_sq_finTwo]
    simp [sq]
  nlinarith [norm_nonneg (toComplex x), norm_nonneg x]

/-- `toComplex` is additive. -/
@[simp]
theorem toComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x + y) = toComplex x + toComplex y := by
  apply Complex.ext <;> simp [toComplex]

/-- `toComplex` commutes with real scalar multiplication. -/
@[simp]
theorem toComplex_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (r • x) = (r : ℂ) * toComplex x := by
  apply Complex.ext <;> simp [toComplex]

/-- `toComplex` is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x.ofLp 0 : ℝ) : ℂ) + ((x.ofLp 1 : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  convert hc using 1
  funext x
  apply Complex.ext <;> simp [toComplex]

/-- `toComplex` as a continuous `ℝ`-linear equivalence. -/
def toComplexCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ where
  toFun := toComplex
  invFun := fromComplex
  left_inv := fromComplex_toComplex
  right_inv := toComplex_fromComplex
  map_add' := toComplex_add
  map_smul' := fun r x ↦ by simp [Complex.real_smul]
  continuous_toFun := continuous_toComplex
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im

@[simp]
theorem toComplexCLE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexCLE x = toComplex x := by rfl

@[simp]
theorem toComplexCLE_symm_apply (z : ℂ) :
    toComplexCLE.symm z = fromComplex z := by rfl

/-! ### Directional Width and Constant Width -/

/-- The directional width `a(φ) = h(φ) + h(φ + π)` of a `SupportConvexCurve` in direction `φ`. -/
def width (γ : SupportConvexCurve) (φ : ℝ) : ℝ :=
  γ.h φ + γ.h (φ + Real.pi)

/-- Definitional unfolding of `width`. -/
theorem width_def (γ : SupportConvexCurve) :
    width γ = fun φ ↦ γ.h φ + γ.h (φ + Real.pi) := by rfl

/-- Evaluation formula for `width`. -/
@[simp]
theorem width_apply (γ : SupportConvexCurve) (φ : ℝ) :
    width γ φ = γ.h φ + γ.h (φ + Real.pi) := by rfl

/-- A `SupportConvexCurve` has constant width `a` if `width γ φ = a` for every direction `φ`. -/
def HasConstantWidth (γ : SupportConvexCurve) (a : ℝ) : Prop :=
  ∀ φ : ℝ, width γ φ = a

/-- Definitional unfolding of `HasConstantWidth`. -/
theorem hasConstantWidth_def (γ : SupportConvexCurve) (a : ℝ) :
    HasConstantWidth γ a = ∀ φ : ℝ, width γ φ = a := by rfl

/-- Characterization of `HasConstantWidth`. -/
@[simp]
theorem hasConstantWidth_iff {γ : SupportConvexCurve} {a : ℝ} :
    HasConstantWidth γ a ↔ ∀ φ : ℝ, width γ φ = a := by rfl

/-- The width function is `π`-periodic. -/
theorem width_periodic_pi (γ : SupportConvexCurve) : Function.Periodic (width γ) Real.pi := by
  intro φ
  simp only [width_apply, add_assoc]
  have h2 : φ + (Real.pi + Real.pi) = φ + 2 * Real.pi := by ring
  rw [h2, γ.periodic_h φ, add_comm]

/-- The width function is `2π`-periodic. -/
theorem width_periodic_two_pi (γ : SupportConvexCurve) :
    Function.Periodic (width γ) (2 * Real.pi) := by
  intro φ
  simp only [width_apply]
  rw [γ.periodic_h φ, show φ + 2 * Real.pi + Real.pi = (φ + Real.pi) + 2 * Real.pi by ring,
    γ.periodic_h (φ + Real.pi)]

/-- The width function is `C²`. -/
theorem contDiff_width (γ : SupportConvexCurve) : ContDiff ℝ 2 (width γ) :=
  γ.contDiff_h.add (γ.contDiff_h.comp (contDiff_id.add contDiff_const))

/-- The width function is continuous. -/
theorem continuous_width (γ : SupportConvexCurve) : Continuous (width γ) :=
  (contDiff_width γ).continuous

/-- The derivative of `width γ` is `h'(φ) + h'(φ + π)`. -/
theorem deriv_width (γ : SupportConvexCurve) (φ : ℝ) :
    deriv (width γ) φ = deriv γ.h φ + deriv γ.h (φ + Real.pi) := by
  have hd1 : DifferentiableAt ℝ γ.h φ :=
    (γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero φ
  have hd2 : DifferentiableAt ℝ γ.h (φ + Real.pi) :=
    (γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero _
  have h2 : HasDerivAt (fun ψ ↦ γ.h (ψ + Real.pi)) (deriv γ.h (φ + Real.pi)) φ := by
    have hcomp := hd2.hasDerivAt.comp φ ((hasDerivAt_id φ).add_const Real.pi)
    rw [mul_one] at hcomp
    exact hcomp
  exact (hd1.hasDerivAt.add h2).deriv

/-- The derivative of `width γ` is continuous. -/
theorem continuous_deriv_width (γ : SupportConvexCurve) : Continuous (deriv (width γ)) := by
  have h : deriv (width γ) = fun φ ↦ deriv γ.h φ + deriv γ.h (φ + Real.pi) :=
    funext (deriv_width γ)
  rw [h]
  exact γ.continuous_deriv_h.add (γ.continuous_deriv_h.comp (continuous_id.add continuous_const))

/-- The directional width is strictly positive in every direction. -/
theorem width_pos (γ : SupportConvexCurve) (φ : ℝ) : 0 < width γ φ := by
  have hne : ¬ ∃ k : ℤ, φ + Real.pi = φ + (k : ℝ) * (2 * Real.pi) := by
    rintro ⟨k, hk⟩
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : (1 : ℝ) = 2 * (k : ℝ) := by
      have : Real.pi = (2 * (k : ℝ)) * Real.pi := by linarith
      exact mul_right_cancel₀ hpi.ne' (by linarith)
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  have hlt := γ.inner_point_unitOuterNormal_lt hne
  have h1 : ⟪γ.point (φ + Real.pi), unitOuterNormal (φ + Real.pi)⟫ = γ.h (φ + Real.pi) := by
    rw [γ.inner_point_unitOuterNormal, sub_self, Real.cos_zero, Real.sin_zero]
    ring
  have hneg : unitOuterNormal (φ + Real.pi) = -unitOuterNormal φ := by
    ext i; fin_cases i <;> simp [unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi]
  rw [hneg, inner_neg_right] at h1
  simp only [width_apply]
  linarith

/-- Integrating the directional width over `[0, 2π]` yields `2 L`. -/
theorem integral_width (γ : SupportConvexCurve) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ = 2 * γ.perimeter := by
  have h1 : IntervalIntegrable γ.h volume 0 (2 * Real.pi) :=
    γ.continuous_h.intervalIntegrable 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun φ ↦ γ.h (φ + Real.pi)) volume 0 (2 * Real.pi) :=
    (γ.continuous_h.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (2 * Real.pi)
  rw [width_def, intervalIntegral.integral_add h1 h2]
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h (φ + Real.pi) = γ.perimeter := by
    rw [intervalIntegral.integral_comp_add_right γ.h Real.pi, zero_add]
    have hper := γ.periodic_h.intervalIntegral_add_eq Real.pi 0
    rw [zero_add, add_comm Real.pi (2 * Real.pi)] at hper
    rw [hper, γ.perimeter_def]
  rw [← γ.perimeter_def, hshift]
  ring

/-- For a curve of constant width `a`, `a > 0`. -/
theorem HasConstantWidth.pos {γ : SupportConvexCurve} {a : ℝ} (hw : HasConstantWidth γ a) :
    0 < a := by
  rw [← hw 0]
  exact width_pos γ 0

/-- Barbier's theorem: a curve of constant width `a` has perimeter `π * a`. -/
theorem HasConstantWidth.perimeter_eq {γ : SupportConvexCurve} {a : ℝ}
    (hw : HasConstantWidth γ a) : γ.perimeter = Real.pi * a := by
  have h := integral_width γ
  have hfun : width γ = fun _ ↦ a := funext hw
  have hconst : ∫ φ in (0 : ℝ)..(2 * Real.pi), width γ φ = 2 * Real.pi * a := by
    rw [hfun, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  linarith

/-! ### Translation of Support-Parametrized Curves -/

private theorem deriv_inner_unitOuterNormal (c : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    HasDerivAt (fun φ ↦ ⟪c, unitOuterNormal φ⟫) ⟪c, unitTangent ψ⟫ ψ := by
  have heq : (fun φ ↦ ⟪c, unitOuterNormal φ⟫) =
      fun φ ↦ c.ofLp 0 * Real.cos φ + c.ofLp 1 * Real.sin φ := by
    ext φ; rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
  rw [heq, inner_finTwo, unitTangent_ofLp_zero, unitTangent_ofLp_one]
  have h1 := (Real.hasDerivAt_cos ψ).const_mul (c.ofLp 0)
  have h2 := (Real.hasDerivAt_sin ψ).const_mul (c.ofLp 1)
  convert h1.add h2 using 1

private theorem deriv_inner_unitTangent (c : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    HasDerivAt (fun φ ↦ ⟪c, unitTangent φ⟫) (-⟪c, unitOuterNormal ψ⟫) ψ := by
  have heq : (fun φ ↦ ⟪c, unitTangent φ⟫) =
      fun φ ↦ c.ofLp 0 * (-Real.sin φ) + c.ofLp 1 * Real.cos φ := by
    ext φ; rw [inner_finTwo, unitTangent_ofLp_zero, unitTangent_ofLp_one]
  rw [heq, inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
  have h1 := ((Real.hasDerivAt_sin ψ).neg).const_mul (c.ofLp 0)
  have h2 := (Real.hasDerivAt_cos ψ).const_mul (c.ofLp 1)
  convert h1.add h2 using 1
  ring

/-- Translate a `SupportConvexCurve` by a vector `c ∈ ℝ²`, shifting `h(ψ) ↦ h(ψ) + ⟪c, u(ψ)⟫`. -/
def translate (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) : SupportConvexCurve where
  h := fun ψ ↦ γ.h ψ + ⟪c, unitOuterNormal ψ⟫
  contDiff_h := by
    have heq : (fun ψ ↦ γ.h ψ + ⟪c, unitOuterNormal ψ⟫) =
        fun ψ ↦ γ.h ψ + (c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ) := by
      ext ψ; rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
    rw [heq]
    exact γ.contDiff_h.add
      ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin))
  periodic_h := fun ψ ↦ by
    dsimp only
    have hu : unitOuterNormal (ψ + 2 * Real.pi) = unitOuterNormal ψ := by
      ext i; fin_cases i <;> simp [unitOuterNormal_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [γ.periodic_h ψ, hu]
  radiusOfCurvature_pos := fun ψ ↦ by
    have hd1 : deriv (fun φ ↦ γ.h φ + ⟪c, unitOuterNormal φ⟫) =
        fun φ ↦ deriv γ.h φ + ⟪c, unitTangent φ⟫ := by
      ext φ
      have hdh : HasDerivAt γ.h (deriv γ.h φ) φ :=
        ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
          one_ne_zero φ).hasDerivAt
      exact (hdh.add (deriv_inner_unitOuterNormal c φ)).deriv
    rw [hd1]
    have hd2 : deriv (fun φ ↦ deriv γ.h φ + ⟪c, unitTangent φ⟫) ψ =
        deriv (deriv γ.h) ψ - ⟪c, unitOuterNormal ψ⟫ := by
      have hdh2 : HasDerivAt (deriv γ.h) (deriv (deriv γ.h) ψ) ψ :=
        (((contDiff_succ_iff_deriv.mp γ.contDiff_h).2.2).differentiable
          one_ne_zero ψ).hasDerivAt
      have hsum : HasDerivAt (fun φ ↦ deriv γ.h φ + ⟪c, unitTangent φ⟫)
          (deriv (deriv γ.h) ψ + -⟪c, unitOuterNormal ψ⟫) ψ :=
        hdh2.add (deriv_inner_unitTangent c ψ)
      rw [hsum.deriv, sub_eq_add_neg]
    rw [hd2]
    linarith [γ.radiusOfCurvature_pos ψ]

@[simp]
theorem translate_h (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    (translate γ c).h ψ = γ.h ψ + ⟪c, unitOuterNormal ψ⟫ := by rfl

theorem deriv_translate_h (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    deriv (translate γ c).h ψ = deriv γ.h ψ + ⟪c, unitTangent ψ⟫ := by
  have hdh : HasDerivAt γ.h (deriv γ.h ψ) ψ :=
    ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
      one_ne_zero ψ).hasDerivAt
  have hsum : HasDerivAt (fun φ ↦ γ.h φ + ⟪c, unitOuterNormal φ⟫)
      (deriv γ.h ψ + ⟪c, unitTangent ψ⟫) ψ :=
    hdh.add (deriv_inner_unitOuterNormal c ψ)
  exact hsum.deriv

theorem translate_width (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) (φ : ℝ) :
    width (translate γ c) φ = width γ φ := by
  have hneg : unitOuterNormal (φ + Real.pi) = -unitOuterNormal φ := by
    ext i; fin_cases i <;> simp [unitOuterNormal_def, Real.cos_add_pi, Real.sin_add_pi]
  simp only [width_apply, translate_h, hneg, inner_neg_right]
  ring

theorem translate_hasConstantWidth_iff (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2))
    (a : ℝ) : HasConstantWidth (translate γ c) a ↔ HasConstantWidth γ a := by
  simp only [hasConstantWidth_iff, translate_width]

theorem translate_point (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    (translate γ c).point ψ = γ.point ψ + c := by
  rw [SupportConvexCurve.point_apply, SupportConvexCurve.point_apply, translate_h,
    deriv_translate_h]
  ext i
  fin_cases i
  · simp [inner_finTwo, unitOuterNormal_def, unitTangent_def]
    linear_combination c.ofLp 0 * Real.cos_sq_add_sin_sq ψ
  · simp [inner_finTwo, unitOuterNormal_def, unitTangent_def]
    linear_combination c.ofLp 1 * Real.cos_sq_add_sin_sq ψ

theorem mem_translate_body_iff (γ : SupportConvexCurve) (c x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (translate γ c).body ↔ x - c ∈ γ.body := by
  simp only [SupportConvexCurve.mem_body, translate_h, inner_sub_left]
  constructor <;> intro h ψ <;> linarith [h ψ]

theorem translate_isCircle_iff (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) :
    (translate γ c).IsCircle ↔ γ.IsCircle := by
  simp only [SupportConvexCurve.isCircle_iff, translate_point, Metric.mem_sphere]
  constructor
  · rintro ⟨c₀, r, hr, h⟩
    refine ⟨c₀ - c, r, hr, fun ψ ↦ ?_⟩
    have h1 := h ψ
    rw [dist_eq_norm] at h1 ⊢
    rwa [show γ.point ψ - (c₀ - c) = γ.point ψ + c - c₀ by abel]
  · rintro ⟨c₀, r, hr, h⟩
    refine ⟨c₀ + c, r, hr, fun ψ ↦ ?_⟩
    have h1 := h ψ
    rw [dist_eq_norm] at h1 ⊢
    rwa [show γ.point ψ + c - (c₀ + c) = γ.point ψ - c₀ by abel]

@[simp]
theorem translate_perimeter (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) :
    (translate γ c).perimeter = γ.perimeter := by
  rw [SupportConvexCurve.perimeter_def, SupportConvexCurve.perimeter_def]
  have hrew : (translate γ c).h =
      fun ψ ↦ γ.h ψ + (c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ) := by
    ext ψ; rw [translate_h, inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
  have htrig_int : IntervalIntegrable
      (fun ψ ↦ c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ) volume 0 (2 * Real.pi) :=
    ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)).intervalIntegrable 0 (2 * Real.pi)
  rw [hrew, intervalIntegral.integral_add (γ.continuous_h.intervalIntegrable 0 (2 * Real.pi))
    htrig_int]
  have htrig : ∫ ψ in (0 : ℝ)..(2 * Real.pi), (c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ) =
      0 := by
    have hc : IntervalIntegrable (fun ψ ↦ c.ofLp 0 * Real.cos ψ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
    have hs : IntervalIntegrable (fun ψ ↦ c.ofLp 1 * Real.sin ψ) volume 0 (2 * Real.pi) :=
      (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hc hs,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp
  rw [htrig, add_zero]

@[simp]
theorem translate_area (γ : SupportConvexCurve) (c : EuclideanSpace ℝ (Fin 2)) :
    (translate γ c).area = γ.area := by
  rw [SupportConvexCurve.area_def, SupportConvexCurve.area_def]
  congr 1
  have hrew : (fun ψ ↦ (translate γ c).h ψ ^ 2 - deriv (translate γ c).h ψ ^ 2) =
      fun ψ ↦ (γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) +
        (2 * (γ.h ψ * ⟪c, unitOuterNormal ψ⟫ - deriv γ.h ψ * ⟪c, unitTangent ψ⟫) +
        (⟪c, unitOuterNormal ψ⟫ ^ 2 - ⟪c, unitTangent ψ⟫ ^ 2)) := by
    ext ψ; rw [translate_h, deriv_translate_h]; ring
  rw [hrew]
  have hcont_u : Continuous fun ψ ↦ ⟪c, unitOuterNormal ψ⟫ := by
    have : (fun ψ ↦ ⟪c, unitOuterNormal ψ⟫) =
        fun ψ ↦ c.ofLp 0 * Real.cos ψ + c.ofLp 1 * Real.sin ψ := by
      ext ψ; rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
    rw [this]; fun_prop
  have hcont_t : Continuous fun ψ ↦ ⟪c, unitTangent ψ⟫ := by
    have : (fun ψ ↦ ⟪c, unitTangent ψ⟫) =
        fun ψ ↦ c.ofLp 0 * (-Real.sin ψ) + c.ofLp 1 * Real.cos ψ := by
      ext ψ; rw [inner_finTwo, unitTangent_ofLp_zero, unitTangent_ofLp_one]
    rw [this]; fun_prop
  have hi1 : IntervalIntegrable (fun ψ ↦ γ.h ψ ^ 2 - deriv γ.h ψ ^ 2) volume 0 (2 * Real.pi) :=
    ((γ.continuous_h.pow 2).sub (γ.continuous_deriv_h.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hi2 : IntervalIntegrable
      (fun ψ ↦ 2 * (γ.h ψ * ⟪c, unitOuterNormal ψ⟫ - deriv γ.h ψ * ⟪c, unitTangent ψ⟫))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul ((γ.continuous_h.mul hcont_u).sub
      (γ.continuous_deriv_h.mul hcont_t))).intervalIntegrable 0 (2 * Real.pi)
  have hi3 : IntervalIntegrable
      (fun ψ ↦ ⟪c, unitOuterNormal ψ⟫ ^ 2 - ⟪c, unitTangent ψ⟫ ^ 2) volume 0 (2 * Real.pi) :=
    ((hcont_u.pow 2).sub (hcont_t.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add hi1 (hi2.add hi3), intervalIntegral.integral_add hi2 hi3]
  have hzero2 : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      2 * (γ.h ψ * ⟪c, unitOuterNormal ψ⟫ - deriv γ.h ψ * ⟪c, unitTangent ψ⟫) = 0 := by
    have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun φ ↦ -(2 * (γ.h φ * ⟪c, unitTangent φ⟫)))
          (2 * (γ.h ψ * ⟪c, unitOuterNormal ψ⟫ - deriv γ.h ψ * ⟪c, unitTangent ψ⟫)) ψ := by
      intro ψ _
      have hdh : HasDerivAt γ.h (deriv γ.h ψ) ψ :=
        ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
          one_ne_zero ψ).hasDerivAt
      convert ((hdh.mul (deriv_inner_unitTangent c ψ)).const_mul 2).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi2]
    have ht : unitTangent (2 * Real.pi) = unitTangent 0 := by
      ext i; fin_cases i <;> simp [unitTangent_def]
    have hh : γ.h (2 * Real.pi) = γ.h 0 := by simpa using γ.periodic_h 0
    rw [hh, ht, sub_self]
  have hzero3 : ∫ ψ in (0 : ℝ)..(2 * Real.pi),
      (⟪c, unitOuterNormal ψ⟫ ^ 2 - ⟪c, unitTangent ψ⟫ ^ 2) = 0 := by
    have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun φ ↦ -(⟪c, unitOuterNormal φ⟫ * ⟪c, unitTangent φ⟫))
          (⟪c, unitOuterNormal ψ⟫ ^ 2 - ⟪c, unitTangent ψ⟫ ^ 2) ψ := by
      intro ψ _
      convert ((deriv_inner_unitOuterNormal c ψ).mul (deriv_inner_unitTangent c ψ)).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi3]
    have hu : unitOuterNormal (2 * Real.pi) = unitOuterNormal 0 := by
      ext i; fin_cases i <;> simp [unitOuterNormal_def]
    have ht : unitTangent (2 * Real.pi) = unitTangent 0 := by
      ext i; fin_cases i <;> simp [unitTangent_def]
    rw [hu, ht, sub_self]
  rw [hzero2, hzero3, add_zero, add_zero]

/-! ### Visual Angle, Isoptic Curves, and Circle Parametrizations -/

/-- The geometric visual angle `w(P)` of the convex body `γ.body` from a point `P ∈ ℝ²`,
defined as the supremum of the unoriented angle `∠((x - P), (y - P))` over `x, y ∈ γ.body`. -/
def visualAngle (γ : SupportConvexCurve) (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {θ : ℝ | ∃ x ∈ γ.body, ∃ y ∈ γ.body, θ = InnerProductGeometry.angle (x - P) (y - P)}

/-- Definitional unfolding of `visualAngle`. -/
theorem visualAngle_def (γ : SupportConvexCurve) (P : EuclideanSpace ℝ (Fin 2)) :
    visualAngle γ P =
      sSup {θ : ℝ | ∃ x ∈ γ.body, ∃ y ∈ γ.body, θ = InnerProductGeometry.angle (x - P) (y - P)} :=
  by rfl

/-- Parametrization `(X(φ, α), Y(φ, α))` of the `α`-isoptic curve `C_α` (Section 4, lines
458–459): the intersection of the supporting lines with outer normals `φ` and `φ + π - α`. -/
def isotopicPoint (γ : SupportConvexCurve) (φ α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.sin α)⁻¹ * (γ.h φ * Real.sin (φ - α) + γ.h (φ + Real.pi - α) * Real.sin φ),
       (Real.sin α)⁻¹ * (γ.h φ * Real.cos (φ - α) + γ.h (φ + Real.pi - α) * Real.cos φ)]

/-- Definitional unfolding of `isotopicPoint`. -/
theorem isotopicPoint_def (γ : SupportConvexCurve) (φ α : ℝ) :
    isotopicPoint γ φ α =
      WithLp.toLp 2
        ![-(Real.sin α)⁻¹ * (γ.h φ * Real.sin (φ - α) + γ.h (φ + Real.pi - α) * Real.sin φ),
           (Real.sin α)⁻¹ * (γ.h φ * Real.cos (φ - α) + γ.h (φ + Real.pi - α) * Real.cos φ)] :=
  by rfl

@[simp]
theorem isotopicPoint_ofLp_zero (γ : SupportConvexCurve) (φ α : ℝ) :
    (isotopicPoint γ φ α).ofLp 0 =
      -(Real.sin α)⁻¹ * (γ.h φ * Real.sin (φ - α) + γ.h (φ + Real.pi - α) * Real.sin φ) := by rfl

@[simp]
theorem isotopicPoint_ofLp_one (γ : SupportConvexCurve) (φ α : ℝ) :
    (isotopicPoint γ φ α).ofLp 1 =
      (Real.sin α)⁻¹ * (γ.h φ * Real.cos (φ - α) + γ.h (φ + Real.pi - α) * Real.cos φ) := by rfl

/-- Complex representation of `isotopicPoint`:
`toComplex (isotopicPoint γ φ α) = (i / sin α) (h(φ) e^{i(φ - α)} + h(φ + π - α) e^{iφ})`. -/
theorem toComplex_isotopicPoint (γ : SupportConvexCurve) (φ α : ℝ) :
    toComplex (isotopicPoint γ φ α) =
      (Complex.I / (Real.sin α : ℂ)) *
        ((γ.h φ : ℂ) * Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) +
         (γ.h (φ + Real.pi - α) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  have hdiv : Complex.I / (Real.sin α : ℂ) = (((Real.sin α)⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_mul_inv, mul_comm, Complex.ofReal_inv]
  have he1 : Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) =
      (Real.cos (φ - α) : ℂ) + (Real.sin (φ - α) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hdiv, he1, he2]
  apply Complex.ext
  · simp only [toComplex_re, isotopicPoint_ofLp_zero, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · simp only [toComplex_im, isotopicPoint_ofLp_one, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- The `α`-isotopic set `C_α = {P ∉ K : w(P) = α}` of points seeing `γ.body` under angle `α`. -/
def isotopicSet (γ : SupportConvexCurve) (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | P ∉ γ.body ∧ visualAngle γ P = α}

/-- Definitional unfolding of `isotopicSet`. -/
theorem isotopicSet_def (γ : SupportConvexCurve) (α : ℝ) :
    isotopicSet γ α = {P | P ∉ γ.body ∧ visualAngle γ P = α} := by rfl

@[simp]
theorem mem_isotopicSet {γ : SupportConvexCurve} {α : ℝ} {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ isotopicSet γ α ↔ P ∉ γ.body ∧ visualAngle γ P = α := by rfl

/-- Arc length `L(α) = ∫₀²π ‖∂_φ P(φ, α)‖ dφ` of the `α`-isoptic curve `C_α`. -/
def isotopicLength (γ : SupportConvexCurve) (α : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun ψ ↦ isotopicPoint γ ψ α) φ‖

/-- Definitional unfolding of `isotopicLength`. -/
theorem isotopicLength_def (γ : SupportConvexCurve) (α : ℝ) :
    isotopicLength γ α =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun ψ ↦ isotopicPoint γ ψ α) φ‖ := by rfl

/-- Area `F(α)` enclosed by the `α`-isoptic curve `C_α` via Green's signed-area integral. -/
def isotopicArea (γ : SupportConvexCurve) (α : ℝ) : ℝ :=
  TauCeti.signedArea (fun φ ↦ toComplex (isotopicPoint γ φ α)) 0 (2 * Real.pi)

/-- Definitional unfolding of `isotopicArea`. -/
theorem isotopicArea_def (γ : SupportConvexCurve) (α : ℝ) :
    isotopicArea γ α =
      TauCeti.signedArea (fun φ ↦ toComplex (isotopicPoint γ φ α)) 0 (2 * Real.pi) := by rfl

/-- Predicate that `γ` has an isotopic circle `C_α` of center `c` and radius `R > 0`. -/
def IsIsotopicCircle (γ : SupportConvexCurve) (α : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Prop :=
  0 < α ∧ α < Real.pi ∧ 0 < R ∧ isotopicSet γ α = Metric.sphere c R

/-- Definitional unfolding of `IsIsotopicCircle`. -/
theorem isIsotopicCircle_def (γ : SupportConvexCurve) (α : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (R : ℝ) :
    IsIsotopicCircle γ α c R =
      (0 < α ∧ α < Real.pi ∧ 0 < R ∧ isotopicSet γ α = Metric.sphere c R) := by rfl

@[simp]
theorem isIsotopicCircle_iff {γ : SupportConvexCurve} {α : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
    {R : ℝ} :
    IsIsotopicCircle γ α c R ↔
      0 < α ∧ α < Real.pi ∧ 0 < R ∧ isotopicSet γ α = Metric.sphere c R := by rfl

/-- The point `P(R, φ)` on the circle `C_R` of radius `R` centered at the origin, obtained by
intersecting `C_R` with the forward supporting half-line of direction `φ + π/2` (Section 3). -/
def supportParamPoint (γ : SupportConvexCurve) (R φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ.h φ • unitOuterNormal φ + Real.sqrt (R ^ 2 - γ.h φ ^ 2) • unitTangent φ

/-- Definitional unfolding of `supportParamPoint`. -/
theorem supportParamPoint_def (γ : SupportConvexCurve) (R φ : ℝ) :
    supportParamPoint γ R φ =
      γ.h φ • unitOuterNormal φ + Real.sqrt (R ^ 2 - γ.h φ ^ 2) • unitTangent φ := by rfl

/-- The visual angle `w(R, φ)` of `γ.body` from the point `P(R, φ)` (Section 3). -/
def supportVisualAngle (γ : SupportConvexCurve) (R φ : ℝ) : ℝ :=
  visualAngle γ (supportParamPoint γ R φ)

/-- Definitional unfolding of `supportVisualAngle`. -/
theorem supportVisualAngle_def (γ : SupportConvexCurve) (R φ : ℝ) :
    supportVisualAngle γ R φ = visualAngle γ (supportParamPoint γ R φ) := by rfl

/-- The point of polar coordinates `(R, θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarPoint (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  R • unitOuterNormal θ

/-- Definitional unfolding of `polarPoint`. -/
theorem polarPoint_def (R θ : ℝ) :
    polarPoint R θ = R • unitOuterNormal θ := by rfl

/-- The visual angle `w(R, θ)` of `γ.body` from the point of polar coordinates `(R, θ)`. -/
def polarVisualAngle (γ : SupportConvexCurve) (R θ : ℝ) : ℝ :=
  visualAngle γ (polarPoint R θ)

/-- Definitional unfolding of `polarVisualAngle`. -/
theorem polarVisualAngle_def (γ : SupportConvexCurve) (R θ : ℝ) :
    polarVisualAngle γ R θ = visualAngle γ (polarPoint R θ) := by rfl

/-! ### Real Fourier Coefficients and Hurwitz Functions -/

/-- The `k`-th cosine Fourier coefficient `a_k = (1/π) ∫₀²π h(φ) cos(kφ) dφ` of `γ.h`. -/
def realFourierCosCoeff (γ : SupportConvexCurve) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * Real.cos ((k : ℝ) * φ)

/-- Definitional unfolding of `realFourierCosCoeff`. -/
theorem realFourierCosCoeff_def (γ : SupportConvexCurve) (k : ℕ) :
    realFourierCosCoeff γ k =
      (1 / Real.pi) * ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * Real.cos ((k : ℝ) * φ) := by rfl

/-- The `k`-th sine Fourier coefficient `b_k = (1/π) ∫₀²π h(φ) sin(kφ) dφ` of `γ.h`. -/
def realFourierSinCoeff (γ : SupportConvexCurve) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * Real.sin ((k : ℝ) * φ)

/-- Definitional unfolding of `realFourierSinCoeff`. -/
theorem realFourierSinCoeff_def (γ : SupportConvexCurve) (k : ℕ) :
    realFourierSinCoeff γ k =
      (1 / Real.pi) * ∫ φ in (0 : ℝ)..(2 * Real.pi), γ.h φ * Real.sin ((k : ℝ) * φ) := by rfl

/-- Squared `k`-th Fourier amplitude `c_k² = a_k² + b_k²` of `γ.h`. -/
def fourierAmpSq (γ : SupportConvexCurve) (k : ℕ) : ℝ :=
  realFourierCosCoeff γ k ^ 2 + realFourierSinCoeff γ k ^ 2

/-- Definitional unfolding of `fourierAmpSq`. -/
theorem fourierAmpSq_def (γ : SupportConvexCurve) (k : ℕ) :
    fourierAmpSq γ k = realFourierCosCoeff γ k ^ 2 + realFourierSinCoeff γ k ^ 2 := by rfl

@[simp]
theorem fourierAmpSq_nonneg (γ : SupportConvexCurve) (k : ℕ) :
    0 ≤ fourierAmpSq γ k := by
  rw [fourierAmpSq_def]
  positivity

/-- Hurwitz's function `g_k(α) = 1 + ((-1)^k / 2) ((k + 1) cos((k - 1)α) - (k - 1) cos((k + 1)α))`
appearing in the isoptic area formula (Section 5.2, line 752). -/
def hurwitzG (k : ℕ) (α : ℝ) : ℝ :=
  1 + ((-1 : ℝ) ^ k / 2) *
    (((k : ℝ) + 1) * Real.cos (((k : ℝ) - 1) * α) -
     ((k : ℝ) - 1) * Real.cos (((k : ℝ) + 1) * α))

/-- Definitional unfolding of `hurwitzG`. -/
theorem hurwitzG_def (k : ℕ) (α : ℝ) :
    hurwitzG k α =
      1 + ((-1 : ℝ) ^ k / 2) *
        (((k : ℝ) + 1) * Real.cos (((k : ℝ) - 1) * α) -
         ((k : ℝ) - 1) * Real.cos (((k : ℝ) + 1) * α)) := by rfl

/-! ### Boundedness of `SupportConvexCurve` -/

/-- Squared Euclidean norm of a boundary point `γ.point ψ` equals `h(ψ)² + h'(ψ)²`. -/
theorem norm_point_sq (γ : SupportConvexCurve) (ψ : ℝ) :
    ‖γ.point ψ‖ ^ 2 = γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 := by
  rw [SupportConvexCurve.point_apply, norm_sq_finTwo]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitOuterNormal_ofLp_zero,
    unitOuterNormal_ofLp_one, unitTangent_ofLp_zero, unitTangent_ofLp_one]
  have hcs := Real.cos_sq_add_sin_sq ψ
  nlinarith

/-- Every `SupportConvexCurve` has `body` contained in a closed ball of radius `R₀ > 0`. -/
theorem exists_body_subset_ball (γ : SupportConvexCurve) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ (∀ ψ : ℝ, γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 < R₀ ^ 2) ∧
      γ.body ⊆ Metric.ball 0 R₀ := by
  have hcont : Continuous fun ψ ↦ |γ.h ψ| + |deriv γ.h ψ| :=
    γ.continuous_h.abs.add γ.continuous_deriv_h.abs
  obtain ⟨ψ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hcont.continuousOn
  set M : ℝ := |γ.h ψ₀| + |deriv γ.h ψ₀|
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M + 1, by positivity, ?_, ?_⟩
  · intro ψ
    let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
    set s : ℝ := ψ - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs : s ∈ Set.Icc 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (ψ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (ψ / (2 * Real.pi)))
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hψ : ψ = s + (k : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
    have hh : γ.h ψ = γ.h s := by rw [hψ]; exact γ.periodic_h.int_mul k s
    have hdh : deriv γ.h ψ = deriv γ.h s := by rw [hψ]; exact γ.periodic_deriv_h.int_mul k s
    have hle : |γ.h ψ| + |deriv γ.h ψ| ≤ M := by
      rw [hh, hdh]; exact hmax hs
    have hsq1 : γ.h ψ ^ 2 + deriv γ.h ψ ^ 2 ≤ (|γ.h ψ| + |deriv γ.h ψ|) ^ 2 := by
      nlinarith [sq_abs (γ.h ψ), sq_abs (deriv γ.h ψ), abs_nonneg (γ.h ψ),
        abs_nonneg (deriv γ.h ψ)]
    have hsq2 : (|γ.h ψ| + |deriv γ.h ψ|) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    nlinarith
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    · let z : ℂ := toComplex x
      have hz_norm : ‖z‖ = ‖x‖ := norm_toComplex x
      have hz_ne : z ≠ 0 := fun h0 ↦ hx0 (norm_eq_zero.mp (by rw [← hz_norm, h0, norm_zero]))
      have hinner : ⟪x, unitOuterNormal (Complex.arg z)⟫ = ‖x‖ := by
        rw [inner_finTwo, unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one,
          Complex.cos_arg hz_ne, Complex.sin_arg, hz_norm]
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = ‖x‖ ^ 2 := (norm_sq_finTwo x).symm
        dsimp only [z, toComplex]
        field_simp [hx_pos.ne']
        nlinarith
      have hle : ‖x‖ ≤ γ.h (Complex.arg z) := hinner ▸ (SupportConvexCurve.mem_body.mp hx _)
      let φ := Complex.arg z
      let k : ℤ := ⌊φ / (2 * Real.pi)⌋
      set s : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hs : s ∈ Set.Icc 0 (2 * Real.pi) := by
        have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (φ / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (φ / (2 * Real.pi)))
        exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
      have hh : γ.h φ = γ.h s := by
        rw [show φ = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring]
        exact γ.periodic_h.int_mul k s
      have hmax' : |γ.h s| + |deriv γ.h s| ≤ M := hmax hs
      have hle2 : γ.h s ≤ M := by
        linarith [le_abs_self (γ.h s), abs_nonneg (deriv γ.h s)]
      linarith

end Papers.arxiv_2404_08349

end
