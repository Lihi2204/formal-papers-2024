/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.Compact

/-!
# Ellipsoidal Surface Calculus in `ℝ³`

Shared 2D Hausdorff (`μHE[2]`) surface calculus for ellipsoidal and spheroidal interfaces
`interfaceSurface a₁ φ₂ φ₃` in `EuclideanSpace ℝ (Fin 3)`:

* Unit sphere parameterization `unitSphereParam`, norm, injectivity, and cut-complement
  surjectivity.
* Ellipsoidal interface parameterization `ellipsoidSurfParam`, outward unit normal
  `ellipsoidOutwardNormal`, parallel cross product of tangent vectors, and `normDet` Jacobian.
* Change-of-variables surface integral `surfaceIntegral_ellipsoid` (plus `_uv` and
  `_of_continuousOn` corollaries), area formulas `isoAreaIntegral_eq` and
  `spheroidAreaIntegral_eq`.
* Normal velocity flux identity `ellipsoid_normal_dot_dxdJStar_integral` and inclusion pressure
  identity `pressure_eq_genqEq_of_powerBalance`.

## Source correspondence

Corresponds to `arXiv:2411.04948v1`:
* Section 3.5: Eqs. (35)–(37).
* Appendix A: Eq. (A.3) and outward unit normal Eq. (A.7).
* Appendix B: Eq. (B.3) and outward unit normal Eq. (B.7).
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology Interval

private def diagCLE (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ d j * x j
      invFun := fun y ↦ WithLp.toLp 2 fun j ↦ y j / d j
      left_inv := fun x ↦ by ext j; simp [mul_div_cancel_left₀ _ (hd j)]
      right_inv := fun y ↦ by ext j; simp [mul_div_cancel₀ _ (hd j)]
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm] }

private lemma diagCLE_apply (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : diagCLE d hd x j = d j * x j := rfl

private lemma diagCLE_symm_apply (d : Fin 3 → ℝ) (hd : ∀ j, d j ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) : (diagCLE d hd).symm y j = y j / d j := rfl

private lemma volume_preserving_e2 :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1))
      volume (volume.prod volume) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) = e by ext p <;> rfl]
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma e2_measurableEmbedding :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) = e by ext p <;> rfl]
  exact e.measurableEmbedding

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]

/-! ### 1. Unit Sphere Parameterization -/

/-- Standard spherical-coordinate parameterization `(u, v) ↦ (sin v cos u, sin v sin u, cos v)` of
the unit sphere in `ℝ³`. -/
def unitSphereParam (u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![sin v * cos u, sin v * sin u, cos v]

/-- Definitional unfolding of `unitSphereParam`. -/
theorem unitSphereParam_def (u v : ℝ) :
    unitSphereParam u v = WithLp.toLp 2 ![sin v * cos u, sin v * sin u, cos v] := by
  rfl

@[simp]
theorem unitSphereParam_zero (u v : ℝ) : unitSphereParam u v 0 = sin v * cos u := by rfl

@[simp]
theorem unitSphereParam_one (u v : ℝ) : unitSphereParam u v 1 = sin v * sin u := by rfl

@[simp]
theorem unitSphereParam_two (u v : ℝ) : unitSphereParam u v 2 = cos v := by rfl

/-- Every point `unitSphereParam u v` lies on the unit sphere `‖x‖ = 1`. -/
theorem norm_unitSphereParam (u v : ℝ) : ‖unitSphereParam u v‖ = 1 := by
  have hsq : ‖unitSphereParam u v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, unitSphereParam_zero, unitSphereParam_one, unitSphereParam_two]
    calc (sin v * cos u) ^ 2 + (sin v * sin u) ^ 2 + cos v ^ 2
        = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) + cos v ^ 2 := by ring
      _ = 1 := by rw [cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (unitSphereParam u v)]

/-- `unitSphereParam` is injective on the open coordinate rectangle `(0, 2π) × (0, π)`. -/
theorem unitSphereParam_injOn {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : u₁ ∈ Ioo 0 (2 * π)) (hv₁ : v₁ ∈ Ioo 0 π)
    (hu₂ : u₂ ∈ Ioo 0 (2 * π)) (hv₂ : v₂ ∈ Ioo 0 π)
    (h : unitSphereParam u₁ v₁ = unitSphereParam u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h2 : cos v₁ = cos v₂ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
  have hv : v₁ = v₂ := Real.injOn_cos (Ioo_subset_Icc_self hv₁) (Ioo_subset_Icc_self hv₂) h2
  subst hv
  have hsinv : 0 < sin v₁ := Real.sin_pos_of_pos_of_lt_pi hv₁.1 hv₁.2
  have hcos : cos u₁ = cos u₂ :=
    mul_left_cancel₀ hsinv.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h)
  have hsin : sin u₁ = sin u₂ :=
    mul_left_cancel₀ hsinv.ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h)
  rcases le_or_gt 0 (sin u₁) with hs | hs
  · have hle : ∀ {u : ℝ}, u ∈ Ioo 0 (2 * π) → 0 ≤ sin u → u ≤ π := by
      intro u hu hsu; by_contra hgt
      have hp : 0 < sin (u - π) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [lt_of_not_ge hgt]) (by linarith [hu.2])
      rw [Real.sin_sub_pi] at hp; linarith
    exact ⟨Real.injOn_cos ⟨hu₁.1.le, hle hu₁ hs⟩ ⟨hu₂.1.le, hle hu₂ (hsin ▸ hs)⟩ hcos, rfl⟩
  · have hgt : ∀ {u : ℝ}, u ∈ Ioo 0 (2 * π) → sin u < 0 → π < u := fun hu hsu ↦
      by_contra fun hle ↦
        hsu.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (le_of_not_gt hle))
    have hu₁' := hgt hu₁ hs; have hu₂' := hgt hu₂ (hsin ▸ hs)
    have hcos' : cos (2 * π - u₁) = cos (2 * π - u₂) := by simpa [Real.cos_two_pi_sub] using hcos
    have heq := Real.injOn_cos ⟨by linarith [hu₁.2], by linarith⟩
      ⟨by linarith [hu₂.2], by linarith⟩ hcos'
    exact ⟨by linarith, rfl⟩

/-- `unitSphereParam` surjects onto the unit sphere outside the prime meridian cut
`{y | y 1 = 0 ∧ 0 ≤ y 0}`. -/
theorem unitSphereParam_surj {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ = 1)
    (hcut : ¬ (y 1 = 0 ∧ 0 ≤ y 0)) :
    ∃ u ∈ Ioo 0 (2 * π), ∃ v ∈ Ioo 0 π, unitSphereParam u v = y := by
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h1 : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
  have hr2_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h01 : y 0 ^ 2 + y 1 ^ 2 = 0 := le_antisymm hle (by positivity)
    exact hcut ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 1)]⟩
  obtain ⟨hy2_gt, hy2_lt1⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (y 2)).mp (by linarith))
  let v := Real.arccos (y 2)
  have hv : v ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hy2_lt1, Real.arccos_lt_pi.mpr hy2_gt⟩
  have hcosv : cos v = y 2 := Real.cos_arccos hy2_gt.le hy2_lt1.le
  let r₂ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr hr2_pos
  have hsinv : sin v = r₂ := by dsimp [v, r₂]; rw [Real.sin_arccos]; congr 1; linarith
  let z : ℂ := ⟨y 0 / r₂, y 1 / r₂⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [z]
      calc y 0 / r₂ * (y 0 / r₂) + y 1 / r₂ * (y 1 / r₂)
          = (y 0 ^ 2 + y 1 ^ 2) / r₂ ^ 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt hr2_pos.le, div_self hr2_pos.ne']
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_norm
  have harg_ne : Complex.arg z ≠ 0 := by
    rw [ne_eq, Complex.arg_eq_zero_iff]; rintro ⟨hre, him⟩
    exact hcut ⟨(div_eq_zero_iff.mp him).resolve_right hr₂.ne',
      (div_nonneg_iff.mp hre).elim (·.1) (fun h ↦ absurd hr₂ h.2.not_gt)⟩
  let u := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * π
  have hu : u ∈ Ioo 0 (2 * π) := by
    have hmem := Complex.arg_mem_Ioc z; dsimp [u]; split_ifs with hpos
    · exact ⟨hpos, lt_of_le_of_lt hmem.2 (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne (not_lt.mp hpos) harg_ne]⟩
  have hcosu : cos u = y 0 / r₂ := by
    have h0 := Complex.cos_arg hz_ne; rw [hz_norm, div_one] at h0
    dsimp [u]; split_ifs; exacts [h0, by simpa [Real.cos_add_two_pi] using h0]
  have hsinu : sin u = y 1 / r₂ := by
    have h0 := Complex.sin_arg z; rw [hz_norm, div_one] at h0
    dsimp [u]; split_ifs; exacts [h0, by simpa [Real.sin_add_two_pi] using h0]
  refine ⟨u, hu, v, hv, ?_⟩; ext j
  fin_cases j
  · simp [hsinv, hcosu, mul_div_cancel₀ _ hr₂.ne']
  · simp [hsinv, hsinu, mul_div_cancel₀ _ hr₂.ne']
  · simp [hcosv]

/-! ### 2. Ellipsoid Parameterization, Normal, Cross Product & Area Element -/

/-- Ellipsoidal surface parameterization `p ↦ a₁ (sin(p₁) cos(p₀), φ₂ sin(p₁) sin(p₀),
φ₃ cos(p₁))` of `interfaceSurface a₁ φ₂ φ₃`. -/
def ellipsoidSurfParam (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a₁ * sin (p 1) * cos (p 0), a₁ * φ₂ * sin (p 1) * sin (p 0),
    a₁ * φ₃ * cos (p 1)]

/-- Definitional unfolding of `ellipsoidSurfParam`. -/
theorem ellipsoidSurfParam_def (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidSurfParam a₁ φ₂ φ₃ p =
      WithLp.toLp 2 ![a₁ * sin (p 1) * cos (p 0), a₁ * φ₂ * sin (p 1) * sin (p 0),
        a₁ * φ₃ * cos (p 1)] := by
  rfl

@[simp]
theorem ellipsoidSurfParam_zero (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidSurfParam a₁ φ₂ φ₃ p 0 = a₁ * sin (p 1) * cos (p 0) := by rfl

@[simp]
theorem ellipsoidSurfParam_one (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidSurfParam a₁ φ₂ φ₃ p 1 = a₁ * φ₂ * sin (p 1) * sin (p 0) := by rfl

@[simp]
theorem ellipsoidSurfParam_two (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidSurfParam a₁ φ₂ φ₃ p 2 = a₁ * φ₃ * cos (p 1) := by rfl

/-- Outward unit normal `n` to the ellipsoidal interface with aspect ratios `(1, φ₂, φ₃)` at
angles `(u, v)` (Eqs. (A.7) and (B.7)). -/
def ellipsoidOutwardNormal (φ₂ φ₃ u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2)
  WithLp.toLp 2 ![sin v * cos u / s, sin v * sin u / (φ₂ * s), cos v / (φ₃ * s)]

/-- Definitional unfolding of `ellipsoidOutwardNormal`. -/
theorem ellipsoidOutwardNormal_def (φ₂ φ₃ u v : ℝ) :
    ellipsoidOutwardNormal φ₂ φ₃ u v =
      let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
        cos v ^ 2 / φ₃ ^ 2)
      WithLp.toLp 2 ![sin v * cos u / s, sin v * sin u / (φ₂ * s), cos v / (φ₃ * s)] := by
  rfl

/-- Strict positivity of the metric radicand
`sin² v cos² u + sin² v sin² u / φ₂² + cos² v / φ₃²` for all `(u, v)` whenever
`φ₂ ≠ 0, φ₃ ≠ 0`. -/
theorem ellipsoidNormalSq_pos {φ₂ φ₃ : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0) (u v : ℝ) :
    0 < sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 + cos v ^ 2 / φ₃ ^ 2 := by
  by_cases hcv : cos v = 0
  · have hsv : sin v ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq v]
    by_cases hcu : cos u = 0
    · have hsu : sin u ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq u]
      have hterm : 0 < sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 := by
        rw [hsv, hsu, mul_one, one_div]; positivity
      linarith [mul_nonneg (sq_nonneg (sin v)) (sq_nonneg (cos u)),
        div_nonneg (sq_nonneg (cos v)) (sq_nonneg φ₃)]
    · have hterm : 0 < sin v ^ 2 * cos u ^ 2 := by
        rw [hsv, one_mul]; exact sq_pos_of_ne_zero hcu
      linarith [div_nonneg (mul_nonneg (sq_nonneg (sin v)) (sq_nonneg (sin u))) (sq_nonneg φ₂),
        div_nonneg (sq_nonneg (cos v)) (sq_nonneg φ₃)]
  · have hterm : 0 < cos v ^ 2 / φ₃ ^ 2 := div_pos (sq_pos_of_ne_zero hcv) (sq_pos_of_ne_zero hφ₃)
    linarith [mul_nonneg (sq_nonneg (sin v)) (sq_nonneg (cos u)),
      div_nonneg (mul_nonneg (sq_nonneg (sin v)) (sq_nonneg (sin u))) (sq_nonneg φ₂)]

/-- `ellipsoidOutwardNormal φ₂ φ₃ u v` has unit Euclidean norm for all `(u, v)` when
`φ₂ ≠ 0, φ₃ ≠ 0`. -/
theorem norm_ellipsoidOutwardNormal {φ₂ φ₃ : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0) (u v : ℝ) :
    ‖ellipsoidOutwardNormal φ₂ φ₃ u v‖ = 1 := by
  have hpos := ellipsoidNormalSq_pos hφ₂ hφ₃ u v
  set s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2)
  have hs_sq : s ^ 2 = sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2 := Real.sq_sqrt hpos.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : ‖ellipsoidOutwardNormal φ₂ φ₃ u v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ellipsoidOutwardNormal_def]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc (sin v * cos u / s) ^ 2 + (sin v * sin u / (φ₂ * s)) ^ 2 + (cos v / (φ₃ * s)) ^ 2
        = (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
            cos v ^ 2 / φ₃ ^ 2) / s ^ 2 := by field_simp [hφ₂, hφ₃, hs_ne]
      _ = 1 := by rw [← hs_sq, div_self (pow_ne_zero 2 hs_ne)]
  nlinarith [norm_nonneg (ellipsoidOutwardNormal φ₂ φ₃ u v)]

/-- `ellipsoidOutwardNormal` points strictly outward (`n · x > 0`) on the ellipsoid when
`0 < a₁, φ₂, φ₃`. -/
theorem ellipsoidOutwardNormal_dot_surfParam_pos {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (u v : ℝ) :
    0 < dotProduct (ellipsoidOutwardNormal φ₂ φ₃ u v)
      (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])) := by
  have hpos := ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' u v
  set s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  rw [ellipsoidOutwardNormal_def, ellipsoidSurfParam_def, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have heq : (sin v * cos u / s) * (a₁ * sin v * cos u) +
        (sin v * sin u / (φ₂ * s)) * (a₁ * φ₂ * sin v * sin u) +
        (cos v / (φ₃ * s)) * (a₁ * φ₃ * cos v) = a₁ / s := by
    calc (sin v * cos u / s) * (a₁ * sin v * cos u) +
          (sin v * sin u / (φ₂ * s)) * (a₁ * φ₂ * sin v * sin u) +
          (cos v / (φ₃ * s)) * (a₁ * φ₃ * cos v)
        = (a₁ * (sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) + cos v ^ 2)) / s := by
            field_simp [hφ₂.ne', hφ₃.ne', hs_pos.ne']
      _ = a₁ / s := by rw [cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq, mul_one]
  rw [heq]
  exact div_pos ha₁ hs_pos

/-- Exact Fréchet derivative of `ellipsoidSurfParam a₁ φ₂ φ₃` at `p`. -/
theorem hasFDerivAt_ellipsoidSurfParam (a₁ φ₂ φ₃ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    let df0 := (-(a₁ * sin (p 1) * sin (p 0))) • p0 + (a₁ * cos (p 1) * cos (p 0)) • p1
    let df1 := (a₁ * φ₂ * sin (p 1) * cos (p 0)) • p0 + (a₁ * φ₂ * cos (p 1) * sin (p 0)) • p1
    let df2 := (-(a₁ * φ₃ * sin (p 1))) • p1
    HasFDerivAt (ellipsoidSurfParam a₁ φ₂ φ₃)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![df0, df1, df2])) p := by
  intro p0 p1 df0 df1 df2
  have hp0 := p0.hasFDerivAt (x := p); have hp1 := p1.hasFDerivAt (x := p)
  have h0 : HasFDerivAt (fun q ↦ a₁ * sin (q 1) * cos (q 0)) df0 p :=
    ((hp1.sin.const_mul a₁).mul hp0.cos).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df0, p0, p1]; ring)
  have h1 : HasFDerivAt (fun q ↦ a₁ * φ₂ * sin (q 1) * sin (q 0)) df1 p :=
    ((hp1.sin.const_mul (a₁ * φ₂)).mul hp0.sin).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df1, p0, p1]; ring)
  have h2 : HasFDerivAt (fun q ↦ a₁ * φ₃ * cos (q 1)) df2 p :=
    (hp1.cos.const_mul (a₁ * φ₃)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by simp [df2, p1]; ring)
  have hpi : HasFDerivAt (fun q (j : Fin 3) ↦ ellipsoidSurfParam a₁ φ₂ φ₃ q j)
      (ContinuousLinearMap.pi ![df0, df1, df2]) p :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact h0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          change ellipsoidSurfParam a₁ φ₂ φ₃ q 0 = _; rw [ellipsoidSurfParam_zero])
      · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          change ellipsoidSurfParam a₁ φ₂ φ₃ q 1 = _; rw [ellipsoidSurfParam_one])
      · exact h2.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          change ellipsoidSurfParam a₁ φ₂ φ₃ q 2 = _; rw [ellipsoidSurfParam_two])
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp p hpi

private lemma cross_ellipsoid_alg {a₁ φ₂ φ₃ su cu sv cv s : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (hs : s ≠ 0) (hcs : cu ^ 2 + su ^ 2 = 1) :
    crossProduct ![-(a₁ * sv * su), a₁ * φ₂ * sv * cu, 0]
        ![a₁ * cv * cu, a₁ * φ₂ * cv * su, -(a₁ * φ₃ * sv)] =
      (-(φ₂ * φ₃ * a₁ ^ 2 * sv * s)) •
        ![sv * cu / s, sv * su / (φ₂ * s), cv / (φ₃ * s)] := by
  ext j; rw [cross_apply]
  fin_cases j
  · simp; field_simp [hs]
  · simp; field_simp [hφ₂, hs]
  · simp; field_simp [hφ₃, hs]; linear_combination -(a₁ ^ 2 * sv * cv) * hcs

/-- The cross products of the coordinate tangent vectors `∂x/∂u` and `∂x/∂v` of
`ellipsoidSurfParam a₁ φ₂ φ₃` are scalar multiples of `ellipsoidOutwardNormal`
(Eqs. (A.7) and (B.7)). -/
theorem ellipsoidOutwardNormal_parallel_cross {a₁ φ₂ φ₃ : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (u v : ℝ) :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let dxdu := (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp
    let dxdv := (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp
    let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2)
    crossProduct dxdu dxdv =
        (-(φ₂ * φ₃ * a₁ ^ 2 * sin v * s)) • (ellipsoidOutwardNormal φ₂ φ₃ u v).ofLp ∧
      crossProduct dxdv dxdu =
        (φ₂ * φ₃ * a₁ ^ 2 * sin v * s) • (ellipsoidOutwardNormal φ₂ φ₃ u v).ofLp := by
  intro p dxdu dxdv s
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (ellipsoidNormalSq_pos hφ₂ hφ₃ u v)).ne'
  have hfd := (hasFDerivAt_ellipsoidSurfParam a₁ φ₂ φ₃ p).fderiv
  have hdu : dxdu = ![-(a₁ * sin v * sin u), a₁ * φ₂ * sin v * cos u, 0] := by
    ext j; dsimp [dxdu]; rw [hfd]
    fin_cases j <;> simp [p, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hdv : dxdv = ![a₁ * cos v * cos u, a₁ * φ₂ * cos v * sin u, -(a₁ * φ₃ * sin v)] := by
    ext j; dsimp [dxdv]; rw [hfd]
    fin_cases j <;> simp [p, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hcross : crossProduct dxdu dxdv =
      (-(φ₂ * φ₃ * a₁ ^ 2 * sin v * s)) • (ellipsoidOutwardNormal φ₂ φ₃ u v).ofLp := by
    rw [hdu, hdv, ellipsoidOutwardNormal_def]
    exact cross_ellipsoid_alg hφ₂ hφ₃ hs_ne (cos_sq_add_sin_sq u)
  refine ⟨hcross, ?_⟩
  rw [← cross_anticomm, hcross, neg_smul, neg_neg]

private lemma gram_det_ellipsoid_eq {a₁ φ₂ φ₃ su cu sv cv : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (hcs : cu ^ 2 + su ^ 2 = 1) :
    ((-(a₁ * sv * su)) * -(a₁ * sv * su) + (a₁ * φ₂ * sv * cu) * (a₁ * φ₂ * sv * cu)) *
        ((a₁ * cv * cu) * (a₁ * cv * cu) + (a₁ * φ₂ * cv * su) * (a₁ * φ₂ * cv * su) +
          -(a₁ * φ₃ * sv) * -(a₁ * φ₃ * sv)) -
      ((a₁ * cv * cu) * -(a₁ * sv * su) + (a₁ * φ₂ * cv * su) * (a₁ * φ₂ * sv * cu)) *
        ((-(a₁ * sv * su)) * (a₁ * cv * cu) + (a₁ * φ₂ * sv * cu) * (a₁ * φ₂ * cv * su)) =
      (φ₂ * φ₃ * a₁ ^ 2 * sv) ^ 2 *
        (sv ^ 2 * cu ^ 2 + sv ^ 2 * su ^ 2 / φ₂ ^ 2 + cv ^ 2 / φ₃ ^ 2) := by
  field_simp [hφ₂, hφ₃]
  linear_combination (a₁ ^ 4 * φ₂ ^ 2 * sv ^ 2 * cv ^ 2 * (cu ^ 2 + su ^ 2 + 1)) * hcs

/-- Area element `(fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p).normDet` for `0 < a₁, φ₂, φ₃` and
`p 1 ∈ (0, π)`. -/
theorem normDet_fderiv_ellipsoidSurfParam {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) {p : EuclideanSpace ℝ (Fin 2)} (hv : p 1 ∈ Ioo 0 π) :
    (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p).normDet =
      φ₂ * φ₃ * a₁ ^ 2 * (sin (p 1) * Real.sqrt (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
        sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2)) := by
  have hsinv : 0 ≤ sin (p 1) := (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).le
  let fL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p : _ →ₗ[ℝ] _)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsq : fL.normDet ^ 2 =
      (φ₂ * φ₃ * a₁ ^ 2 * (sin (p 1) * Real.sqrt (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
        sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2))) ^ 2 := by
    have hgr := LinearMap.normDet_sq_eq_det_gram fL b
    change fL.normDet ^ 2 = (Matrix.gram ℝ (fun x ↦ fL (b x))).det at hgr
    rw [hgr, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, fL, ContinuousLinearMap.coe_coe,
      (hasFDerivAt_ellipsoidSurfParam a₁ φ₂ φ₃ p).fderiv,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, b, ite_true, ite_false,
      Fin.reduceEq, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    have hdet_eq := gram_det_ellipsoid_eq (a₁ := a₁) (su := sin (p 0)) (cu := cos (p 0))
      (sv := sin (p 1)) (cv := cos (p 1)) hφ₂.ne' hφ₃.ne' (cos_sq_add_sin_sq (p 0))
    have hrt : (sin (p 1) * Real.sqrt (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
        sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2)) ^ 2 =
        sin (p 1) ^ 2 * (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
          sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hdet_eq]
    calc (φ₂ * φ₃ * a₁ ^ 2 * sin (p 1)) ^ 2 * (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
            sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2)
        = (φ₂ * φ₃ * a₁ ^ 2) ^ 2 * (sin (p 1) ^ 2 * (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
            sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2)) := by ring
      _ = (φ₂ * φ₃ * a₁ ^ 2) ^ 2 * (sin (p 1) * Real.sqrt (sin (p 1) ^ 2 * cos (p 0) ^ 2 +
            sin (p 1) ^ 2 * sin (p 0) ^ 2 / φ₂ ^ 2 + cos (p 1) ^ 2 / φ₃ ^ 2)) ^ 2 := by rw [hrt]
      _ = _ := by ring
  exact (sq_eq_sq₀ fL.normDet_nonneg (by positivity)).mp hsq

private lemma null_of_lipschitzWith_curve {K : NNReal} (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (s : Set ℝ) (hlip : LipschitzWith K γ) : μHE[2] (γ '' s) = 0 := by
  have hH2 : (μH[2] : Measure (EuclideanSpace ℝ (Fin 3))) (γ '' s) = 0 := by
    have hz : (μH[2] : Measure ℝ) s = 0 := by
      rw [Real.hausdorffMeasure_of_finrank_lt (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)]
      simp
    have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) s
    rw [hz, mul_zero] at hle; exact le_antisymm hle bot_le
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply]; simp [hH2]

private lemma unitMeridian_lipschitzWith :
    LipschitzWith 2 (fun t : ℝ ↦ WithLp.toLp 2 ![cos t, (0 : ℝ), sin t]) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    have hd1 : |cos t₁ - cos t₂| ^ 2 ≤ |t₁ - t₂| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_sub_cos_le t₁ t₂) 2
    have hd2 : |sin t₁ - sin t₂| ^ 2 ≤ |t₁ - t₂| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_sub_sin_le t₁ t₂) 2
    rw [PiLp.dist_eq_of_L2]
    have hsq : ∑ j : Fin 3, dist ((WithLp.toLp 2 ![cos t₁, (0 : ℝ), sin t₁]) j)
        ((WithLp.toLp 2 ![cos t₂, (0 : ℝ), sin t₂]) j) ^ 2 ≤ (2 * dist t₁ t₂) ^ 2 := by
      simp only [Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h4 : (2 * |t₁ - t₂|) ^ 2 = 4 * |t₁ - t₂| ^ 2 := by ring
      linarith [hd1, hd2, h4, sq_nonneg |t₁ - t₂|]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans_eq (by norm_num)

private lemma ellipsoidSurfParam_eq_diagCLE {a₁ φ₂ φ₃ : ℝ} (ha₁ : a₁ ≠ 0) (hφ₂ : φ₂ ≠ 0)
    (hφ₃ : φ₃ ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    let d : Fin 3 → ℝ := ![a₁, a₁ * φ₂, a₁ * φ₃]
    let hd : ∀ j, d j ≠ 0 := fun j ↦ by
      fin_cases j
      · exact ha₁
      · exact mul_ne_zero ha₁ hφ₂
      · exact mul_ne_zero ha₁ hφ₃
    ellipsoidSurfParam a₁ φ₂ φ₃ p = diagCLE d hd (unitSphereParam (p 0) (p 1)) := by
  intro d hd; ext j; rw [ellipsoidSurfParam_def, diagCLE_apply]
  fin_cases j <;> simp [d, mul_assoc]

private lemma ellipsoidSurfParam_injOn_box {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) :
    InjOn (ellipsoidSurfParam a₁ φ₂ φ₃)
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π} := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [ellipsoidSurfParam_eq_diagCLE ha₁.ne' hφ₂.ne' hφ₃.ne' p₁,
    ellipsoidSurfParam_eq_diagCLE ha₁.ne' hφ₂.ne' hφ₃.ne' p₂] at heq
  have huv := unitSphereParam_injOn hp₁.1 hp₁.2 hp₂.1 hp₂.2 ((diagCLE _ _).injective heq)
  ext j; fin_cases j <;> simp [huv.1, huv.2]

private lemma ellipsoidSurfParam_image_ae_eq {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) :
    (ellipsoidSurfParam a₁ φ₂ φ₃ ''
        {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π} :
        Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[μHE[2] ]
      interfaceSurface a₁ φ₂ φ₃ := by
  let box₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π}
  let d : Fin 3 → ℝ := ![a₁, a₁ * φ₂, a₁ * φ₃]
  have hd : ∀ j, d j ≠ 0 := fun j ↦ by
    fin_cases j
    · exact ha₁.ne'
    · exact (mul_pos ha₁ hφ₂).ne'
    · exact (mul_pos ha₁ hφ₃).ne'
  let L := diagCLE d hd
  have hL : ∀ p : EuclideanSpace ℝ (Fin 2),
      ellipsoidSurfParam a₁ φ₂ φ₃ p = L (unitSphereParam (p 0) (p 1)) :=
    ellipsoidSurfParam_eq_diagCLE ha₁.ne' hφ₂.ne' hφ₃.ne'
  have hnorm_quad : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖L.symm x‖ ^ 2 = ellipsoidQuad a₁ (a₁ * φ₂) (a₁ * φ₃) x := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ellipsoidQuad_def]
    simp [L, diagCLE_symm_apply, d]
  have hsub : ellipsoidSurfParam a₁ φ₂ φ₃ '' box₂ ⊆ interfaceSurface a₁ φ₂ φ₃ := by
    rintro x ⟨p, _, rfl⟩
    rw [mem_interfaceSurface_iff, ← hnorm_quad, hL p, L.symm_apply_apply,
      norm_unitSphereParam, one_pow]
  let curve₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    L.toContinuousLinearMap (WithLp.toLp 2 ![cos t, 0, sin t])
  have hdiff_sub :
      interfaceSurface a₁ φ₂ φ₃ \ (ellipsoidSurfParam a₁ φ₂ φ₃ '' box₂) ⊆
        (curve₁ '' univ) ∪
          ({L (WithLp.toLp 2 ![0, 0, 1]), L (WithLp.toLp 2 ![0, 0, -1])} :
            Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x ⟨hx, hnot⟩
    have hy_norm : ‖L.symm x‖ = 1 := by
      have h1 : ‖L.symm x‖ ^ 2 = 1 := by rw [hnorm_quad]; exact mem_interfaceSurface_iff.mp hx
      nlinarith [norm_nonneg (L.symm x)]
    by_cases hcut : ¬ ((L.symm x) 1 = 0 ∧ 0 ≤ (L.symm x) 0)
    · exfalso
      obtain ⟨u, hu, v, hv, huv⟩ := unitSphereParam_surj hy_norm hcut
      apply hnot; refine ⟨WithLp.toLp 2 ![u, v], ⟨hu, hv⟩, ?_⟩
      rw [hL]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [huv, L.apply_symm_apply]
    · push Not at hcut
      rcases hcut with ⟨hy1, hy0⟩
      have hy2_sum : (L.symm x 0) ^ 2 + (L.symm x 2) ^ 2 = 1 := by
        have h1 : ‖L.symm x‖ ^ 2 = 1 := by rw [hy_norm, one_pow]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
        rw [hy1] at h1; linarith
      obtain ⟨t, ht0, ht2⟩ : ∃ t : ℝ, cos t = L.symm x 0 ∧ sin t = L.symm x 2 := by
        let w : ℂ := ⟨L.symm x 0, L.symm x 2⟩
        have hw : ‖w‖ = 1 := by
          have : ‖w‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w]; linarith
          nlinarith [norm_nonneg w]
        have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
        refine ⟨Complex.arg w, ?_, ?_⟩
        · rw [Complex.cos_arg hw0, hw, div_one]
        · rw [Complex.sin_arg w, hw, div_one]
      refine Or.inl ⟨t, mem_univ t, ?_⟩
      apply L.symm.injective
      change L.symm (L (WithLp.toLp 2 ![cos t, 0, sin t])) = L.symm x
      rw [L.symm_apply_apply]
      ext j; fin_cases j <;> simp [ht0, hy1, ht2]
  have hKL : LipschitzWith ‖L.toContinuousLinearMap‖₊ L.toContinuousLinearMap :=
    ContinuousLinearMap.lipschitzWith L.toContinuousLinearMap
  have hnull₁ : μHE[2] (curve₁ '' univ) = 0 :=
    null_of_lipschitzWith_curve curve₁ univ (hKL.comp unitMeridian_lipschitzWith)
  have hnull_pt : ∀ y : EuclideanSpace ℝ (Fin 3), μHE[2] ({y} : Set _) = 0 := fun y ↦ by
    simpa [image_univ] using
      null_of_lipschitzWith_curve (fun _ : ℝ ↦ y) univ (LipschitzWith.const y)
  have hnull₂ : μHE[2] ({L (WithLp.toLp 2 ![0, 0, 1]), L (WithLp.toLp 2 ![0, 0, -1])} :
      Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [Set.insert_eq]; exact measure_union_null (hnull_pt _) (hnull_pt _)
  exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null hdiff_sub (measure_union_null hnull₁ hnull₂)⟩

/-- `ellipsoidSurfParam a₁ φ₂ φ₃` is injective on `box₂ := (0, 2π) × (0, π)` and its image
agrees `μHE[2]`-a.e. with `interfaceSurface a₁ φ₂ φ₃`. -/
theorem ellipsoidSurfParam_injOn_and_ae_eq {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    let box₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π}
    InjOn (ellipsoidSurfParam a₁ φ₂ φ₃) box₂ ∧
      (ellipsoidSurfParam a₁ φ₂ φ₃ '' box₂ : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[μHE[2] ]
        interfaceSurface a₁ φ₂ φ₃ :=
  ⟨ellipsoidSurfParam_injOn_box ha₁ hφ₂ hφ₃, ellipsoidSurfParam_image_ae_eq ha₁ hφ₂ hφ₃⟩

/-! ### 3. Surface Integrals and Area Formulas -/

private lemma surfaceIntegral_ellipsoid_prod {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x in interfaceSurface a₁ φ₂ φ₃, g x ∂μHE[2] =
      φ₂ * φ₃ * a₁ ^ 2 * ∫ q in Ioo 0 (2 * π) ×ˢ Ioo 0 π,
        sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
          sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
          g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2])) ∂(volume.prod volume) := by
  let box₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π}
  have hbox₂_m : MeasurableSet box₂ :=
    (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)
  obtain ⟨hinj, hae⟩ := ellipsoidSurfParam_injOn_and_ae_eq ha₁ hφ₂ hφ₃
  have hdiff : ∀ p ∈ box₂, DifferentiableAt ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p :=
    fun p _ ↦ (hasFDerivAt_ellipsoidSurfParam a₁ φ₂ φ₃ p).differentiableAt
  have hfinj : ∀ p ∈ box₂, Function.Injective (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p) :=
    fun p hp ↦ by
      refine (LinearMap.normDet_ne_zero_tfae
        (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p : _ →ₗ[ℝ] _)).out 1 5 |>.mp ?_
      rw [normDet_fderiv_ellipsoidSurfParam ha₁ hφ₂ hφ₃ hp.2]
      have hsinv := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
      have hrad := ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' (p 0) (p 1)
      positivity
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (f := ellipsoidSurfParam a₁ φ₂ φ₃) (s := box₂) hbox₂_m hdiff hfinj hinj g
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin] at harea
  rw [setIntegral_congr_set hae.symm, harea]
  let h : ℝ × ℝ → ℝ := fun q ↦ φ₂ * φ₃ * a₁ ^ 2 *
    (sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
      sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
      g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2])))
  have hcongr : ∀ p ∈ box₂,
      (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p).normDet • g (ellipsoidSurfParam a₁ φ₂ φ₃ p) =
        h (p 0, p 1) := fun p hp ↦ by
    have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext j; fin_cases j <;> simp
    rw [normDet_fderiv_ellipsoidSurfParam ha₁ hφ₂ hφ₃ hp.2, smul_eq_mul]
    dsimp [h]; rw [hp_eq]; ring
  rw [setIntegral_congr_fun hbox₂_m hcongr]
  have hbox₂_eq : box₂ = (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) ⁻¹'
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by ext p; simp [box₂, mem_prod]
  change ∫ p in box₂, h (p 0, p 1) = _
  rw [hbox₂_eq, volume_preserving_e2.setIntegral_preimage_emb e2_measurableEmbedding h
    (Ioo 0 (2 * π) ×ˢ Ioo 0 π)]
  dsimp [h]
  rw [integral_const_mul]

/-- Ellipsoidal surface integral reduction (`v` outer, `u` inner). -/
theorem surfaceIntegral_ellipsoid {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hgi : IntegrableOn (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂ ^ 2 + cos p.2 ^ 2 / φ₃ ^ 2) *
        g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![p.1, p.2])))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume)) :
    ∫ x in interfaceSurface a₁ φ₂ φ₃, g x ∂μHE[2] =
      φ₂ * φ₃ * a₁ ^ 2 * ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 + cos v ^ 2 / φ₃ ^ 2) *
          g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])) := by
  rw [surfaceIntegral_ellipsoid_prod ha₁ hφ₂ hφ₃ g]
  have hgi' : Integrable (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂ ^ 2 + cos p.2 ^ 2 / φ₃ ^ 2) *
        g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![p.1, p.2])))
      ((volume.restrict (Ioo 0 (2 * π))).prod (volume.restrict (Ioo 0 π))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hgi
  rw [← Measure.prod_restrict (Ioo 0 (2 * π)) (Ioo 0 π), integral_prod_symm _ hgi']
  simp_rw [setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [setIntegral_Ioo_eq_interval pi_pos.le]

/-- Ellipsoidal surface integral reduction (`u` outer, `v` inner). -/
theorem surfaceIntegral_ellipsoid_uv {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂)
    (hφ₃ : 0 < φ₃) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hgi : IntegrableOn (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂ ^ 2 + cos p.2 ^ 2 / φ₃ ^ 2) *
        g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![p.1, p.2])))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume)) :
    ∫ x in interfaceSurface a₁ φ₂ φ₃, g x ∂μHE[2] =
      φ₂ * φ₃ * a₁ ^ 2 * ∫ u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..π,
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 + cos v ^ 2 / φ₃ ^ 2) *
          g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])) := by
  rw [surfaceIntegral_ellipsoid_prod ha₁ hφ₂ hφ₃ g, setIntegral_prod _ hgi]
  simp_rw [setIntegral_Ioo_eq_interval pi_pos.le]
  rw [setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]

/-- Convenience corollary of `surfaceIntegral_ellipsoid` when `g ∘ ellipsoidSurfParam` is
`ContinuousOn` the closed parameter rectangle `[0, 2π] × [0, π]`. -/
theorem surfaceIntegral_ellipsoid_of_continuousOn {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦
      g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![p.1, p.2])))
      (Icc 0 (2 * π) ×ˢ Icc 0 π)) :
    ∫ x in interfaceSurface a₁ φ₂ φ₃, g x ∂μHE[2] =
      φ₂ * φ₃ * a₁ ^ 2 * ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 + cos v ^ 2 / φ₃ ^ 2) *
          g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])) := by
  refine surfaceIntegral_ellipsoid ha₁ hφ₂ hφ₃ g ?_
  have hj : Continuous (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂ ^ 2 + cos p.2 ^ 2 / φ₃ ^ 2)) := by
    fun_prop
  exact ((hj.continuousOn.mul hg).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- Surface area integral over an ellipsoidal interface (Appendix B, Eq. (B.3)). -/
theorem isoAreaIntegral_eq {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    ∫ _x in interfaceSurface a₁ φ₂ φ₃, (1 : ℝ) ∂μHE[2] =
      φ₂ * φ₃ * a₁ ^ 2 * ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 + cos v ^ 2 / φ₃ ^ 2) := by
  simpa only [mul_one] using
    surfaceIntegral_ellipsoid_of_continuousOn ha₁ hφ₂ hφ₃ (fun _ ↦ 1) continuousOn_const

/-- Surface area integral over a spheroidal interface (Appendix A, Eq. (A.3)). -/
theorem spheroidAreaIntegral_eq {a₁ φ₀ : ℝ} (ha₁ : 0 < a₁) (hφ₀ : 0 < φ₀) :
    ∫ _x in interfaceSurface a₁ 1 φ₀, (1 : ℝ) ∂μHE[2] =
      φ₀ * a₁ ^ 2 * ∫ v in (0 : ℝ)..π, ∫ _u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2) := by
  rw [isoAreaIntegral_eq ha₁ one_pos hφ₀, one_mul]
  congr 2; ext v; congr 2; ext u
  have hcs : sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
      sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    rw [one_pow, div_one]; linear_combination sin v ^ 2 * cos_sq_add_sin_sq u
  rw [hcs]

/-! ### 4. Normal Velocity Flux and Pressure Configurational Balance -/

private lemma hasDerivAt_ellipsoidSurfParam_param {a₁ φ₂ φ₃ : ℝ → ℝ} {JStarI : ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ JStarI) (hφ₂ : DifferentiableAt ℝ φ₂ JStarI)
    (hφ₃ : DifferentiableAt ℝ φ₃ JStarI) (u v : ℝ) :
    HasDerivAt (fun J ↦ ellipsoidSurfParam (a₁ J) (φ₂ J) (φ₃ J) (WithLp.toLp 2 ![u, v]))
      (WithLp.toLp 2 ![deriv a₁ JStarI * sin v * cos u,
        (deriv a₁ JStarI * φ₂ JStarI + a₁ JStarI * deriv φ₂ JStarI) * sin v * sin u,
        (deriv a₁ JStarI * φ₃ JStarI + a₁ JStarI * deriv φ₃ JStarI) * cos v]) JStarI := by
  have hd0 : HasDerivAt (fun J ↦ a₁ J * sin v * cos u)
      (deriv a₁ JStarI * sin v * cos u) JStarI :=
    (ha₁.hasDerivAt.mul_const (sin v)).mul_const (cos u)
  have hd1 : HasDerivAt (fun J ↦ a₁ J * φ₂ J * sin v * sin u)
      ((deriv a₁ JStarI * φ₂ JStarI + a₁ JStarI * deriv φ₂ JStarI) * sin v * sin u) JStarI :=
    ((ha₁.hasDerivAt.mul hφ₂.hasDerivAt).mul_const (sin v)).mul_const (sin u)
  have hd2 : HasDerivAt (fun J ↦ a₁ J * φ₃ J * cos v)
      ((deriv a₁ JStarI * φ₃ JStarI + a₁ JStarI * deriv φ₃ JStarI) * cos v) JStarI :=
    (ha₁.hasDerivAt.mul hφ₃.hasDerivAt).mul_const (cos v)
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  refine (((hd0.smul_const e0).add (hd1.smul_const e1)).add
      (hd2.smul_const e2)).congr_of_eventuallyEq (Eventually.of_forall fun J ↦ ?_)
      |>.congr_deriv ?_
  · ext j; fin_cases j <;> simp [e0, e1, e2, mul_assoc]
  · ext j; fin_cases j <;> simp [e0, e1, e2, mul_assoc]

private lemma dxdJStar_dot_alg {a₀ φ₂₀ φ₃₀ a' φ₂' φ₃' su cu sv cv s : ℝ}
    (hφ₂ : φ₂₀ ≠ 0) (hφ₃ : φ₃₀ ≠ 0) (hs : s ≠ 0) :
    sv * s *
      dotProduct ![sv * cu / s, sv * su / (φ₂₀ * s), cv / (φ₃₀ * s)]
        ![a' * sv * cu, (a' * φ₂₀ + a₀ * φ₂') * sv * su, (a' * φ₃₀ + a₀ * φ₃') * cv] =
      sv * (a' * sv ^ 2 * cu ^ 2 + (a' + a₀ * φ₂' / φ₂₀) * sv ^ 2 * su ^ 2 +
        (a' + a₀ * φ₃' / φ₃₀) * cv ^ 2) := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hφ₂, hφ₃, hs]

/-- Normal velocity flux identity across a growing ellipsoidal interface
(Section 3.5, Eq. (36)): `∫_{∂𝒟_I} (n · ∂x / ∂J*_I) da = dV* / dJ*_I`. -/
theorem ellipsoid_normal_dot_dxdJStar_integral {a₁ φ₂ φ₃ : ℝ → ℝ} {JStarI : ℝ}
    (ha₁_pos : 0 < a₁ JStarI) (hφ₂_pos : 0 < φ₂ JStarI) (hφ₃_pos : 0 < φ₃ JStarI)
    (ha₁_diff : DifferentiableAt ℝ a₁ JStarI) (hφ₂_diff : DifferentiableAt ℝ φ₂ JStarI)
    (hφ₃_diff : DifferentiableAt ℝ φ₃ JStarI) :
    let V_func : ℝ → ℝ := fun J ↦ (4 * π / 3) * (a₁ J) ^ 3 * (φ₂ J) * (φ₃ J)
    let v_field : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u v ↦
      deriv (fun J ↦ ellipsoidSurfParam (a₁ J) (φ₂ J) (φ₃ J) (WithLp.toLp 2 ![u, v])) JStarI
    ∫ x in interfaceSurface (a₁ JStarI) (φ₂ JStarI) (φ₃ JStarI),
      dotProduct
        (ellipsoidOutwardNormal (φ₂ JStarI) (φ₃ JStarI)
          (Complex.arg ⟨x 0 / a₁ JStarI, x 1 / (a₁ JStarI * φ₂ JStarI)⟩)
          (Real.arccos (x 2 / (a₁ JStarI * φ₃ JStarI))))
        (v_field
          (Complex.arg ⟨x 0 / a₁ JStarI, x 1 / (a₁ JStarI * φ₂ JStarI)⟩)
          (Real.arccos (x 2 / (a₁ JStarI * φ₃ JStarI)))) ∂μHE[2] =
      deriv V_func JStarI := by
  intro V_func v_field
  set a₀ := a₁ JStarI
  set φ₂₀ := φ₂ JStarI
  set φ₃₀ := φ₃ JStarI
  set a' := deriv a₁ JStarI
  set φ₂' := deriv φ₂ JStarI
  set φ₃' := deriv φ₃ JStarI
  have hv_eq : ∀ u v : ℝ, v_field u v =
      WithLp.toLp 2 ![a' * sin v * cos u, (a' * φ₂₀ + a₀ * φ₂') * sin v * sin u,
        (a' * φ₃₀ + a₀ * φ₃') * cos v] := fun u v ↦
    (hasDerivAt_ellipsoidSurfParam_param ha₁_diff hφ₂_diff hφ₃_diff u v).deriv
  let F_trig : ℝ → ℝ → ℝ := fun u v ↦
    sin v * (a' * sin v ^ 2 * cos u ^ 2 +
      (a' + a₀ * φ₂' / φ₂₀) * sin v ^ 2 * sin u ^ 2 +
      (a' + a₀ * φ₃' / φ₃₀) * cos v ^ 2)
  have hmatch : ∀ u ∈ Ioo 0 (2 * π), ∀ v ∈ Ioo 0 π,
      let x := ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])
      sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂₀ ^ 2 +
          cos v ^ 2 / φ₃₀ ^ 2) *
        dotProduct
          (ellipsoidOutwardNormal φ₂₀ φ₃₀
            (Complex.arg ⟨x 0 / a₀, x 1 / (a₀ * φ₂₀)⟩)
            (Real.arccos (x 2 / (a₀ * φ₃₀))))
          (v_field
            (Complex.arg ⟨x 0 / a₀, x 1 / (a₀ * φ₂₀)⟩)
            (Real.arccos (x 2 / (a₀ * φ₃₀)))) =
      F_trig u v := by
    intro u _ v hv x
    have hsinv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
    let z : ℂ := ⟨x 0 / a₀, x 1 / (a₀ * φ₂₀)⟩
    have hz_eq : z = ⟨sin v * cos u, sin v * sin u⟩ := by
      have ha₀ : a₀ ≠ 0 := ha₁_pos.ne'
      have hφ₂₀ : φ₂₀ ≠ 0 := hφ₂_pos.ne'
      dsimp [z, x]
      refine Complex.ext ?_ ?_ <;> simp <;> field_simp [ha₀, hφ₂₀]
    have hz_norm : ‖z‖ = sin v := by
      have hsq : ‖z‖ ^ 2 = sin v ^ 2 := by
        rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]
        calc (sin v * cos u) * (sin v * cos u) + (sin v * sin u) * (sin v * sin u)
            = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) := by ring
          _ = sin v ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; exact hsinv.ne' hz_norm.symm
    have hcos_arg : cos (Complex.arg z) = cos u := by
      rw [Complex.cos_arg hz_ne, hz_norm, hz_eq]; dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
    have hsin_arg : sin (Complex.arg z) = sin u := by
      rw [Complex.sin_arg z, hz_norm, hz_eq]; dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
    have harccos : Real.arccos (x 2 / (a₀ * φ₃₀)) = v := by
      dsimp [x]; simp only [ellipsoidSurfParam_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show a₀ * φ₃₀ * cos v / (a₀ * φ₃₀) = cos v by field_simp,
        Real.arccos_cos hv.1.le hv.2.le]
    have hs_pos : 0 < Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂₀ ^ 2 +
        cos v ^ 2 / φ₃₀ ^ 2) :=
      Real.sqrt_pos.mpr (ellipsoidNormalSq_pos hφ₂_pos.ne' hφ₃_pos.ne' u v)
    rw [show Complex.arg ⟨x 0 / a₀, x 1 / (a₀ * φ₂₀)⟩ = Complex.arg z from rfl,
      harccos, hv_eq, ellipsoidOutwardNormal_def]
    simp only [hcos_arg, hsin_arg]
    exact dxdJStar_dot_alg hφ₂_pos.ne' hφ₃_pos.ne' hs_pos.ne'
  have htrig_int : IntegrableOn (fun p : ℝ × ℝ ↦ F_trig p.1 p.2)
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    ((by dsimp [F_trig]; fun_prop : Continuous (fun p : ℝ × ℝ ↦ F_trig p.1 p.2)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hgi : IntegrableOn (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂₀ ^ 2 + cos p.2 ^ 2 / φ₃₀ ^ 2) *
        dotProduct
          (ellipsoidOutwardNormal φ₂₀ φ₃₀
            (Complex.arg ⟨(ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 0 / a₀,
              (ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 1 / (a₀ * φ₂₀)⟩)
            (Real.arccos
              ((ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 2 / (a₀ * φ₃₀))))
          (v_field
            (Complex.arg ⟨(ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 0 / a₀,
              (ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 1 / (a₀ * φ₂₀)⟩)
            (Real.arccos
              ((ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![p.1, p.2])) 2 / (a₀ * φ₃₀)))))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    htrig_int.congr_fun (fun p hp ↦ (hmatch p.1 hp.1 p.2 hp.2).symm)
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [surfaceIntegral_ellipsoid ha₁_pos hφ₂_pos hφ₃_pos _ hgi]
  have hint_eq : ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / φ₂₀ ^ 2 + cos v ^ 2 / φ₃₀ ^ 2) *
          dotProduct
            (ellipsoidOutwardNormal φ₂₀ φ₃₀
              (Complex.arg ⟨(ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 0 / a₀,
                (ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 1 / (a₀ * φ₂₀)⟩)
              (Real.arccos
                ((ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 2 / (a₀ * φ₃₀))))
            (v_field
              (Complex.arg ⟨(ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 0 / a₀,
                (ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 1 / (a₀ * φ₂₀)⟩)
              (Real.arccos
                ((ellipsoidSurfParam a₀ φ₂₀ φ₃₀ (WithLp.toLp 2 ![u, v])) 2 / (a₀ * φ₃₀)))) =
      ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π), F_trig u v := by
    rw [← setIntegral_Ioo_eq_interval pi_pos.le, ← setIntegral_Ioo_eq_interval pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π),
      ← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hmatch u hu v hv
  rw [hint_eq]
  have hu_cos2 : ∫ u in (0 : ℝ)..(2 * π), cos u ^ 2 = π := by
    have h := integral_cos_sq (a := 0) (b := 2 * π)
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero] at h; linarith
  have hu_sin2 : ∫ u in (0 : ℝ)..(2 * π), sin u ^ 2 = π := by
    have h := integral_sin_sq (a := 0) (b := 2 * π)
    simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, sub_zero] at h; linarith
  have hv_sin3 : ∫ v in (0 : ℝ)..π, sin v ^ 3 = 4 / 3 := by
    rw [integral_sin_pow_three]; norm_num
  have hv_sincos2 : ∫ v in (0 : ℝ)..π, sin v * cos v ^ 2 = 2 / 3 := by
    rw [integral_sin_mul_cos_sq]; norm_num
  have hc2 : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun _ h ↦ h.intervalIntegrable 0 (2 * π)
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π :=
    fun _ h ↦ h.intervalIntegrable 0 π
  have hinner : ∀ v : ℝ, (∫ u in (0 : ℝ)..(2 * π), F_trig u v) =
      (a' * π) * sin v ^ 3 + ((a' + a₀ * φ₂' / φ₂₀) * π) * sin v ^ 3 +
        ((a' + a₀ * φ₃' / φ₃₀) * (2 * π)) * (sin v * cos v ^ 2) := fun v ↦ by
    have hrew : (fun u : ℝ ↦ F_trig u v) = fun u ↦
        (a' * sin v ^ 3 * cos u ^ 2 + (a' + a₀ * φ₂' / φ₂₀) * sin v ^ 3 * sin u ^ 2) +
          (a' + a₀ * φ₃' / φ₃₀) * (sin v * cos v ^ 2) := by ext u; dsimp [F_trig]; ring
    rw [hrew, intervalIntegral.integral_add (hc2 _ (by fun_prop)) (hc2 _ (by fun_prop)),
      intervalIntegral.integral_add (hc2 _ (by fun_prop)) (hc2 _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hu_cos2, hu_sin2]
    simp; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv_sin3, hv_sincos2]
  have hd_V : HasDerivAt V_func
      ((4 * π / 3) * ((3 * a₀ ^ 2 * a' * φ₂₀ + a₀ ^ 3 * φ₂') * φ₃₀ + a₀ ^ 3 * φ₂₀ * φ₃'))
      JStarI := by
    have ha3 : HasDerivAt (fun J ↦ (a₁ J) ^ 3) (3 * a₀ ^ 2 * a') JStarI :=
      (ha₁_diff.hasDerivAt.pow 3).congr_deriv (by dsimp [a₀, a'])
    have hV := (((ha3.const_mul (4 * π / 3)).mul hφ₂_diff.hasDerivAt).mul hφ₃_diff.hasDerivAt)
    refine hV.congr_deriv ?_
    dsimp [a₀, φ₂₀, φ₃₀, a', φ₂', φ₃']; ring
  rw [hd_V.deriv]; field_simp [hφ₂_pos.ne', hφ₃_pos.ne']; ring

/-- Specialization of `ellipsoid_normal_dot_dxdJStar_integral` when `V_func J = J * V₀` near
`JStarI`, yielding `∫_{∂𝒟_I} (n · ∂x / ∂J*_I) da = V₀` (Section 3.5, Eq. (36)). -/
theorem ellipsoid_normal_dot_dxdJStar_eq_inclusionVolume
    {A₁ Φ₀₂ Φ₀₃ JStarI : ℝ} {a₁ φ₂ φ₃ : ℝ → ℝ}
    (ha₁_pos : 0 < a₁ JStarI) (hφ₂_pos : 0 < φ₂ JStarI) (hφ₃_pos : 0 < φ₃ JStarI)
    (ha₁_diff : DifferentiableAt ℝ a₁ JStarI) (hφ₂_diff : DifferentiableAt ℝ φ₂ JStarI)
    (hφ₃_diff : DifferentiableAt ℝ φ₃ JStarI)
    (hvol : ∀ᶠ J in 𝓝 JStarI,
      (4 * π / 3) * (a₁ J) ^ 3 * (φ₂ J) * (φ₃ J) = J * inclusionVolume A₁ Φ₀₂ Φ₀₃) :
    let v_field : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u v ↦
      deriv (fun J ↦ ellipsoidSurfParam (a₁ J) (φ₂ J) (φ₃ J) (WithLp.toLp 2 ![u, v])) JStarI
    ∫ x in interfaceSurface (a₁ JStarI) (φ₂ JStarI) (φ₃ JStarI),
      dotProduct
        (ellipsoidOutwardNormal (φ₂ JStarI) (φ₃ JStarI)
          (Complex.arg ⟨x 0 / a₁ JStarI, x 1 / (a₁ JStarI * φ₂ JStarI)⟩)
          (Real.arccos (x 2 / (a₁ JStarI * φ₃ JStarI))))
        (v_field
          (Complex.arg ⟨x 0 / a₁ JStarI, x 1 / (a₁ JStarI * φ₂ JStarI)⟩)
          (Real.arccos (x 2 / (a₁ JStarI * φ₃ JStarI)))) ∂μHE[2] =
      inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
  intro v_field
  dsimp only [v_field]
  rw [ellipsoid_normal_dot_dxdJStar_integral ha₁_pos hφ₂_pos hφ₃_pos ha₁_diff hφ₂_diff hφ₃_diff]
  have hd : HasDerivAt (fun J : ℝ ↦ J * inclusionVolume A₁ Φ₀₂ Φ₀₃)
      (inclusionVolume A₁ Φ₀₂ Φ₀₃) JStarI := by
    simpa using (hasDerivAt_id JStarI).mul_const (inclusionVolume A₁ Φ₀₂ Φ₀₃)
  exact (hd.congr_of_eventuallyEq hvol).deriv

/-- Configurational power balance (Eq. (35)) implies the inclusion pressure identity
Eq. (37) (Section 3.5). -/
theorem pressure_eq_genqEq_of_powerBalance {V₀ μ pI dPsiM_dJ : ℝ} (hV₀ : V₀ ≠ 0)
    {Fe : Matrix (Fin 3) (Fin 3) ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {n v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hBd_int : IntegrableOn
      (fun x ↦ dotProduct (Elasticity.deviatoric (leftCauchyGreen Fe) *ᵥ n x) (v x)) S μHE[2])
    (hnv_int : IntegrableOn (fun x ↦ dotProduct (n x) (v x)) S μHE[2])
    (hvol : ∫ x in S, dotProduct (n x) (v x) ∂μHE[2] = V₀)
    (hbal : dPsiM_dJ =
      -∫ x in S, dotProduct (neoHookeanCauchyStress μ pI Fe *ᵥ n x) (v x) ∂μHE[2]) :
    pI = (dPsiM_dJ + μ * ∫ x in S,
      dotProduct (Elasticity.deviatoric (leftCauchyGreen Fe) *ᵥ n x) (v x) ∂μHE[2]) / V₀ := by
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 3),
      dotProduct (neoHookeanCauchyStress μ pI Fe *ᵥ n x) (v x) =
        μ * dotProduct (Elasticity.deviatoric (leftCauchyGreen Fe) *ᵥ n x) (v x) -
          pI * dotProduct (n x) (v x) := fun x ↦ by
    rw [neoHookeanCauchyStress_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul]
  simp_rw [hpoint] at hbal
  rw [integral_sub (hBd_int.const_mul μ) (hnv_int.const_mul pI), integral_const_mul,
    integral_const_mul, hvol] at hbal
  field_simp [hV₀]
  linarith

end

end Papers.arxiv_2411_04948
