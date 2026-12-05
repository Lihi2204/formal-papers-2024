module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ada Šadl Praprotnik, Aleš Vavpetič, Emil
   Žagar, "Optimal one-sided approximants of circular arc", arXiv:2401.09129v1,
   https://arxiv.org/abs/2401.09129, DOI: https://doi.org/10.1016/j.cagd.2024.102401. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09129.CircularArc
public import Papers.arxiv_2401_09129.PolyBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quartic $G^1$ Circular Arc Family, $(u, v)$ Coordinates, and Gröbner Reduction

This module formalizes Section 7.0 and the coordinate/Gröbner algebraic
reduction of Section 7.2 of Ada Šadl Praprotnik, Aleš Vavpetič, and
Emil Žagar, *Optimal one-sided approximants of circular arc* (`arXiv:2401.09129v1`).
Existence/uniqueness of the equioscillating outer solution and global
optimality (`\label{lem:quarticG1}` and Theorem 7) are proved in
`Papers.arxiv_2401_09129.QuarticG1Outer`.

## Main declarations

- Section 7.0: `Papers.arxiv_2401_09129.quarticG1Control`,
  `Papers.arxiv_2401_09129.quarticG1Curve`, `Papers.arxiv_2401_09129.quarticG1Curve_eq_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_four_symm_g1_iff_quarticG1Curve`,
  `Papers.arxiv_2401_09129.quarticG1CoeffA2`, `Papers.arxiv_2401_09129.quarticG1CoeffA1`,
  `Papers.arxiv_2401_09129.quarticG1CoeffA0`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Curve`,
  `Papers.arxiv_2401_09129.iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one`,
  `deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt`.
- `(u, v)` coordinates and Gröbner reduction (`\eqref{eq:system_quartic1_uv}`):
  `Papers.arxiv_2401_09129.quarticG1ToUV`, `Papers.arxiv_2401_09129.quarticG1XiOfUV`,
  `Papers.arxiv_2401_09129.quarticG1EtaOfUV`, `Papers.arxiv_2401_09129.quarticG1UVEquiv`,
  `Papers.arxiv_2401_09129.quarticG1PsiUV`, `Papers.arxiv_2401_09129.quarticG1P1`,
  `Papers.arxiv_2401_09129.quarticG1P2`, `Papers.arxiv_2401_09129.quarticG1K`,
  `Papers.arxiv_2401_09129.quarticG1UTilde`,
  `Papers.arxiv_2401_09129.quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2`.

## Source correspondence

- `\label{sec:G41}` (Section 7, lines 597–618 and 649–740):
  - Quartic $G^1$ Bézier control polygon and factored simplified radial error `\label{quartic1_psi}`
    (lines 599–618): `Papers.arxiv_2401_09129.quarticG1Control`,
    `Papers.arxiv_2401_09129.quarticG1Curve`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_quarticG1Curve`,
    `Papers.arxiv_2401_09129.iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one`.
  - Linear coordinate change $(u, v)$ and Gröbner basis reduction
    (`\label{eq:system_quartic1_uv}`, lines 650–740):
    `Papers.arxiv_2401_09129.quarticG1UVEquiv`, `Papers.arxiv_2401_09129.quarticG1PsiUV`,
    `Papers.arxiv_2401_09129.quarticG1P1`, `Papers.arxiv_2401_09129.quarticG1P2`,
    `Papers.arxiv_2401_09129.quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2`.

## Formalization Notes

None.
-/

public section

open Polynomial Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Quartic $G^1$ Bézier control polygon and radial error polynomial -/

section QuarticG1Family

/-- The five control points of an abscissa-symmetric quartic $G^1$ circular arc approximant for
half-angle $\varphi$ and parameters $(\xi, \eta)$. -/
noncomputable def quarticG1Control (φ ξ η : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint (Real.cos φ) (-Real.sin φ),
    planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
    planarPoint η 0,
    planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
    planarPoint (Real.cos φ) (Real.sin φ)]

lemma quarticG1Control_def (φ ξ η : ℝ) :
    quarticG1Control φ ξ η =
      ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint η 0,
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by rfl

@[simp, grind =] lemma quarticG1Control_zero (φ ξ η : ℝ) :
    quarticG1Control φ ξ η 0 = planarPoint (Real.cos φ) (-Real.sin φ) := by rfl

@[simp, grind =] lemma quarticG1Control_one (φ ξ η : ℝ) :
    quarticG1Control φ ξ η 1 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := by rfl

@[simp, grind =] lemma quarticG1Control_two (φ ξ η : ℝ) :
    quarticG1Control φ ξ η 2 = planarPoint η 0 := by rfl

@[simp, grind =] lemma quarticG1Control_three (φ ξ η : ℝ) :
    quarticG1Control φ ξ η 3 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := by rfl

@[simp, grind =] lemma quarticG1Control_four (φ ξ η : ℝ) :
    quarticG1Control φ ξ η 4 = planarPoint (Real.cos φ) (Real.sin φ) := by rfl

/-- The symmetric quartic $G^1$ Bézier curve associated with half-angle $\varphi$ and parameters
$(\xi, \eta)$. -/
noncomputable def quarticG1Curve (φ ξ η : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  bezierCurve (quarticG1Control φ ξ η)

lemma quarticG1Curve_def (φ ξ η : ℝ) :
    quarticG1Curve φ ξ η = bezierCurve (quarticG1Control φ ξ η) := by rfl

lemma quarticG1Curve_apply (φ ξ η t : ℝ) :
    quarticG1Curve φ ξ η t = bezierCurve (quarticG1Control φ ξ η) t := by rfl

@[simp, grind =] theorem quarticG1Curve_neg_one (φ ξ η : ℝ) :
    quarticG1Curve φ ξ η (-1) = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rw [quarticG1Curve_def, bezierCurve_neg_one, quarticG1Control_zero]

@[simp, grind =] theorem quarticG1Curve_one (φ ξ η : ℝ) :
    quarticG1Curve φ ξ η 1 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [quarticG1Curve_def, bezierCurve_one]; rfl

@[fun_prop] theorem contDiff_quarticG1Curve {k : WithTop ℕ∞} (φ ξ η : ℝ) :
    ContDiff ℝ k (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def]; exact contDiff_bezierCurve _

@[fun_prop] theorem differentiable_quarticG1Curve (φ ξ η : ℝ) :
    Differentiable ℝ (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def]; exact differentiable_bezierCurve _

@[fun_prop] theorem continuous_quarticG1Curve (φ ξ η : ℝ) :
    Continuous (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def]; exact continuous_bezierCurve _

theorem isPlanarPolyCurveDeg_quarticG1Curve (φ ξ η : ℝ) :
    IsPlanarPolyCurveDeg 4 (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def]; exact isPlanarPolyCurveDeg_bezierCurve _

theorem isAbscissaSymmetric_quarticG1Curve (φ ξ η : ℝ) :
    IsAbscissaSymmetric (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def, isAbscissaSymmetric_bezierCurve_iff]; intro i
  fin_cases i
  · change quarticG1Control φ ξ η 4 =
        planarPoint (quarticG1Control φ ξ η 0 0) (-(quarticG1Control φ ξ η 0 1))
    rw [quarticG1Control_four, quarticG1Control_zero, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quarticG1Control φ ξ η 3 =
        planarPoint (quarticG1Control φ ξ η 1 0) (-(quarticG1Control φ ξ η 1 1))
    rw [quarticG1Control_three, quarticG1Control_one, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quarticG1Control φ ξ η 2 =
        planarPoint (quarticG1Control φ ξ η 2 0) (-(quarticG1Control φ ξ η 2 1))
    rw [quarticG1Control_two, planarPoint_zero, planarPoint_one, planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quarticG1Control φ ξ η 1 =
        planarPoint (quarticG1Control φ ξ η 3 0) (-(quarticG1Control φ ξ η 3 1))
    rw [quarticG1Control_one, quarticG1Control_three, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change quarticG1Control φ ξ η 0 =
        planarPoint (quarticG1Control φ ξ η 4 0) (-(quarticG1Control φ ξ η 4 1))
    rw [quarticG1Control_zero, quarticG1Control_four, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩

theorem isG0ArcApprox_quarticG1Curve (φ ξ η : ℝ) :
    IsG0ArcApprox φ (quarticG1Curve φ ξ η) := by
  rw [quarticG1Curve_def, isG0ArcApprox_bezierCurve_iff]; exact ⟨rfl, rfl⟩

@[simp, grind =] theorem quarticG1Curve_eq_iff (φ ξ₁ η₁ ξ₂ η₂ : ℝ) :
    quarticG1Curve φ ξ₁ η₁ = quarticG1Curve φ ξ₂ η₂ ↔ ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hη⟩ ↦ by rw [hξ, hη]⟩
  rw [quarticG1Curve_def, quarticG1Curve_def] at h
  have hinj := bezierCurve_injective h
  have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 1)
  have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun hinj 1)
  simp only [quarticG1Control_one, planarPoint_zero, planarPoint_one] at h10 h11
  have h20 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 2)
  simp only [quarticG1Control_two, planarPoint_zero] at h20
  have hsc : (ξ₁ - ξ₂) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) = 0 := by
    calc (ξ₁ - ξ₂) * (Real.sin φ ^ 2 + Real.cos φ ^ 2)
        = (ξ₁ - ξ₂) * Real.sin φ * Real.sin φ + (ξ₁ - ξ₂) * Real.cos φ * Real.cos φ := by ring
      _ = 0 := by
          have hs : (ξ₁ - ξ₂) * Real.sin φ = 0 := by linarith
          have hc : (ξ₁ - ξ₂) * Real.cos φ = 0 := by linarith
          rw [hs, hc]; ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hsc; exact ⟨sub_eq_zero.mp hsc, h20⟩

theorem isPlanarPolyCurveDeg_four_symm_g1_iff_quarticG1Curve (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 4 p ∧ IsAbscissaSymmetric p ∧ IsG1ArcApprox φ p) ↔
      ∃! q : ℝ × ℝ, 0 < q.1 ∧ p = quarticG1Curve φ q.1 q.2 := by
  rw [isPlanarPolyCurveDeg_four_symm_g1_iff]; rfl

theorem isG1ArcApprox_quarticG1Curve {φ ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) :
    IsG1ArcApprox φ (quarticG1Curve φ ξ η) := by
  have h : IsPlanarPolyCurveDeg 4 (quarticG1Curve φ ξ η) ∧
      IsAbscissaSymmetric (quarticG1Curve φ ξ η) ∧
      IsG1ArcApprox φ (quarticG1Curve φ ξ η) := by
    rw [isPlanarPolyCurveDeg_four_symm_g1_iff_quarticG1Curve]
    exact ⟨(ξ, η), ⟨hξ, rfl⟩, fun q ⟨_, hq⟩ ↦
      Prod.ext ((quarticG1Curve_eq_iff φ ξ η q.1 q.2).mp hq).1.symm
        ((quarticG1Curve_eq_iff φ ξ η q.1 q.2).mp hq).2.symm⟩
  exact h.2.2

/-- Leading biquadratic coefficient $a_2(c, \xi, \eta)$. -/
noncomputable def quarticG1CoeffA2 (c ξ η : ℝ) : ℝ :=
  (3 * η - 4 * √(1 - c ^ 2) * ξ - 3 * c) ^ 2 / 64

lemma quarticG1CoeffA2_def (c ξ η : ℝ) :
    quarticG1CoeffA2 c ξ η = (3 * η - 4 * √(1 - c ^ 2) * ξ - 3 * c) ^ 2 / 64 := by rfl

/-- Middle biquadratic coefficient $a_1(c, \xi, \eta)$. -/
noncomputable def quarticG1CoeffA1 (c ξ η : ℝ) : ℝ :=
  (32 * c ^ 2 * ξ ^ 2 + 32 * ξ ^ 2 - 64 * c * √(1 - c ^ 2) * ξ -
    18 * η ^ 2 + 36 * c * η - 34 * c ^ 2 + 16) / 64

lemma quarticG1CoeffA1_def (c ξ η : ℝ) :
    quarticG1CoeffA1 c ξ η =
      (32 * c ^ 2 * ξ ^ 2 + 32 * ξ ^ 2 - 64 * c * √(1 - c ^ 2) * ξ -
        18 * η ^ 2 + 36 * c * η - 34 * c ^ 2 + 16) / 64 := by rfl

/-- Constant biquadratic coefficient $a_0(c, \xi, \eta)$. -/
noncomputable def quarticG1CoeffA0 (c ξ η : ℝ) : ℝ :=
  ((3 * η + 4 * √(1 - c ^ 2) * ξ + 5 * c) ^ 2 - 64) / 64

lemma quarticG1CoeffA0_def (c ξ η : ℝ) :
    quarticG1CoeffA0 c ξ η = ((3 * η + 4 * √(1 - c ^ 2) * ξ + 5 * c) ^ 2 - 64) / 64 := by rfl

theorem quarticG1CoeffA2_nonneg (c ξ η : ℝ) : 0 ≤ quarticG1CoeffA2 c ξ η := by
  rw [quarticG1CoeffA2_def]; positivity

private lemma sqrt_one_sub_cos_sq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    √(1 - Real.cos φ ^ 2) = Real.sin φ := by
  have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by linear_combination -Real.sin_sq_add_cos_sq φ
  rw [h1, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨hφ₀, hφ₁⟩)]

theorem quarticG1CoeffA2_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    quarticG1CoeffA2 (Real.cos φ) ξ η =
      (3 * η - 4 * Real.sin φ * ξ - 3 * Real.cos φ) ^ 2 / 64 := by
  rw [quarticG1CoeffA2_def, sqrt_one_sub_cos_sq hφ₀ hφ₁]

theorem quarticG1CoeffA1_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    quarticG1CoeffA1 (Real.cos φ) ξ η =
    (32 * Real.cos φ ^ 2 * ξ ^ 2 + 32 * ξ ^ 2 -
        64 * Real.cos φ * Real.sin φ * ξ -
        18 * η ^ 2 + 36 * Real.cos φ * η - 34 * Real.cos φ ^ 2 + 16) / 64 := by
  rw [quarticG1CoeffA1_def, sqrt_one_sub_cos_sq hφ₀ hφ₁]

theorem quarticG1CoeffA0_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    quarticG1CoeffA0 (Real.cos φ) ξ η =
      ((3 * η + 4 * Real.sin φ * ξ + 5 * Real.cos φ) ^ 2 - 64) / 64 := by
  rw [quarticG1CoeffA0_def, sqrt_one_sub_cos_sq hφ₀ hφ₁]

private lemma simplifiedRadialError_quarticG1Curve_sin_cos (φ ξ η t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ ξ η) t =
      (t ^ 2 - 1) ^ 2 *
        evalQuadAt ((3 * η - 4 * Real.sin φ * ξ - 3 * Real.cos φ) ^ 2 / 64)
          ((32 * Real.cos φ ^ 2 * ξ ^ 2 + 32 * ξ ^ 2 - 64 * Real.cos φ * Real.sin φ * ξ -
              18 * η ^ 2 + 36 * Real.cos φ * η - 34 * Real.cos φ ^ 2 + 16) / 64)
          (((3 * η + 4 * Real.sin φ * ξ + 5 * Real.cos φ) ^ 2 - 64) / 64) (t ^ 2) := by
  rw [simplifiedRadialError_apply, quarticG1Curve_def, bezierCurve_four_apply, norm_sq_eq_coords,
    evalQuadAt_def]
  simp only [quarticG1Control_zero, quarticG1Control_one, quarticG1Control_two,
    quarticG1Control_three, quarticG1Control_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    planarPoint_zero, planarPoint_one]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination ((9 / 4) * t ^ 2 - (3 / 2) * t ^ 4 + (1 / 4) * t ^ 6 +
    (1 / 2) * ξ ^ 2 * t ^ 2 - ξ ^ 2 * t ^ 4 + (1 / 2) * ξ ^ 2 * t ^ 6) * hsc

/-- Factored degree-eight representation of the simplified radial error of
`quarticG1Curve φ ξ η`. -/
theorem simplifiedRadialError_quarticG1Curve {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (ξ η t : ℝ) :
    simplifiedRadialError (quarticG1Curve φ ξ η) t =
      (t ^ 2 - 1) ^ 2 *
        evalQuadAt (quarticG1CoeffA2 (Real.cos φ) ξ η)
          (quarticG1CoeffA1 (Real.cos φ) ξ η)
          (quarticG1CoeffA0 (Real.cos φ) ξ η) (t ^ 2) := by
  rw [simplifiedRadialError_quarticG1Curve_sin_cos, quarticG1CoeffA2_cos hφ₀ hφ₁,
    quarticG1CoeffA1_cos hφ₀ hφ₁, quarticG1CoeffA0_cos hφ₀ hφ₁]

/-- Value at $t = 0$ of the simplified radial error of `quarticG1Curve φ ξ η`. -/
theorem simplifiedRadialError_quarticG1Curve_zero (φ ξ η : ℝ) :
    simplifiedRadialError (quarticG1Curve φ ξ η) 0 =
      ((3 * η + 4 * Real.sin φ * ξ + 5 * Real.cos φ) ^ 2 - 64) / 64 := by
  rw [simplifiedRadialError_quarticG1Curve_sin_cos, evalQuadAt_def]; ring

theorem hasDerivAt_sq_sub_one_sq_evalQuadAt (a₂ a₁ a₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2 * evalQuadAt a₂ a₁ a₀ (s ^ 2))
      (4 * t * (t ^ 2 - 1) * evalQuadAt a₂ a₁ a₀ (t ^ 2) +
        (t ^ 2 - 1) ^ 2 * (4 * a₂ * t ^ 3 + 2 * a₁ * t)) t := by
  have hd_u : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2) (4 * t * (t ^ 2 - 1)) t := by
    convert hd_u.pow 2 using 1; ring
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ evalQuadAt a₂ a₁ a₀ (s ^ 2))
      (4 * a₂ * t ^ 3 + 2 * a₁ * t) t := by
    have h4 : HasDerivAt (fun s : ℝ ↦ a₂ * s ^ 4) (a₂ * (4 * t ^ 3)) t := by
      simpa using (hasDerivAt_pow 4 t).const_mul a₂
    have h2 : HasDerivAt (fun s : ℝ ↦ a₁ * s ^ 2) (a₁ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul a₁
    have hsum : HasDerivAt (fun s : ℝ ↦ a₂ * s ^ 4 + a₁ * s ^ 2 + a₀)
        (a₂ * (4 * t ^ 3) + a₁ * (2 * t)) t := (h4.add h2).add_const a₀
    have hfun : (fun s : ℝ ↦ a₂ * s ^ 4 + a₁ * s ^ 2 + a₀) =
        fun s ↦ evalQuadAt a₂ a₁ a₀ (s ^ 2) := by funext s; rw [evalQuadAt_def]; ring
    rw [hfun] at hsum; convert hsum using 1; ring
  exact hd_lhs.mul hd_rhs

private lemma deriv_two_sq_sub_one_sq_evalQuadAt_one (a₂ a₁ a₀ : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2 * evalQuadAt a₂ a₁ a₀ (s ^ 2))) 1 =
      8 * evalQuadAt a₂ a₁ a₀ 1 := by
  have hd1 : deriv (fun s : ℝ ↦ (s ^ 2 - 1) ^ 2 * evalQuadAt a₂ a₁ a₀ (s ^ 2)) =
      fun s : ℝ ↦ (s - 1) * (4 * s * (s + 1) * evalQuadAt a₂ a₁ a₀ (s ^ 2) +
        (s - 1) * (s + 1) ^ 2 * (4 * a₂ * s ^ 3 + 2 * a₁ * s)) := by
    funext s; rw [(hasDerivAt_sq_sub_one_sq_evalQuadAt a₂ a₁ a₀ s).deriv]; ring
  rw [hd1]
  let G : ℝ → ℝ := fun s ↦ 4 * s * (s + 1) * evalQuadAt a₂ a₁ a₀ (s ^ 2) +
    (s - 1) * (s + 1) ^ 2 * (4 * a₂ * s ^ 3 + 2 * a₁ * s)
  have hG_diff : DifferentiableAt ℝ G 1 := by dsimp [G]; simp_rw [evalQuadAt_def]; fun_prop
  have hd_sub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)
  have hd2 := (hd_sub.mul hG_diff.hasDerivAt).deriv
  have hmul : (fun s : ℝ ↦ s - 1) * G = fun s : ℝ ↦ (s - 1) * G s := rfl
  rw [hmul] at hd2; change deriv (fun s : ℝ ↦ (s - 1) * G s) 1 = _; rw [hd2]; dsimp [G]; norm_num

/-- Second derivative at $t = 1$ of the simplified radial error of `quarticG1Curve φ ξ η`. -/
@[simp, grind =] theorem iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one (φ ξ η : ℝ) :
    deriv (deriv (simplifiedRadialError (quarticG1Curve φ ξ η))) 1 =
      8 * ξ ^ 2 + 6 * Real.cos φ * η - 6 := by
  have hfun : simplifiedRadialError (quarticG1Curve φ ξ η) =
      fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 *
        evalQuadAt ((3 * η - 4 * Real.sin φ * ξ - 3 * Real.cos φ) ^ 2 / 64)
          ((32 * Real.cos φ ^ 2 * ξ ^ 2 + 32 * ξ ^ 2 - 64 * Real.cos φ * Real.sin φ * ξ -
              18 * η ^ 2 + 36 * Real.cos φ * η - 34 * Real.cos φ ^ 2 + 16) / 64)
          (((3 * η + 4 * Real.sin φ * ξ + 5 * Real.cos φ) ^ 2 - 64) / 64) (t ^ 2) :=
    funext (simplifiedRadialError_quarticG1Curve_sin_cos φ ξ η)
  rw [hfun, deriv_two_sq_sub_one_sq_evalQuadAt_one, evalQuadAt_def]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  linear_combination 4 * ξ ^ 2 * hsc

/-- For $0 \le \varphi \le \pi$, the second derivative of `simplifiedRadialError` at $t = 1$ equals
$8(a_2 + a_1 + a_0)$. -/
theorem deriv_two_simplifiedRadialError_quarticG1Curve_one_eq_evalQuadAt {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (ξ η : ℝ) :
    deriv (deriv (simplifiedRadialError (quarticG1Curve φ ξ η))) 1 =
      8 * evalQuadAt (quarticG1CoeffA2 (Real.cos φ) ξ η)
        (quarticG1CoeffA1 (Real.cos φ) ξ η) (quarticG1CoeffA0 (Real.cos φ) ξ η) 1 := by
  have hfun : simplifiedRadialError (quarticG1Curve φ ξ η) =
      fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 *
        evalQuadAt (quarticG1CoeffA2 (Real.cos φ) ξ η)
          (quarticG1CoeffA1 (Real.cos φ) ξ η) (quarticG1CoeffA0 (Real.cos φ) ξ η) (t ^ 2) :=
    funext (simplifiedRadialError_quarticG1Curve hφ₀ hφ₁ ξ η)
  rw [hfun, deriv_two_sq_sub_one_sq_evalQuadAt_one]

end QuarticG1Family

/-! ### 2. Transformed $(u, v)$ coordinates and Gröbner basis system -/

section QuarticG1UVSystem

/-- Forward linear change of variables $(\xi, \eta) \mapsto (u, v)$. -/
noncomputable def quarticG1ToUV (φ ξ η : ℝ) : ℝ × ℝ :=
  (3 * η - 4 * Real.sin φ * ξ, 3 * η + 4 * Real.sin φ * ξ)

lemma quarticG1ToUV_def (φ ξ η : ℝ) :
    quarticG1ToUV φ ξ η = (3 * η - 4 * Real.sin φ * ξ, 3 * η + 4 * Real.sin φ * ξ) := by rfl

@[simp, grind =] lemma quarticG1ToUV_fst (φ ξ η : ℝ) :
    (quarticG1ToUV φ ξ η).1 = 3 * η - 4 * Real.sin φ * ξ := by rfl

@[simp, grind =] lemma quarticG1ToUV_snd (φ ξ η : ℝ) :
    (quarticG1ToUV φ ξ η).2 = 3 * η + 4 * Real.sin φ * ξ := by rfl

/-- Inverse coordinate $\xi(u, v) = \frac{v - u}{8\sin\varphi}$. -/
noncomputable def quarticG1XiOfUV (φ u v : ℝ) : ℝ := (v - u) / (8 * Real.sin φ)

lemma quarticG1XiOfUV_def (φ u v : ℝ) :
    quarticG1XiOfUV φ u v = (v - u) / (8 * Real.sin φ) := by rfl

/-- Inverse coordinate $\eta(u, v) = \frac{u + v}{6}$. -/
noncomputable def quarticG1EtaOfUV (u v : ℝ) : ℝ := (u + v) / 6

lemma quarticG1EtaOfUV_def (u v : ℝ) : quarticG1EtaOfUV u v = (u + v) / 6 := by rfl

/-- Left-inverse identity $\xi(u(\xi, \eta), v(\xi, \eta)) = \xi$ when $\sin\varphi \neq 0$. -/
theorem quarticG1XiOfUV_quarticG1ToUV {φ : ℝ} (hs : Real.sin φ ≠ 0) (ξ η : ℝ) :
    quarticG1XiOfUV φ (quarticG1ToUV φ ξ η).1 (quarticG1ToUV φ ξ η).2 = ξ := by
  rw [quarticG1XiOfUV_def, quarticG1ToUV_fst, quarticG1ToUV_snd]; field_simp [hs]; ring

/-- Left-inverse identity $\eta(u(\xi, \eta), v(\xi, \eta)) = \eta$. -/
theorem quarticG1EtaOfUV_quarticG1ToUV (φ ξ η : ℝ) :
    quarticG1EtaOfUV (quarticG1ToUV φ ξ η).1 (quarticG1ToUV φ ξ η).2 = η := by
  rw [quarticG1EtaOfUV_def, quarticG1ToUV_fst, quarticG1ToUV_snd]; ring

@[simp] theorem quarticG1ToUV_ofUV {φ : ℝ} (hs : Real.sin φ ≠ 0) (u v : ℝ) :
    quarticG1ToUV φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) = (u, v) := by
  rw [quarticG1ToUV_def, quarticG1XiOfUV_def, quarticG1EtaOfUV_def]
  ext <;> · field_simp [hs]; ring

/-- The bijection $(\xi, \eta) \simeq (u, v)$ on $\mathbb{R} \times \mathbb{R}$ when
$\sin\varphi \neq 0$. -/
noncomputable def quarticG1UVEquiv {φ : ℝ} (hs : Real.sin φ ≠ 0) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := quarticG1ToUV φ p.1 p.2
  invFun q := (quarticG1XiOfUV φ q.1 q.2, quarticG1EtaOfUV q.1 q.2)
  left_inv p := Prod.ext (quarticG1XiOfUV_quarticG1ToUV hs p.1 p.2)
    (quarticG1EtaOfUV_quarticG1ToUV φ p.1 p.2)
  right_inv q := quarticG1ToUV_ofUV hs q.1 q.2

@[simp, grind =] lemma quarticG1UVEquiv_apply {φ : ℝ} (hs : Real.sin φ ≠ 0) (p : ℝ × ℝ) :
    quarticG1UVEquiv hs p = quarticG1ToUV φ p.1 p.2 := by rfl

@[simp, grind =] lemma quarticG1UVEquiv_symm_apply {φ : ℝ} (hs : Real.sin φ ≠ 0) (q : ℝ × ℝ) :
    (quarticG1UVEquiv hs).symm q = (quarticG1XiOfUV φ q.1 q.2, quarticG1EtaOfUV q.1 q.2) := by
  rfl

/-- Simplified radial error $\psi_{uv}(t, u, v)$ in transformed $(u, v)$ coordinates. -/
noncomputable def quarticG1PsiUV (φ u v t : ℝ) : ℝ :=
  simplifiedRadialError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) t

lemma quarticG1PsiUV_def (φ u v t : ℝ) :
    quarticG1PsiUV φ u v t =
      simplifiedRadialError
        (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) t := by rfl

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

theorem cos_lt_one_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    Real.cos φ < 1 := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hφ₀.le, by linarith [Real.pi_pos]⟩ hφ₀
  simpa using hlt

theorem one_sub_cos_sq_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < 1 - Real.cos φ ^ 2 := by
  have hc0 := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  nlinarith

theorem quarticG1CoeffA2_ofUV {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      (u - 3 * Real.cos φ) ^ 2 / 64 := by
  have hs : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [quarticG1CoeffA2_cos hφ₀.le (by linarith [Real.pi_pos]), quarticG1XiOfUV_def,
    quarticG1EtaOfUV_def]
  field_simp [hs]; ring

theorem quarticG1CoeffA1_ofUV {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      ((Real.cos φ ^ 2 + 1) * (v - u) ^ 2 / 2 -
        8 * Real.cos φ * (1 - Real.cos φ ^ 2) * (v - u) +
        (1 - Real.cos φ ^ 2) *
          (-(u + v) ^ 2 / 2 + 6 * Real.cos φ * (u + v) - 34 * Real.cos φ ^ 2 + 16)) /
        (64 * (1 - Real.cos φ ^ 2)) := by
  have hs : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  have hc2 : 1 - Real.cos φ ^ 2 ≠ 0 := (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  rw [quarticG1CoeffA1_cos hφ₀.le (by linarith [Real.pi_pos]), quarticG1XiOfUV_def,
    quarticG1EtaOfUV_def]
  field_simp [hs, hc2]; rw [hs2]; ring

theorem quarticG1CoeffA0_ofUV {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) =
      ((v + 5 * Real.cos φ) ^ 2 - 64) / 64 := by
  have hs : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [quarticG1CoeffA0_cos hφ₀.le (by linarith [Real.pi_pos]), quarticG1XiOfUV_def,
    quarticG1EtaOfUV_def]
  field_simp [hs]; ring

theorem quarticG1PsiUV_zero {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    quarticG1PsiUV φ u v 0 = ((v + 5 * Real.cos φ) ^ 2 - 64) / 64 := by
  have hs : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  rw [quarticG1PsiUV_def, simplifiedRadialError_quarticG1Curve_zero, quarticG1XiOfUV_def,
    quarticG1EtaOfUV_def]
  field_simp [hs]; ring

theorem deriv_two_quarticG1PsiUV_one {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    deriv (deriv (quarticG1PsiUV φ u v)) 1 =
      (v - u) ^ 2 / (8 * (1 - Real.cos φ ^ 2)) + Real.cos φ * (v + u) - 6 := by
  have hs : Real.sin φ ≠ 0 := (sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  have hc2 : 1 - Real.cos φ ^ 2 ≠ 0 := (one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁).ne'
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linear_combination Real.sin_sq_add_cos_sq φ
  have hfun : quarticG1PsiUV φ u v =
      simplifiedRadialError (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)) :=
    funext (quarticG1PsiUV_def φ u v)
  rw [hfun, iteratedDeriv_two_simplifiedRadialError_quarticG1Curve_one, quarticG1XiOfUV_def,
    quarticG1EtaOfUV_def]
  field_simp [hs, hc2]; rw [hs2]; ring

theorem quarticG1XiOfUV_pos_iff {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    0 < quarticG1XiOfUV φ u v ↔ u < v := by
  have hs : 0 < 8 * Real.sin φ := by linarith [sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁]
  rw [quarticG1XiOfUV_def, div_pos_iff_of_pos_right hs, sub_pos]

theorem eight_le_abs_v_add_five_cos_of_isOuterApprox {φ u v : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (hout : IsOuterApprox (quarticG1Curve φ (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v))) :
    8 ≤ |v + 5 * Real.cos φ| := by
  have h0 : 0 ≤ quarticG1PsiUV φ u v 0 := by
    rw [quarticG1PsiUV_def]; exact (isOuterApprox_def _).mp hout 0 ⟨by norm_num, by norm_num⟩
  rw [quarticG1PsiUV_zero hφ₀ hφ₁] at h0
  exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by rw [sq_abs]; linarith)

/-- Quartic Gröbner coefficient $\alpha_4(c) = c^2(c^2 + 1)$ of $p_1$. -/
def quarticG1Alpha4 (c : ℝ) : ℝ := c ^ 2 * (c ^ 2 + 1)
lemma quarticG1Alpha4_def (c : ℝ) : quarticG1Alpha4 c = c ^ 2 * (c ^ 2 + 1) := by rfl

/-- Cubic Gröbner coefficient $\alpha_3(c)$ of $p_1$. -/
noncomputable def quarticG1Alpha3 (c : ℝ) : ℝ :=
  -8 * (3 + √2) * c ^ 5 + 4 * (4 + 5 * √2) * c ^ 3 + 4 * (4 + 3 * √2) * c
lemma quarticG1Alpha3_def (c : ℝ) :
    quarticG1Alpha3 c =
      -8 * (3 + √2) * c ^ 5 + 4 * (4 + 5 * √2) * c ^ 3 + 4 * (4 + 3 * √2) * c := by rfl

/-- Quadratic Gröbner coefficient $\alpha_2(c)$ of $p_1$. -/
noncomputable def quarticG1Alpha2 (c : ℝ) : ℝ :=
  2 * (125 + 68 * √2) * c ^ 6 - 2 * (229 + 182 * √2) * c ^ 4 +
    4 * (140 + 97 * √2) * c ^ 2 - 4 * (65 + 46 * √2)
lemma quarticG1Alpha2_def (c : ℝ) :
    quarticG1Alpha2 c =
      2 * (125 + 68 * √2) * c ^ 6 - 2 * (229 + 182 * √2) * c ^ 4 +
        4 * (140 + 97 * √2) * c ^ 2 - 4 * (65 + 46 * √2) := by rfl

/-- Linear Gröbner coefficient $\alpha_1(c)$ of $p_1$. -/
noncomputable def quarticG1Alpha1 (c : ℝ) : ℝ :=
  -88 * (14 + 9 * √2) * c ^ 7 + 12 * (116 + 89 * √2) * c ^ 5 -
    84 * (16 + 11 * √2) * c ^ 3 + 4 * (50 + 36 * √2) * c
lemma quarticG1Alpha1_def (c : ℝ) :
    quarticG1Alpha1 c =
      -88 * (14 + 9 * √2) * c ^ 7 + 12 * (116 + 89 * √2) * c ^ 5 -
        84 * (16 + 11 * √2) * c ^ 3 + 4 * (50 + 36 * √2) * c := by rfl

/-- Constant Gröbner coefficient $\alpha_0(c)$ of $p_1$. -/
noncomputable def quarticG1Alpha0 (c : ℝ) : ℝ :=
  5 * (457 + 312 * √2) * c ^ 8 - (1655 + 1236 * √2) * c ^ 6 +
    12 * (16 + 9 * √2) * c ^ 4 + 4 * (163 + 114 * √2) * c ^ 2 + 272 + 192 * √2
lemma quarticG1Alpha0_def (c : ℝ) :
    quarticG1Alpha0 c =
      5 * (457 + 312 * √2) * c ^ 8 - (1655 + 1236 * √2) * c ^ 6 +
        12 * (16 + 9 * √2) * c ^ 4 + 4 * (163 + 114 * √2) * c ^ 2 + 272 + 192 * √2 := by rfl

/-- Elimination polynomial $p_1(c, u) = \frac{1}{1 - c^2}\sum_{i=0}^4 \alpha_i(c) u^i$ for the
equioscillating outer quartic $G^1$ parameter $u$. -/
noncomputable def quarticG1P1 (c u : ℝ) : ℝ :=
  (quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 + quarticG1Alpha2 c * u ^ 2 +
    quarticG1Alpha1 c * u + quarticG1Alpha0 c) / (1 - c ^ 2)
lemma quarticG1P1_def (c u : ℝ) :
    quarticG1P1 c u =
      (quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 + quarticG1Alpha2 c * u ^ 2 +
        quarticG1Alpha1 c * u + quarticG1Alpha0 c) / (1 - c ^ 2) := by rfl

/-- Linear $v$-coefficient $\beta_1(c)$ in the second Gröbner basis polynomial $p_2$. -/
noncomputable def quarticG1Beta1 (c : ℝ) : ℝ :=
  -2 * (4 * c ^ 8 + 4 * (4 + √2) * c ^ 6 - (1 + 6 * √2) * c ^ 4 + 2 * c ^ 2 + 3 + 2 * √2)
lemma quarticG1Beta1_def (c : ℝ) :
    quarticG1Beta1 c =
      -2 * (4 * c ^ 8 + 4 * (4 + √2) * c ^ 6 - (1 + 6 * √2) * c ^ 4 +
        2 * c ^ 2 + 3 + 2 * √2) := by rfl

/-- Residual polynomial $\beta_0(c, u)$ in the second Gröbner basis polynomial $p_2$. -/
noncomputable def quarticG1Beta0 (c u : ℝ) : ℝ :=
  36 * (3 - 2 * √2) * c ^ 9 + 16 * (3 * √2 - 5) * c ^ 8 * u +
    (329 - 198 * √2 + (12 - 8 * √2) * u ^ 2) * c ^ 7 + (142 * √2 - 253) * c ^ 6 * u +
    (169 - 198 * √2 + (55 - 34 * √2) * u ^ 2) * c ^ 5 +
    (174 * √2 - 51 + (2 * √2 - 3) * u ^ 2) * c ^ 4 * u +
    (4 * (43 + 9 * √2) - 5 * (6 * √2 - 7) * u ^ 2) * c ^ 3 -
    (16 * (7 + 3 * √2) * u + (3 - 2 * √2) * u ^ 3) * c ^ 2 +
    2 * (23 + 16 * √2) * u - 4 * c * (10 + 9 * √2 + √2 * u ^ 2)
lemma quarticG1Beta0_def (c u : ℝ) :
    quarticG1Beta0 c u =
      36 * (3 - 2 * √2) * c ^ 9 + 16 * (3 * √2 - 5) * c ^ 8 * u +
        (329 - 198 * √2 + (12 - 8 * √2) * u ^ 2) * c ^ 7 + (142 * √2 - 253) * c ^ 6 * u +
        (169 - 198 * √2 + (55 - 34 * √2) * u ^ 2) * c ^ 5 +
        (174 * √2 - 51 + (2 * √2 - 3) * u ^ 2) * c ^ 4 * u +
        (4 * (43 + 9 * √2) - 5 * (6 * √2 - 7) * u ^ 2) * c ^ 3 -
        (16 * (7 + 3 * √2) * u + (3 - 2 * √2) * u ^ 3) * c ^ 2 +
        2 * (23 + 16 * √2) * u - 4 * c * (10 + 9 * √2 + √2 * u ^ 2) := by rfl

/-- Second Gröbner basis polynomial $p_2(c, u, v) = \frac{\beta_1(c) v + \beta_0(c, u)}{c^2 - 1}$
coupling $v$ linearly to $u$. -/
noncomputable def quarticG1P2 (c u v : ℝ) : ℝ :=
  (quarticG1Beta1 c * v + quarticG1Beta0 c u) / (c ^ 2 - 1)
lemma quarticG1P2_def (c u v : ℝ) :
    quarticG1P2 c u v = (quarticG1Beta1 c * v + quarticG1Beta0 c u) / (c ^ 2 - 1) := by rfl

/-- Constant $k = 2\sqrt{\frac{2\sqrt{2} - 1}{7}}$ parametrizing the upper bound $\tilde{u}(c)$. -/
noncomputable def quarticG1K : ℝ := 2 * √((2 * √2 - 1) / 7)
lemma quarticG1K_def : quarticG1K = 2 * √((2 * √2 - 1) / 7) := by rfl

/-- Quadratic upper-endpoint function $\tilde{u}(c) = k c^2 - (2k - 3)c + k$ for the admissible
root interval of $p_1(c, \cdot)$. -/
noncomputable def quarticG1UTilde (c : ℝ) : ℝ :=
  quarticG1K * c ^ 2 - (2 * quarticG1K - 3) * c + quarticG1K
lemma quarticG1UTilde_def (c : ℝ) :
    quarticG1UTilde c = quarticG1K * c ^ 2 - (2 * quarticG1K - 3) * c + quarticG1K := by rfl

theorem seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < √2 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

theorem one_41_lt_sqrt_two : (141 / 100 : ℝ) < √2 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

theorem sqrt_two_lt_three_halves : √2 < (3 / 2 : ℝ) := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

theorem quarticG1K_sq : quarticG1K ^ 2 = 4 * (2 * √2 - 1) / 7 := by
  rw [quarticG1K_def, mul_pow, Real.sq_sqrt (by linarith [seven_fifths_lt_sqrt_two])]; ring

theorem one_lt_quarticG1K : 1 < quarticG1K := by
  have hpos : 0 ≤ quarticG1K := by rw [quarticG1K_def]; positivity
  have hsq := quarticG1K_sq; nlinarith [seven_fifths_lt_sqrt_two]

theorem quarticG1K_pos : 0 < quarticG1K := lt_trans zero_lt_one one_lt_quarticG1K

theorem quarticG1K_lt_eleven_tenths : quarticG1K < 11 / 10 := by
  have hpos : 0 ≤ quarticG1K := quarticG1K_pos.le
  have hsq := quarticG1K_sq; nlinarith [sqrt_two_lt_three_halves]

theorem quarticG1UTilde_eq (c : ℝ) :
    quarticG1UTilde c = 3 * c + quarticG1K * (1 - c) ^ 2 := by
  rw [quarticG1UTilde_def]; ring

theorem three_mul_lt_quarticG1UTilde {c : ℝ} (hc : c ≠ 1) :
    3 * c < quarticG1UTilde c := by
  rw [quarticG1UTilde_eq]
  linarith [mul_pos quarticG1K_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm))]

theorem quarticG1Beta1_neg (c : ℝ) : quarticG1Beta1 c < 0 := by
  rw [quarticG1Beta1_def]
  have h2 := seven_fifths_lt_sqrt_two; have h3 := sqrt_two_lt_three_halves
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have hc6 : 0 ≤ c ^ 6 := by positivity
  have h4c4 : (1 + 6 * √2) * c ^ 4 ≤ 10 * c ^ 4 := by nlinarith
  have hpow6 : 21 * c ^ 6 ≤ 4 * (4 + √2) * c ^ 6 := by nlinarith
  have hpoly : 0 < 21 * c ^ 6 - 10 * c ^ 4 + 2 * c ^ 2 + 2 := by
    have hsq : 0 ≤ c ^ 2 * (9 * c ^ 2 - 5 / 3) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  have hc8 : 0 ≤ 4 * c ^ 8 := by positivity
  linarith

theorem quarticG1P2_eq_zero_iff {c u v : ℝ} (hc : c ^ 2 ≠ 1) :
    quarticG1P2 c u v = 0 ↔ v = -quarticG1Beta0 c u / quarticG1Beta1 c := by
  have hc' : c ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hc
  have hb1 : quarticG1Beta1 c ≠ 0 := (quarticG1Beta1_neg c).ne
  rw [quarticG1P2_def, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · have hlin := h.resolve_right hc'; field_simp [hb1]; linarith
  · rw [h]; field_simp [hb1]; ring

/-- Numerator polynomial in $(c, u)$ from linear elimination of $v^2$ in the $(u, v)$
equioscillation system. -/
noncomputable def quarticG1VNum (c u : ℝ) : ℝ :=
  16 + (24 * √2 - 22) * c * u + (68 - 36 * √2) * c ^ 2 + (12 - 8 * √2) * c ^ 2 * u ^ 2 +
    (48 * √2 - 80) * c ^ 3 * u + (108 - 72 * √2) * c ^ 4 + (6 - 4 * √2) * u ^ 2

lemma quarticG1VNum_def (c u : ℝ) :
    quarticG1VNum c u =
      16 + (24 * √2 - 22) * c * u + (68 - 36 * √2) * c ^ 2 + (12 - 8 * √2) * c ^ 2 * u ^ 2 +
        (48 * √2 - 80) * c ^ 3 * u + (108 - 72 * √2) * c ^ 4 + (6 - 4 * √2) * u ^ 2 := by rfl

/-- Denominator polynomial $2(u + c + 4c^3)$ from linear elimination of $v^2$ in the $(u, v)$
equioscillation system. -/
def quarticG1VDen (c u : ℝ) : ℝ := 2 * (u + c + 4 * c ^ 3)

lemma quarticG1VDen_def (c u : ℝ) : quarticG1VDen c u = 2 * (u + c + 4 * c ^ 3) := by rfl

/-- Numerator $\sum_{i=0}^4 \alpha_i(c) u^i$ of the quartic Gröbner polynomial $p_1(c, u)$. -/
noncomputable def quarticG1P1Num (c u : ℝ) : ℝ :=
  quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 + quarticG1Alpha2 c * u ^ 2 +
    quarticG1Alpha1 c * u + quarticG1Alpha0 c

lemma quarticG1P1Num_def (c u : ℝ) :
    quarticG1P1Num c u =
      quarticG1Alpha4 c * u ^ 4 + quarticG1Alpha3 c * u ^ 3 + quarticG1Alpha2 c * u ^ 2 +
        quarticG1Alpha1 c * u + quarticG1Alpha0 c := by rfl

lemma quarticG1P1_eq_div (c u : ℝ) :
    quarticG1P1 c u = quarticG1P1Num c u / (1 - c ^ 2) := by rfl

lemma quarticG1VNum_at_sing_pos (c : ℝ) :
    0 < quarticG1VNum c (-c - 4 * c ^ 3) := by
  have hid : quarticG1VNum c (-c - 4 * c ^ 3) =
      16 + (96 - 64 * √2) * c ^ 2 + (336 - 256 * √2) * c ^ 4 +
        (512 - 320 * √2) * c ^ 6 + (192 - 128 * √2) * c ^ 8 := by
    dsimp [quarticG1VNum]; ring
  rw [hid]
  have h3 := sqrt_two_lt_three_halves
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have hc6 : 0 ≤ c ^ 6 := by positivity
  have hc8 : 0 ≤ c ^ 8 := by positivity
  have h96 : 0 ≤ (96 - 64 * √2) * c ^ 2 := by nlinarith
  have h512 : 32 * c ^ 6 ≤ (512 - 320 * √2) * c ^ 6 := by nlinarith
  have h336 : -48 * c ^ 4 ≤ (336 - 256 * √2) * c ^ 4 := by nlinarith
  have h192 : 0 ≤ (192 - 128 * √2) * c ^ 8 := by nlinarith
  by_cases h1 : c ^ 2 = 1
  · have hc4_eq : c ^ 4 = 1 := by linear_combination (c ^ 2 + 1) * h1
    have hc6_eq : c ^ 6 = 1 := by linear_combination (c ^ 4 + c ^ 2 + 1) * h1
    have hc8_eq : c ^ 8 = 1 := by linear_combination (c ^ 6 + c ^ 4 + c ^ 2 + 1) * h1
    rw [h1, hc4_eq, hc6_eq, hc8_eq]; linarith
  · have hpos : 0 < 16 * (c ^ 2 - 1) ^ 2 * (2 * c ^ 2 + 1) := by
      have hne : c ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1; positivity
    have hid2 : 16 - 48 * c ^ 4 + 32 * c ^ 6 = 16 * (c ^ 2 - 1) ^ 2 * (2 * c ^ 2 + 1) := by ring
    linarith

lemma quarticG1P1Num_at_sing_pos (c : ℝ) :
    0 < quarticG1P1Num c (-c - 4 * c ^ 3) := by
  have hid : quarticG1P1Num c (-c - 4 * c ^ 3) =
      (272 + 192 * √2) + (192 + 128 * √2) * c ^ 2 - (800 + 640 * √2) * c ^ 4 +
        (1984 + 1024 * √2) * c ^ 6 + (2576 + 704 * √2) * c ^ 8 -
        (1792 + 3200 * √2) * c ^ 10 + (4480 + 1280 * √2) * c ^ 12 +
        (2048 + 512 * √2) * c ^ 14 + 256 * c ^ 16 := by
    dsimp [quarticG1P1Num, quarticG1Alpha4, quarticG1Alpha3, quarticG1Alpha2,
      quarticG1Alpha1, quarticG1Alpha0]; ring
  rw [hid]
  have h2 := seven_fifths_lt_sqrt_two; have h3 := sqrt_two_lt_three_halves
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have hc6 : 0 ≤ c ^ 6 := by positivity
  have hc8 : 0 ≤ c ^ 8 := by positivity
  have hc10 : 0 ≤ c ^ 10 := by positivity
  have hc12 : 0 ≤ c ^ 12 := by positivity
  have hc14 : 0 ≤ c ^ 14 := by positivity
  have hc16 : 0 ≤ c ^ 16 := by positivity
  have b4 : -1760 * c ^ 4 ≤ -(800 + 640 * √2) * c ^ 4 := by nlinarith
  have b6 : 3417 * c ^ 6 ≤ (1984 + 1024 * √2) * c ^ 6 := by nlinarith
  have b8 : 3561 * c ^ 8 ≤ (2576 + 704 * √2) * c ^ 8 := by nlinarith
  have b10 : -6592 * c ^ 10 ≤ -(1792 + 3200 * √2) * c ^ 10 := by nlinarith
  have b12 : 6272 * c ^ 12 ≤ (4480 + 1280 * √2) * c ^ 12 :=
    mul_le_mul_of_nonneg_right (by linarith) hc12
  have hsq : 0 < 540 - 1760 * c ^ 4 + 3417 * c ^ 6 + 3561 * c ^ 8 - 6592 * c ^ 10 +
      6272 * c ^ 12 := by
    have s1 : 0 ≤ (42 * c ^ 2 - 21) ^ 2 := sq_nonneg _
    have s2 : 0 ≤ c ^ 6 * (81 * c ^ 3 - 41 * c ^ 2) ^ 2 := by positivity
    nlinarith
  have h0 : 540 ≤ 272 + 192 * √2 := by linarith
  have h2_nn : 0 ≤ (192 + 128 * √2) * c ^ 2 := by positivity
  have h14_nn : 0 ≤ (2048 + 512 * √2) * c ^ 14 := by positivity
  nlinarith

lemma groebner_lin_elim_id (c u v : ℝ) :
    2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
      ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
        (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) +
      c ^ 2 * ((u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64)) =
      quarticG1VNum c u - quarticG1VDen c u * v := by
  rw [chebQuarticNode_def]; dsimp [quarticG1VNum, quarticG1VDen]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 4 * c ^ 2 * (u - 3 * c) ^ 2 * hsq

private lemma groebner_eqB_hom_id (c u : ℝ) :
    (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 * quarticG1VDen c u ^ 2 -
      ((quarticG1VNum c u + 5 * c * quarticG1VDen c u) ^ 2 - 64 * quarticG1VDen c u ^ 2) =
      -16 * (17 - 12 * √2) * quarticG1P1Num c u := by
  rw [chebQuarticNode_def]
  dsimp [quarticG1VNum, quarticG1VDen, quarticG1P1Num, quarticG1Alpha4, quarticG1Alpha3,
    quarticG1Alpha2, quarticG1Alpha1, quarticG1Alpha0]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (-(36864) + 35328 * u ^ 2 - 27648 * c * u - 2176 * c * u ^ 3 -
    87552 * c ^ 2 - 75392 * c ^ 2 * u ^ 2 - 64 * c ^ 2 * u ^ 4 + 179328 * c ^ 3 * u -
    2944 * c ^ 3 * u ^ 3 - 21888 * c ^ 4 + 65792 * c ^ 4 * u ^ 2 - 64 * c ^ 4 * u ^ 4 -
    197760 * c ^ 5 * u + 2304 * c ^ 5 * u ^ 3 + 233280 * c ^ 6 - 29312 * c ^ 6 * u ^ 2 +
    157440 * c ^ 7 * u - 302400 * c ^ 8) * hsq

private lemma groebner_p2_elim_id (c u : ℝ) :
    -quarticG1Beta0 c u * quarticG1VDen c u - quarticG1VNum c u * quarticG1Beta1 c =
      (6 - 4 * √2) * quarticG1P1Num c u := by
  dsimp [quarticG1Beta0, quarticG1Beta1, quarticG1VNum, quarticG1VDen, quarticG1P1Num,
    quarticG1Alpha4, quarticG1Alpha3, quarticG1Alpha2, quarticG1Alpha1, quarticG1Alpha0]
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (768 - 752 * u ^ 2 + 672 * c * u + 48 * c * u ^ 3 + 1680 * c ^ 2 +
    1520 * c ^ 2 * u ^ 2 - 3504 * c ^ 3 * u + 80 * c ^ 3 * u ^ 3 + 144 * c ^ 4 -
    1408 * c ^ 4 * u ^ 2 + 3984 * c ^ 5 * u - 32 * c ^ 5 * u ^ 3 - 4512 * c ^ 6 +
    608 * c ^ 6 * u ^ 2 - 3552 * c ^ 7 * u + 6816 * c ^ 8 - 64 * c ^ 8 * u ^ 2 +
    384 * c ^ 9 * u - 576 * c ^ 10) * hsq

theorem quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_quad {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    (quarticG1PsiUV φ u v (√2 - 1) = 0 ∧ deriv (quarticG1PsiUV φ u v) (√2 - 1) = 0) ↔
      (2 * quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) *
          chebQuarticNode +
        quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) = 0 ∧
      quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) *
          chebQuarticNode ^ 2 -
        quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v) = 0) := by
  let a₂ := quarticG1CoeffA2 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)
  let a₁ := quarticG1CoeffA1 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)
  let a₀ := quarticG1CoeffA0 (Real.cos φ) (quarticG1XiOfUV φ u v) (quarticG1EtaOfUV u v)
  let t₀ : ℝ := √2 - 1
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [seven_fifths_lt_sqrt_two]
  have ht₀_lt_one : t₀ < 1 := by dsimp [t₀]; linarith [sqrt_two_lt_three_halves]
  have hfac_ne : (t₀ ^ 2 - 1) ^ 2 ≠ 0 := by apply pow_ne_zero; nlinarith
  have h4t_ne : (t₀ ^ 2 - 1) ^ 2 * (2 * t₀) ≠ 0 := mul_ne_zero hfac_ne (by positivity)
  have ht₀_sq : t₀ ^ 2 = chebQuarticNode := chebQuarticNode_eq_sq.symm
  have hfun : quarticG1PsiUV φ u v = fun s ↦ (s ^ 2 - 1) ^ 2 * evalQuadAt a₂ a₁ a₀ (s ^ 2) := by
    funext s
    rw [quarticG1PsiUV_def, simplifiedRadialError_quarticG1Curve hφ₀.le (by linarith [Real.pi_pos])]
  have hval : quarticG1PsiUV φ u v t₀ = (t₀ ^ 2 - 1) ^ 2 * evalQuadAt a₂ a₁ a₀ chebQuarticNode := by
    rw [hfun]; dsimp only; rw [ht₀_sq]
  have hder : deriv (quarticG1PsiUV φ u v) t₀ =
      4 * t₀ * (t₀ ^ 2 - 1) * evalQuadAt a₂ a₁ a₀ chebQuarticNode +
        (t₀ ^ 2 - 1) ^ 2 * (2 * t₀) * (2 * a₂ * chebQuarticNode + a₁) := by
    rw [hfun, (hasDerivAt_sq_sub_one_sq_evalQuadAt a₂ a₁ a₀ t₀).deriv]
    have hpow4 : 4 * a₂ * t₀ ^ 3 + 2 * a₁ * t₀ = (2 * t₀) * (2 * a₂ * t₀ ^ 2 + a₁) := by ring
    rw [hpow4, ht₀_sq]; ring
  rw [hval, hder]
  constructor
  · rintro ⟨hv0, hd0⟩
    have hev := (mul_eq_zero.mp hv0).resolve_left hfac_ne
    rw [hev, mul_zero, zero_add] at hd0
    have ha := (mul_eq_zero.mp hd0).resolve_left h4t_ne
    rw [evalQuadAt_def] at hev; exact ⟨ha, by linear_combination -hev + chebQuarticNode * ha⟩
  · rintro ⟨ha, hb⟩
    have hev : evalQuadAt a₂ a₁ a₀ chebQuarticNode = 0 := by
      rw [evalQuadAt_def]; linear_combination chebQuarticNode * ha - hb
    rw [hev, ha]; simp

theorem quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_p1_p2 {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (u v : ℝ) :
    (quarticG1PsiUV φ u v (√2 - 1) = 0 ∧ deriv (quarticG1PsiUV φ u v) (√2 - 1) = 0) ↔
      (quarticG1P1 (Real.cos φ) u = 0 ∧ quarticG1P2 (Real.cos φ) u v = 0) := by
  let c : ℝ := Real.cos φ
  have hc2_pos := one_sub_cos_sq_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2_ne : 1 - c ^ 2 ≠ 0 := hc2_pos.ne'
  have hc2_ne' : c ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
  have h17_ne : (-16 : ℝ) * (17 - 12 * √2) ≠ 0 := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    intro h0; have h17 := (mul_eq_zero.mp h0).resolve_left (by norm_num); nlinarith
  have hb1_ne : quarticG1Beta1 c ≠ 0 := (quarticG1Beta1_neg c).ne
  rw [quarticG1PsiUV_eq_zero_and_deriv_eq_zero_iff_quad hφ₀ hφ₁,
    quarticG1CoeffA2_ofUV hφ₀ hφ₁, quarticG1CoeffA1_ofUV hφ₀ hφ₁, quarticG1CoeffA0_ofUV hφ₀ hφ₁]
  have heqA : (2 * ((u - 3 * c) ^ 2 / 64) * chebQuarticNode +
      ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
        (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) /
        (64 * (1 - c ^ 2)) = 0) ↔
      2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
        ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
          (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) = 0 := by
    constructor
    · intro h; have hm := congrArg (· * (64 * (1 - c ^ 2))) h
      rw [zero_mul] at hm; convert hm using 1; field_simp [hc2_ne]
    · intro h
      have h' : (2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
          ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
            (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16))) /
          (64 * (1 - c ^ 2)) = 0 := by rw [h, zero_div]
      convert h' using 1; field_simp [hc2_ne]
  have heqB : ((u - 3 * c) ^ 2 / 64 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64) / 64 = 0) ↔
      (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64) = 0 := by
    constructor <;> intro h <;> linarith
  have hp1_iff : quarticG1P1 c u = 0 ↔ quarticG1P1Num c u = 0 := by
    rw [quarticG1P1_def, div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right hc2_ne, fun h ↦ Or.inl h⟩
  have hp2_iff : quarticG1P2 c u v = 0 ↔ quarticG1Beta1 c * v + quarticG1Beta0 c u = 0 := by
    rw [quarticG1P2_def, div_eq_zero_iff]; exact ⟨fun h ↦ h.resolve_right hc2_ne', fun h ↦ Or.inl h⟩
  rw [heqA, heqB, hp1_iff, hp2_iff]
  have hlin := groebner_lin_elim_id c u v
  have hhom := groebner_eqB_hom_id c u
  have hp2e := groebner_p2_elim_id c u
  constructor
  · rintro ⟨hA, hB⟩
    have hv_eq : quarticG1VDen c u * v = quarticG1VNum c u := by
      have hid : 2 * (u - 3 * c) ^ 2 * (1 - c ^ 2) * chebQuarticNode +
          ((c ^ 2 + 1) * (v - u) ^ 2 / 2 - 8 * c * (1 - c ^ 2) * (v - u) +
            (1 - c ^ 2) * (-(u + v) ^ 2 / 2 + 6 * c * (u + v) - 34 * c ^ 2 + 16)) +
          c ^ 2 * ((u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64)) = 0 := by
        rw [hA, hB]; ring
      rw [hlin] at hid; linarith
    have hden_ne : quarticG1VDen c u ≠ 0 := fun hden0 ↦ by
      have hsing : u = -c - 4 * c ^ 3 := by dsimp [quarticG1VDen] at hden0; linarith
      rw [hsing] at hv_eq hden0; rw [hden0, zero_mul] at hv_eq
      exact (quarticG1VNum_at_sing_pos c).ne hv_eq
    have hp1_mul : -16 * (17 - 12 * √2) * quarticG1P1Num c u = 0 := by
      have hhom' := hhom; rw [← hv_eq] at hhom'
      have hB' : (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 * quarticG1VDen c u ^ 2 -
          ((quarticG1VDen c u * v + 5 * c * quarticG1VDen c u) ^ 2 -
            64 * quarticG1VDen c u ^ 2) = 0 := by linear_combination quarticG1VDen c u ^ 2 * hB
      rw [hB'] at hhom'; exact hhom'.symm
    have hp1 := (mul_eq_zero.mp hp1_mul).resolve_left h17_ne
    have hp2_mul : quarticG1VDen c u * (quarticG1Beta1 c * v + quarticG1Beta0 c u) = 0 := by
      have hp2e' : -quarticG1Beta0 c u * quarticG1VDen c u - quarticG1VNum c u * quarticG1Beta1 c =
          0 := by rw [hp2e, hp1, mul_zero]
      rw [← hv_eq] at hp2e'; linear_combination -hp2e'
    exact ⟨hp1, (mul_eq_zero.mp hp2_mul).resolve_left hden_ne⟩
  · rintro ⟨hp1, hp2⟩
    have hden_ne : quarticG1VDen c u ≠ 0 := fun hden0 ↦ by
      have hsing : u = -c - 4 * c ^ 3 := by dsimp [quarticG1VDen] at hden0; linarith
      rw [hsing] at hp1; exact (quarticG1P1Num_at_sing_pos c).ne' hp1
    have hv_mul : quarticG1Beta1 c * (quarticG1VDen c u * v - quarticG1VNum c u) = 0 := by
      have hp2e' : -quarticG1Beta0 c u * quarticG1VDen c u - quarticG1VNum c u * quarticG1Beta1 c =
          0 := by rw [hp2e, hp1, mul_zero]
      linear_combination quarticG1VDen c u * hp2 + hp2e'
    have hv_eq : quarticG1VDen c u * v = quarticG1VNum c u := by
      linarith [(mul_eq_zero.mp hv_mul).resolve_left hb1_ne]
    have hhom' : (u - 3 * c) ^ 2 * chebQuarticNode ^ 2 * quarticG1VDen c u ^ 2 -
        ((quarticG1VNum c u + 5 * c * quarticG1VDen c u) ^ 2 - 64 * quarticG1VDen c u ^ 2) = 0 := by
      rw [hhom, hp1, mul_zero]
    rw [← hv_eq] at hhom'
    have hB_mul : quarticG1VDen c u ^ 2 *
        ((u - 3 * c) ^ 2 * chebQuarticNode ^ 2 - ((v + 5 * c) ^ 2 - 64)) = 0 := by
      linear_combination hhom'
    have hB := (mul_eq_zero.mp hB_mul).resolve_left (pow_ne_zero 2 hden_ne)
    exact ⟨by linear_combination hlin - c ^ 2 * hB - hv_eq, hB⟩

end QuarticG1UVSystem

end Papers.arxiv_2401_09129
