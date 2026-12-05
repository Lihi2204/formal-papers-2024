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
# Optimal Cubic $G^1$ Circular Arc Approximants

This module formalizes Section 4 of Ada Šadl Praprotnik, Aleš Vavpetič, and
Emil Žagar, *Optimal one-sided approximants of circular arc* (`arXiv:2401.09129v1`):

1. **Abscissa-symmetric cubic $G^1$ Bézier family**: the four-point control polygon
   `Papers.arxiv_2401_09129.cubicG1Control` and parametric cubic curve
   `Papers.arxiv_2401_09129.cubicG1Curve` for half-angle $\varphi$ and free tangent-length
   parameter $\xi$, together with smoothness, abscissa symmetry, injectivity in $\xi$, and
   equivalence with the class of abscissa-symmetric degree-at-most-$3$ $G^1$ circular arc
   approximants.
2. **Degree-six simplified radial error and parameter monotonicity**: exact trigonometric and
   cosine-form expansions of `Papers.arxiv_2401_09129.simplifiedRadialError (cubicG1Curve φ ξ) t`,
   center evaluation at $t = 0$, first and second boundary derivatives at $t = \pm 1$, and strict
   monotonicity of $\xi \mapsto \psi(t, \xi)$ on $[0, \infty)$ and $(0, \infty)$ for every
   $t \in (-1, 1)$ and $0 < \varphi \le \pi / 2$.
3. **Optimal outer cubic $G^1$ approximant**: the explicit parameter
   $\xi^\land = \frac{4\sqrt{1 - c^2}}{3(1 + c)}$ (`Papers.arxiv_2401_09129.cubicG1OuterXi`),
   unique positive root characterization of $\psi(0, \xi) = 0$, outer-approximant threshold
   `IsOuterApprox (cubicG1Curve φ ξ) ↔ cubicG1OuterXi φ ≤ ξ`, exact Chebyshev outer profile and
   uniform errors (`maxSimplifiedError`, `maxRadialError`, `arcHausdorffDist`), and strict global
   optimality at both the parameter and curve levels.
4. **Optimal inner cubic $G^1$ approximant**: the explicit parameter
   $\xi^\lor = \frac{2}{3}\sqrt{1 - c^2}(\sqrt{3 + c^2} - c)$
   (`Papers.arxiv_2401_09129.cubicG1InnerXi`), unique positive root characterization of
   $\psi''(\pm 1, \xi) = 0$, inner-approximant threshold `IsInnerApprox (cubicG1Curve φ ξ) ↔ ξ ≤
   cubicG1InnerXi φ`, exact $(1 - t^2)^3$ profile and uniform errors (`maxSimplifiedError`,
   `maxRadialError`, `arcHausdorffDist`), and strict global optimality at both the parameter and
   curve levels.

## Main declarations

- Control polygon and Bézier curve:
  `Papers.arxiv_2401_09129.cubicG1Control`, `Papers.arxiv_2401_09129.cubicG1Control_def`,
  `Papers.arxiv_2401_09129.cubicG1Control_zero`, `Papers.arxiv_2401_09129.cubicG1Control_one`,
  `Papers.arxiv_2401_09129.cubicG1Control_two`, `Papers.arxiv_2401_09129.cubicG1Control_three`,
  `Papers.arxiv_2401_09129.cubicG1Control_one_eq_add_smul`,
  `Papers.arxiv_2401_09129.cubicG1Control_two_eq_add_smul`,
  `Papers.arxiv_2401_09129.cubicG1Curve`, `Papers.arxiv_2401_09129.cubicG1Curve_def`,
  `Papers.arxiv_2401_09129.cubicG1Curve_apply`, `Papers.arxiv_2401_09129.cubicG1Curve_neg_one`,
  `Papers.arxiv_2401_09129.cubicG1Curve_one`,
  `Papers.arxiv_2401_09129.deriv_cubicG1Curve_neg_one`,
  `Papers.arxiv_2401_09129.deriv_cubicG1Curve_one`,
  `Papers.arxiv_2401_09129.contDiff_cubicG1Curve`,
  `Papers.arxiv_2401_09129.differentiable_cubicG1Curve`,
  `Papers.arxiv_2401_09129.continuous_cubicG1Curve`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_cubicG1Curve`,
  `Papers.arxiv_2401_09129.isAbscissaSymmetric_cubicG1Curve`,
  `Papers.arxiv_2401_09129.isG0ArcApprox_cubicG1Curve`,
  `Papers.arxiv_2401_09129.cubicG1Curve_eq_iff`,
  `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG1Curve`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG1Curve_iff`,
  `arcHausdorffDist_cubicG1Curve_eq_maxRadialError_of_mul_cos_le_sin`.
- Degree-six simplified radial error, boundary jets, and monotonicity:
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_sin_cos`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_eq_sq_mul`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_zero`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_zero_cos`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG1Curve_one`,
  `Papers.arxiv_2401_09129.deriv_simplifiedRadialError_cubicG1Curve_neg_one`,
  `Papers.arxiv_2401_09129.deriv_two_simplifiedRadialError_cubicG1Curve_one`,
  `Papers.arxiv_2401_09129.deriv_two_simplifiedRadialError_cubicG1Curve_neg_one`,
  `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici`,
  `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_cubicG1Curve_Ioi`.
- Optimal outer cubic $G^1$ approximant:
  `Papers.arxiv_2401_09129.cubicG1OuterXi`, `Papers.arxiv_2401_09129.cubicG1OuterXi_def`,
  `Papers.arxiv_2401_09129.cubicG1OuterXi_eq_sin_cos`,
  `Papers.arxiv_2401_09129.cubicG1OuterXi_pos`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Outer_zero`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_zero_eq_zero_and_pos_iff`,
  `existsUnique_pos_simplifiedRadialError_cubicG1Curve_zero_eq_zero`,
  `Papers.arxiv_2401_09129.isOuterApprox_cubicG1Curve_iff_zero_nonneg`,
  `Papers.arxiv_2401_09129.isOuterApprox_cubicG1Curve_iff`,
  `Papers.arxiv_2401_09129.isOuterApprox_cubicG1Outer`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG1Outer`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Outer`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG1Outer`,
  `Papers.arxiv_2401_09129.maxRadialError_cubicG1Outer`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_cubicG1Outer`,
  `Papers.arxiv_2401_09129.cubicG1Outer_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.cubicG1Outer_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.cubicG1Outer_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.cubicG1Outer_unique_optimal_curve`.
- Optimal inner cubic $G^1$ approximant:
  `Papers.arxiv_2401_09129.cubicG1InnerXi`, `Papers.arxiv_2401_09129.cubicG1InnerXi_def`,
  `Papers.arxiv_2401_09129.cubicG1InnerXi_eq_sin_cos`,
  `Papers.arxiv_2401_09129.cubicG1InnerXi_pos`,
  `Papers.arxiv_2401_09129.deriv_two_simplifiedRadialError_cubicG1Inner_one`,
  `Papers.arxiv_2401_09129.deriv_two_simplifiedRadialError_cubicG1Inner_neg_one`,
  `deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero_and_pos_iff`,
  `deriv_two_simplifiedRadialError_cubicG1Curve_neg_one_eq_zero_and_pos_iff`,
  `existsUnique_pos_deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero`,
  `Papers.arxiv_2401_09129.isInnerApprox_cubicG1Curve_iff_deriv_two_one_nonpos`,
  `Papers.arxiv_2401_09129.isInnerApprox_cubicG1Curve_iff`,
  `Papers.arxiv_2401_09129.isInnerApprox_cubicG1Inner`,
  `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG1Inner`,
  `Papers.arxiv_2401_09129.cubicG1InnerXi_lt_cubicG1OuterXi`,
  `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Inner`,
  `Papers.arxiv_2401_09129.cubicG1Inner_lead_const_eq`,
  `Papers.arxiv_2401_09129.cubicG1Inner_lead_const_eq_div`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG1Inner_eq_neg_zero`,
  `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG1Inner`,
  `Papers.arxiv_2401_09129.maxRadialError_cubicG1Inner`,
  `Papers.arxiv_2401_09129.arcHausdorffDist_cubicG1Inner`,
  `Papers.arxiv_2401_09129.cubicG1Inner_strictly_optimal_simplified`,
  `Papers.arxiv_2401_09129.cubicG1Inner_strictly_optimal_radial`,
  `Papers.arxiv_2401_09129.cubicG1Inner_strictly_optimal_hausdorff`,
  `Papers.arxiv_2401_09129.cubicG1Inner_unique_optimal_curve`.

## Source correspondence

- `\label{sec:G31}` (Section 4, lines 227–251):
  - Control polygon $\mathbf{b}_0, \mathbf{b}_1, \mathbf{b}_2, \mathbf{b}_3$ and $G^1$ boundary
    interpolation (lines 230–235): `Papers.arxiv_2401_09129.cubicG1Control`,
    `Papers.arxiv_2401_09129.cubicG1Curve`,
    `Papers.arxiv_2401_09129.isG1ArcApprox_cubicG1Curve`,
    `Papers.arxiv_2401_09129.isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve`.
  - Degree-six simplified radial error $\psi(t, \xi)$ and strict monotonicity in $\xi$ on
    $(-1, 1)$ for $0 \le c < 1$ (lines 235–245):
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve`,
    `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici`,
    `Papers.arxiv_2401_09129.strictMonoOn_simplifiedRadialError_cubicG1Curve_Ioi`.
  - Optimal outer parameter $\xi^\land = \frac{4\sqrt{1 - c^2}}{3(1 + c)}$ via $\psi(0, \xi^\land)
    = 0$ and global optimality (lines 245–247): `Papers.arxiv_2401_09129.cubicG1OuterXi`,
    `Papers.arxiv_2401_09129.simplifiedRadialError_cubicG1Curve_zero_eq_zero_and_pos_iff`,
    `Papers.arxiv_2401_09129.isOuterApprox_cubicG1Curve_iff`,
    `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG1Outer`,
    `Papers.arxiv_2401_09129.cubicG1Outer_unique_optimal_curve`.
  - Optimal inner parameter $\xi^\lor = \frac{2}{3}\sqrt{1 - c^2}(\sqrt{3 + c^2} - c)$ via triple
    boundary zeros $\psi''(\pm 1, \xi^\lor) = 0$ and global optimality (lines 248–251):
    `Papers.arxiv_2401_09129.cubicG1InnerXi`,
    `deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero_and_pos_iff`,
    `Papers.arxiv_2401_09129.isInnerApprox_cubicG1Curve_iff`,
    `Papers.arxiv_2401_09129.maxSimplifiedError_cubicG1Inner`,
    `Papers.arxiv_2401_09129.cubicG1Inner_unique_optimal_curve`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff

namespace Papers.arxiv_2401_09129

/-! ### 1. Cubic $G^1$ Bézier control polygon, curve, and geometric continuity -/

section CubicG1Curve

/-- The four control points of an abscissa-symmetric cubic $G^1$ circular arc approximant for
half-angle $\varphi$ and parameter $\xi$:
$\mathbf{b}_0 = (\cos\varphi, -\sin\varphi)$,
$\mathbf{b}_1 = (\cos\varphi + \xi\sin\varphi, -\sin\varphi + \xi\cos\varphi)$,
$\mathbf{b}_2 = (\cos\varphi + \xi\sin\varphi, \sin\varphi - \xi\cos\varphi)$, and
$\mathbf{b}_3 = (\cos\varphi, \sin\varphi)$. -/
noncomputable def cubicG1Control (φ ξ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint (Real.cos φ) (-Real.sin φ),
    planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
    planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
    planarPoint (Real.cos φ) (Real.sin φ)]

/-- Definitional unfolding of `Papers.arxiv_2401_09129.cubicG1Control`. -/
lemma cubicG1Control_def (φ ξ : ℝ) :
    cubicG1Control φ ξ =
      ![planarPoint (Real.cos φ) (-Real.sin φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ),
        planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ),
        planarPoint (Real.cos φ) (Real.sin φ)] := by
  rfl

/-- Zeroth control point $\mathbf{b}_0 = (\cos\varphi, -\sin\varphi)$ of `cubicG1Control`. -/
@[simp, grind =]
lemma cubicG1Control_zero (φ ξ : ℝ) :
    cubicG1Control φ ξ 0 = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rfl

/-- First control point
$\mathbf{b}_1 = (\cos\varphi + \xi\sin\varphi, -\sin\varphi + \xi\cos\varphi)$ of
`cubicG1Control`. -/
@[simp, grind =]
lemma cubicG1Control_one (φ ξ : ℝ) :
    cubicG1Control φ ξ 1 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (-Real.sin φ + ξ * Real.cos φ) := by
  rfl

/-- Second control point
$\mathbf{b}_2 = (\cos\varphi + \xi\sin\varphi, \sin\varphi - \xi\cos\varphi)$ of
`cubicG1Control`. -/
@[simp, grind =]
lemma cubicG1Control_two (φ ξ : ℝ) :
    cubicG1Control φ ξ 2 =
      planarPoint (Real.cos φ + ξ * Real.sin φ) (Real.sin φ - ξ * Real.cos φ) := by
  rfl

/-- Third control point $\mathbf{b}_3 = (\cos\varphi, \sin\varphi)$ of `cubicG1Control`. -/
@[simp, grind =]
lemma cubicG1Control_three (φ ξ : ℝ) :
    cubicG1Control φ ξ 3 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rfl

/-- Tangent-displacement decomposition $\mathbf{b}_1 = (\cos\varphi, -\sin\varphi) +
\xi(\sin\varphi, \cos\varphi)$ of the first interior control point. -/
theorem cubicG1Control_one_eq_add_smul (φ ξ : ℝ) :
    cubicG1Control φ ξ 1 =
      planarPoint (Real.cos φ) (-Real.sin φ) + ξ • planarPoint (Real.sin φ) (Real.cos φ) := by
  rw [cubicG1Control_one, planarPoint_smul, planarPoint_add]

/-- Tangent-displacement decomposition $\mathbf{b}_2 = (\cos\varphi, \sin\varphi) +
\xi(\sin\varphi, -\cos\varphi)$ of the second interior control point. -/
theorem cubicG1Control_two_eq_add_smul (φ ξ : ℝ) :
    cubicG1Control φ ξ 2 =
      planarPoint (Real.cos φ) (Real.sin φ) + ξ • planarPoint (Real.sin φ) (-Real.cos φ) := by
  rw [cubicG1Control_two, planarPoint_smul, planarPoint_add, planarPoint_ext_iff]
  exact ⟨rfl, by ring⟩

/-- The abscissa-symmetric cubic $G^1$ Bézier curve associated with half-angle $\varphi$ and
parameter $\xi$. -/
noncomputable def cubicG1Curve (φ ξ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  bezierCurve (cubicG1Control φ ξ)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.cubicG1Curve`. -/
lemma cubicG1Curve_def (φ ξ : ℝ) :
    cubicG1Curve φ ξ = bezierCurve (cubicG1Control φ ξ) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2401_09129.cubicG1Curve` as a Bézier curve. -/
lemma cubicG1Curve_apply (φ ξ t : ℝ) :
    cubicG1Curve φ ξ t = bezierCurve (cubicG1Control φ ξ) t := by
  rfl

/-- Left endpoint value `cubicG1Curve φ ξ (-1) = (cos φ, -sin φ)`. -/
@[simp, grind =]
theorem cubicG1Curve_neg_one (φ ξ : ℝ) :
    cubicG1Curve φ ξ (-1) = planarPoint (Real.cos φ) (-Real.sin φ) := by
  rw [cubicG1Curve_def, bezierCurve_neg_one, cubicG1Control_zero]

/-- Right endpoint value `cubicG1Curve φ ξ 1 = (cos φ, sin φ)`. -/
@[simp, grind =]
theorem cubicG1Curve_one (φ ξ : ℝ) :
    cubicG1Curve φ ξ 1 = planarPoint (Real.cos φ) (Real.sin φ) := by
  rw [cubicG1Curve_def, bezierCurve_one]
  rfl

/-- Left endpoint velocity $\mathbf{p}'(-1) = \frac{3}{2}\xi(\sin\varphi, \cos\varphi)$ of
`cubicG1Curve φ ξ`. -/
theorem deriv_cubicG1Curve_neg_one (φ ξ : ℝ) :
    deriv (cubicG1Curve φ ξ) (-1) =
      ((3 / 2 : ℝ) * ξ) • planarPoint (Real.sin φ) (Real.cos φ) := by
  rw [cubicG1Curve_def, deriv_bezierCurve_three_neg_one, cubicG1Control_one, cubicG1Control_zero,
    planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
  constructor <;> ring

/-- Right endpoint velocity $\mathbf{p}'(1) = \frac{3}{2}\xi(-\sin\varphi, \cos\varphi)$ of
`cubicG1Curve φ ξ`. -/
theorem deriv_cubicG1Curve_one (φ ξ : ℝ) :
    deriv (cubicG1Curve φ ξ) 1 =
      ((3 / 2 : ℝ) * ξ) • planarPoint (-Real.sin φ) (Real.cos φ) := by
  rw [cubicG1Curve_def, deriv_bezierCurve_three_one, cubicG1Control_three, cubicG1Control_two,
    planarPoint_sub, planarPoint_smul, planarPoint_smul, planarPoint_ext_iff]
  constructor <;> ring

/-- `cubicG1Curve φ ξ` is $C^k$-smooth for every $k \in \mathbb{N}_\infty^\omega$. -/
@[fun_prop]
theorem contDiff_cubicG1Curve {k : WithTop ℕ∞} (φ ξ : ℝ) :
    ContDiff ℝ k (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def]
  exact contDiff_bezierCurve _

/-- `cubicG1Curve φ ξ` is everywhere differentiable on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_cubicG1Curve (φ ξ : ℝ) :
    Differentiable ℝ (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def]
  exact differentiable_bezierCurve _

/-- `cubicG1Curve φ ξ` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_cubicG1Curve (φ ξ : ℝ) :
    Continuous (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def]
  exact continuous_bezierCurve _

/-- `cubicG1Curve φ ξ` is a planar polynomial curve of degree at most $3$. -/
theorem isPlanarPolyCurveDeg_cubicG1Curve (φ ξ : ℝ) :
    IsPlanarPolyCurveDeg 3 (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def]
  exact isPlanarPolyCurveDeg_bezierCurve _

/-- `cubicG1Curve φ ξ` is symmetric across the abscissa on $[-1, 1]$. -/
theorem isAbscissaSymmetric_cubicG1Curve (φ ξ : ℝ) :
    IsAbscissaSymmetric (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def, isAbscissaSymmetric_bezierCurve_iff]
  intro i
  fin_cases i
  · change cubicG1Control φ ξ 3 =
        planarPoint (cubicG1Control φ ξ 0 0) (-(cubicG1Control φ ξ 0 1))
    rw [cubicG1Control_three, cubicG1Control_zero, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG1Control φ ξ 2 =
        planarPoint (cubicG1Control φ ξ 1 0) (-(cubicG1Control φ ξ 1 1))
    rw [cubicG1Control_two, cubicG1Control_one, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG1Control φ ξ 1 =
        planarPoint (cubicG1Control φ ξ 2 0) (-(cubicG1Control φ ξ 2 1))
    rw [cubicG1Control_one, cubicG1Control_two, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩
  · change cubicG1Control φ ξ 0 =
        planarPoint (cubicG1Control φ ξ 3 0) (-(cubicG1Control φ ξ 3 1))
    rw [cubicG1Control_zero, cubicG1Control_three, planarPoint_zero, planarPoint_one,
      planarPoint_ext_iff]
    exact ⟨rfl, by ring⟩

/-- `cubicG1Curve φ ξ` is a $G^0$ circular arc approximant of half-angle $\varphi$. -/
theorem isG0ArcApprox_cubicG1Curve (φ ξ : ℝ) :
    IsG0ArcApprox φ (cubicG1Curve φ ξ) := by
  rw [cubicG1Curve_def, isG0ArcApprox_bezierCurve_iff]
  exact ⟨rfl, rfl⟩

/-- Injectivity of the parameter $\xi \mapsto \mathrm{cubicG1Curve}\,\varphi\,\xi$ for any
half-angle $\varphi$. -/
@[simp, grind =]
theorem cubicG1Curve_eq_iff (φ ξ₁ ξ₂ : ℝ) :
    cubicG1Curve φ ξ₁ = cubicG1Curve φ ξ₂ ↔ ξ₁ = ξ₂ := by
  refine ⟨fun h ↦ ?_, fun hξ ↦ by rw [hξ]⟩
  rw [cubicG1Curve_def, cubicG1Curve_def] at h
  have hinj := bezierCurve_injective h
  have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun hinj 1)
  have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrFun hinj 1)
  simp only [cubicG1Control_one, planarPoint_zero, planarPoint_one] at h10 h11
  have hsc : (ξ₁ - ξ₂) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) = 0 := by
    calc (ξ₁ - ξ₂) * (Real.sin φ ^ 2 + Real.cos φ ^ 2)
        = (ξ₁ - ξ₂) * Real.sin φ * Real.sin φ + (ξ₁ - ξ₂) * Real.cos φ * Real.cos φ := by ring
      _ = 0 := by
          have hs : (ξ₁ - ξ₂) * Real.sin φ = 0 := by linarith
          have hc : (ξ₁ - ξ₂) * Real.cos φ = 0 := by linarith
          rw [hs, hc]; ring
  rw [Real.sin_sq_add_cos_sq, mul_one] at hsc
  exact sub_eq_zero.mp hsc

/-- A planar curve $p$ is an abscissa-symmetric polynomial curve of degree at most $3$ satisfying
the $G^1$ circular arc boundary conditions for $\varphi$ if and only if $p =
\mathrm{cubicG1Curve}\,\varphi\,\xi$ for a unique $\xi > 0$. -/
theorem isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve (φ : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsPlanarPolyCurveDeg 3 p ∧ IsAbscissaSymmetric p ∧ IsG1ArcApprox φ p) ↔
      ∃! ξ : ℝ, 0 < ξ ∧ p = cubicG1Curve φ ξ := by
  rw [isPlanarPolyCurveDeg_three_symm_g1_iff]
  rfl

/-- For $\xi > 0$, `cubicG1Curve φ ξ` is a $G^1$ circular arc approximant of half-angle
$\varphi$. -/
theorem isG1ArcApprox_cubicG1Curve {φ ξ : ℝ} (hξ : 0 < ξ) :
    IsG1ArcApprox φ (cubicG1Curve φ ξ) := by
  have h : IsPlanarPolyCurveDeg 3 (cubicG1Curve φ ξ) ∧
      IsAbscissaSymmetric (cubicG1Curve φ ξ) ∧
      IsG1ArcApprox φ (cubicG1Curve φ ξ) := by
    rw [isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve]
    exact ⟨ξ, ⟨hξ, rfl⟩, fun ξ' ⟨_, hξ'⟩ ↦ ((cubicG1Curve_eq_iff φ ξ ξ').mp hξ').symm⟩
  exact h.2.2

/-- `cubicG1Curve φ ξ` satisfies the $G^1$ circular arc boundary conditions for $\varphi$ if and
only if $\xi > 0$. -/
@[simp, grind =]
theorem isG1ArcApprox_cubicG1Curve_iff (φ ξ : ℝ) :
    IsG1ArcApprox φ (cubicG1Curve φ ξ) ↔ 0 < ξ := by
  refine ⟨fun hg1 ↦ ?_, isG1ArcApprox_cubicG1Curve⟩
  obtain ⟨ξ', ⟨hξ', heq⟩, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve φ (cubicG1Curve φ ξ)).mp
      ⟨isPlanarPolyCurveDeg_cubicG1Curve φ ξ, isAbscissaSymmetric_cubicG1Curve φ ξ, hg1⟩
  rwa [(cubicG1Curve_eq_iff φ ξ ξ').mp heq]

private lemma sin_pos_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < Real.sin φ :=
  Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_nonneg_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 ≤ Real.cos φ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩

private lemma cos_lt_one_of_Ioc_pi_div_two {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    Real.cos φ < 1 := by
  have h := Real.strictAntiOn_cos ⟨le_rfl, by positivity⟩ ⟨hφ₀.le, by linarith [Real.pi_pos]⟩ hφ₀
  simpa using h

/-- Whenever $0 < \varphi \le \pi / 2$, $\xi > 0$, and $\xi \cos\varphi \le \sin\varphi$, the
control polygon of `cubicG1Curve φ ξ` lies inside the angular sector $[-\varphi, \varphi]$, so the
Hausdorff distance `arcHausdorffDist φ (cubicG1Curve φ ξ)` equals `maxRadialError`. -/
theorem arcHausdorffDist_cubicG1Curve_eq_maxRadialError_of_mul_cos_le_sin {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hcone_ξ : ξ * Real.cos φ ≤ Real.sin φ) :
    arcHausdorffDist φ (cubicG1Curve φ ξ) = maxRadialError (cubicG1Curve φ ξ) := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hg0 : IsG0ArcApprox φ (bezierCurve (cubicG1Control φ ξ)) := by
    rw [← cubicG1Curve_def]
    exact isG0ArcApprox_cubicG1Curve φ ξ
  rw [cubicG1Curve_def]
  refine arcHausdorffDist_bezierCurve_eq_maxRadialError_of_control_sector hφ₀ hφ₁ hg0
    (fun i ↦ ?_) ⟨(1 : Fin 4), by decide, by decide, ?_⟩
  · fin_cases i
    · change |cubicG1Control φ ξ 0 1| * Real.cos φ ≤ cubicG1Control φ ξ 0 0 * Real.sin φ
      rw [cubicG1Control_zero, planarPoint_zero, planarPoint_one, abs_neg, abs_of_pos hs]
      linarith
    · change |cubicG1Control φ ξ 1 1| * Real.cos φ ≤ cubicG1Control φ ξ 1 0 * Real.sin φ
      rw [cubicG1Control_one, planarPoint_zero, planarPoint_one, abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg hξ.le (sq_nonneg (Real.cos φ)),
        mul_nonneg hξ.le (sq_nonneg (Real.sin φ))]
    · change |cubicG1Control φ ξ 2 1| * Real.cos φ ≤ cubicG1Control φ ξ 2 0 * Real.sin φ
      rw [cubicG1Control_two, planarPoint_zero, planarPoint_one, abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg hξ.le (sq_nonneg (Real.cos φ)),
        mul_nonneg hξ.le (sq_nonneg (Real.sin φ))]
    · change |cubicG1Control φ ξ 3 1| * Real.cos φ ≤ cubicG1Control φ ξ 3 0 * Real.sin φ
      rw [cubicG1Control_three, planarPoint_zero, planarPoint_one, abs_of_pos hs]
      linarith
  · rw [cubicG1Control_one, planarPoint_zero]
    nlinarith

end CubicG1Curve

/-! ### 2. Degree-six simplified radial error, boundary jets, and monotonicity -/

section CubicG1Error

private lemma sqrt_one_sub_cos_sq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    √(1 - Real.cos φ ^ 2) = Real.sin φ := by
  have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq φ
  rw [h1, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨hφ₀, hφ₁⟩)]

/-- Unconditional trigonometric representation of the degree-six simplified radial error of
`cubicG1Curve φ ξ` in terms of $\cos\varphi$ and $\sin\varphi$. -/
theorem simplifiedRadialError_cubicG1Curve_sin_cos (φ ξ t : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) t =
      (1 - t ^ 2) ^ 2 / 16 *
        (9 * ξ ^ 2 * (Real.cos φ ^ 2 * t ^ 2 + Real.sin φ ^ 2) +
          12 * ξ * (2 - t ^ 2) * Real.cos φ * Real.sin φ -
          4 * (4 - t ^ 2) * Real.sin φ ^ 2) := by
  rw [simplifiedRadialError_apply, cubicG1Curve_def, bezierCurve_three_apply, norm_sq_eq_coords]
  simp only [cubicG1Control_zero, cubicG1Control_one, cubicG1Control_two, cubicG1Control_three,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarPoint_zero, planarPoint_one]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- Factored degree-six representation of `simplifiedRadialError (cubicG1Curve φ ξ) t` displaying
the nonnegative leading $t^6$ coefficient $(3\cos\varphi\,\xi - 2\sin\varphi)^2 / 16$. -/
theorem simplifiedRadialError_cubicG1Curve_eq_sq_mul (φ ξ t : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) t =
      (1 - t ^ 2) ^ 2 / 16 *
        ((3 * Real.cos φ * ξ - 2 * Real.sin φ) ^ 2 * t ^ 2 +
          (9 * Real.sin φ ^ 2 * ξ ^ 2 + 24 * Real.cos φ * Real.sin φ * ξ -
            16 * Real.sin φ ^ 2)) := by
  rw [simplifiedRadialError_cubicG1Curve_sin_cos]
  ring

/-- Degree-six simplified radial error of `cubicG1Curve φ ξ` expressed in terms of
$c = \cos\varphi$ and $\sqrt{1 - c^2}$ for $0 \le \varphi \le \pi$. -/
theorem simplifiedRadialError_cubicG1Curve {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (ξ t : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) t =
      (1 - t ^ 2) ^ 2 / 16 *
        (9 * ξ ^ 2 * (Real.cos φ ^ 2 * t ^ 2 + 1 - Real.cos φ ^ 2) +
          12 * ξ * (2 - t ^ 2) * Real.cos φ * √(1 - Real.cos φ ^ 2) -
          4 * (4 - t ^ 2) * (1 - Real.cos φ ^ 2)) := by
  rw [simplifiedRadialError_cubicG1Curve_sin_cos, sqrt_one_sub_cos_sq hφ₀ hφ₁]
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ
  rw [hs2]
  ring

/-- Evaluation of the simplified radial error of `cubicG1Curve φ ξ` at the midpoint $t = 0$. -/
theorem simplifiedRadialError_cubicG1Curve_zero (φ ξ : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) 0 =
      (9 * Real.sin φ ^ 2 * ξ ^ 2 + 24 * Real.cos φ * Real.sin φ * ξ -
        16 * Real.sin φ ^ 2) / 16 := by
  rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul]
  ring

/-- Evaluation of `simplifiedRadialError (cubicG1Curve φ ξ) 0` in terms of $c = \cos\varphi$ for
$0 \le \varphi \le \pi$. -/
theorem simplifiedRadialError_cubicG1Curve_zero_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi)
    (ξ : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) 0 =
      (9 * (1 - Real.cos φ ^ 2) * ξ ^ 2 +
        24 * Real.cos φ * √(1 - Real.cos φ ^ 2) * ξ -
        16 * (1 - Real.cos φ ^ 2)) / 16 := by
  rw [simplifiedRadialError_cubicG1Curve hφ₀ hφ₁]
  ring

private lemma hasDerivAt_one_sub_sq_sq_mul_affine (A B t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 2 * (A * s ^ 2 + B))
      (6 * A * t ^ 5 + (4 * B - 8 * A) * t ^ 3 + (2 * A - 4 * B) * t) t := by
  have h6 : HasDerivAt (fun s : ℝ ↦ A * s ^ 6) (A * (6 * t ^ 5)) t :=
    (hasDerivAt_pow 6 t).const_mul A
  have h4 : HasDerivAt (fun s : ℝ ↦ (B - 2 * A) * s ^ 4) ((B - 2 * A) * (4 * t ^ 3)) t :=
    (hasDerivAt_pow 4 t).const_mul (B - 2 * A)
  have h2 : HasDerivAt (fun s : ℝ ↦ (A - 2 * B) * s ^ 2) ((A - 2 * B) * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (A - 2 * B)
  have hsum := ((h6.fun_add h4).fun_add h2).add_const B
  have hfun : (fun s : ℝ ↦ A * s ^ 6 + (B - 2 * A) * s ^ 4 + (A - 2 * B) * s ^ 2 + B) =
      fun s ↦ (1 - s ^ 2) ^ 2 * (A * s ^ 2 + B) := by
    funext s; ring
  rw [hfun] at hsum
  convert hsum using 1
  ring

private lemma deriv_two_one_sub_sq_sq_mul_affine (A B t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (1 - s ^ 2) ^ 2 * (A * s ^ 2 + B))) t =
      30 * A * t ^ 4 + 3 * (4 * B - 8 * A) * t ^ 2 + (2 * A - 4 * B) := by
  have hd1 : deriv (fun s : ℝ ↦ (1 - s ^ 2) ^ 2 * (A * s ^ 2 + B)) =
      fun s ↦ 6 * A * s ^ 5 + (4 * B - 8 * A) * s ^ 3 + (2 * A - 4 * B) * s :=
    funext fun s ↦ (hasDerivAt_one_sub_sq_sq_mul_affine A B s).deriv
  rw [hd1]
  have h5 : HasDerivAt (fun s : ℝ ↦ (6 * A) * s ^ 5) ((6 * A) * (5 * t ^ 4)) t :=
    (hasDerivAt_pow 5 t).const_mul (6 * A)
  have h3 : HasDerivAt (fun s : ℝ ↦ (4 * B - 8 * A) * s ^ 3)
      ((4 * B - 8 * A) * (3 * t ^ 2)) t :=
    (hasDerivAt_pow 3 t).const_mul (4 * B - 8 * A)
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * A - 4 * B) * s) ((2 * A - 4 * B) * 1) t :=
    (hasDerivAt_id t).const_mul (2 * A - 4 * B)
  have hsum := ((h5.fun_add h3).fun_add h1).deriv
  have hfun : (fun s : ℝ ↦ 6 * A * s ^ 5 + (4 * B - 8 * A) * s ^ 3 + (2 * A - 4 * B) * s) =
      fun s ↦ (6 * A) * s ^ 5 + (4 * B - 8 * A) * s ^ 3 + (2 * A - 4 * B) * s := by
    funext s; ring
  rw [hfun, hsum]
  ring

private lemma simplifiedRadialError_cubicG1Curve_fun_eq (φ ξ : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) =
      fun s : ℝ ↦ (1 - s ^ 2) ^ 2 *
        (((3 * Real.cos φ * ξ - 2 * Real.sin φ) ^ 2 / 16) * s ^ 2 +
          (9 * Real.sin φ ^ 2 * ξ ^ 2 + 24 * Real.cos φ * Real.sin φ * ξ -
            16 * Real.sin φ ^ 2) / 16) := by
  funext s
  rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul]
  ring

/-- The first derivative of `simplifiedRadialError (cubicG1Curve φ ξ)` vanishes at $t = 1$. -/
@[simp]
theorem deriv_simplifiedRadialError_cubicG1Curve_one (φ ξ : ℝ) :
    deriv (simplifiedRadialError (cubicG1Curve φ ξ)) 1 = 0 := by
  rw [simplifiedRadialError_cubicG1Curve_fun_eq,
    (hasDerivAt_one_sub_sq_sq_mul_affine _ _ 1).deriv]
  ring

/-- The first derivative of `simplifiedRadialError (cubicG1Curve φ ξ)` vanishes at $t = -1$. -/
@[simp]
theorem deriv_simplifiedRadialError_cubicG1Curve_neg_one (φ ξ : ℝ) :
    deriv (simplifiedRadialError (cubicG1Curve φ ξ)) (-1) = 0 := by
  rw [simplifiedRadialError_cubicG1Curve_fun_eq,
    (hasDerivAt_one_sub_sq_sq_mul_affine _ _ (-1)).deriv]
  ring

/-- Second derivative of `simplifiedRadialError (cubicG1Curve φ ξ)` at $t = 1$:
$$\psi''(1, \xi) = \frac{9\xi^2 + 12\cos\varphi\sin\varphi\,\xi - 12\sin^2\varphi}{2}.$$ -/
theorem deriv_two_simplifiedRadialError_cubicG1Curve_one (φ ξ : ℝ) :
    deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 =
      (9 * ξ ^ 2 + 12 * Real.cos φ * Real.sin φ * ξ - 12 * Real.sin φ ^ 2) / 2 := by
  rw [simplifiedRadialError_cubicG1Curve_fun_eq, deriv_two_one_sub_sq_sq_mul_affine]
  linear_combination (9 * ξ ^ 2 / 2) * Real.sin_sq_add_cos_sq φ

/-- Second derivative of `simplifiedRadialError (cubicG1Curve φ ξ)` at $t = -1$:
$$\psi''(-1, \xi) = \frac{9\xi^2 + 12\cos\varphi\sin\varphi\,\xi - 12\sin^2\varphi}{2}.$$ -/
theorem deriv_two_simplifiedRadialError_cubicG1Curve_neg_one (φ ξ : ℝ) :
    deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) (-1) =
      (9 * ξ ^ 2 + 12 * Real.cos φ * Real.sin φ * ξ - 12 * Real.sin φ ^ 2) / 2 := by
  rw [simplifiedRadialError_cubicG1Curve_fun_eq, deriv_two_one_sub_sq_sq_mul_affine]
  linear_combination (9 * ξ ^ 2 / 2) * Real.sin_sq_add_cos_sq φ

/-- For $0 < \varphi \le \pi / 2$ and $t \in (-1, 1)$, the simplified radial error
$\xi \mapsto \psi(t, \xi)$ of `cubicG1Curve φ ξ` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici {φ t : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (fun ξ ↦ simplifiedRadialError (cubicG1Curve φ ξ) t) (Ici 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have hξ₁_nn : 0 ≤ ξ₁ := hξ₁
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have ht2_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hfac_pos : 0 < (1 - t ^ 2) ^ 2 / 16 := by
    have h1 : 0 < 1 - t ^ 2 := sub_pos.mpr ht2_lt
    positivity
  have hquad_pos : 0 < Real.cos φ ^ 2 * t ^ 2 + Real.sin φ ^ 2 := by positivity
  have hlin_nn : 0 ≤ 12 * (2 - t ^ 2) * Real.cos φ * Real.sin φ := by
    have h2 : 0 < 2 - t ^ 2 := by linarith
    positivity
  have hdiff :
      simplifiedRadialError (cubicG1Curve φ ξ₂) t -
        simplifiedRadialError (cubicG1Curve φ ξ₁) t =
      ((1 - t ^ 2) ^ 2 / 16) * (ξ₂ - ξ₁) *
        (9 * (ξ₁ + ξ₂) * (Real.cos φ ^ 2 * t ^ 2 + Real.sin φ ^ 2) +
          12 * (2 - t ^ 2) * Real.cos φ * Real.sin φ) := by
    rw [simplifiedRadialError_cubicG1Curve_sin_cos, simplifiedRadialError_cubicG1Curve_sin_cos]
    ring
  have hsum_xi : 0 < ξ₁ + ξ₂ := by linarith
  have hsub_xi : 0 < ξ₂ - ξ₁ := sub_pos.mpr hlt
  have hbr_pos :
      0 < 9 * (ξ₁ + ξ₂) * (Real.cos φ ^ 2 * t ^ 2 + Real.sin φ ^ 2) +
        12 * (2 - t ^ 2) * Real.cos φ * Real.sin φ :=
    add_pos_of_pos_of_nonneg (by positivity) hlin_nn
  have hprod_pos :
      0 < ((1 - t ^ 2) ^ 2 / 16) * (ξ₂ - ξ₁) *
        (9 * (ξ₁ + ξ₂) * (Real.cos φ ^ 2 * t ^ 2 + Real.sin φ ^ 2) +
          12 * (2 - t ^ 2) * Real.cos φ * Real.sin φ) :=
    mul_pos (mul_pos hfac_pos hsub_xi) hbr_pos
  linarith

/-- For $0 < \varphi \le \pi / 2$ and $t \in (-1, 1)$, the simplified radial error
$\xi \mapsto \psi(t, \xi)$ of `cubicG1Curve φ ξ` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_simplifiedRadialError_cubicG1Curve_Ioi {φ t : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (fun ξ ↦ simplifiedRadialError (cubicG1Curve φ ξ) t) (Ioi 0) :=
  (strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici hφ₀ hφ₁ ht).mono Ioi_subset_Ici_self

end CubicG1Error

/-! ### 3. Optimal outer cubic $G^1$ circular arc approximant -/

section CubicG1Outer

/-- Optimal outer cubic $G^1$ parameter
$$\xi^\land(\varphi) = \frac{4\sqrt{1 - \cos^2\varphi}}{3(1 + \cos\varphi)}.$$ -/
noncomputable def cubicG1OuterXi (φ : ℝ) : ℝ :=
  4 * √(1 - Real.cos φ ^ 2) / (3 * (1 + Real.cos φ))

/-- Definitional unfolding of `Papers.arxiv_2401_09129.cubicG1OuterXi`. -/
lemma cubicG1OuterXi_def (φ : ℝ) :
    cubicG1OuterXi φ = 4 * √(1 - Real.cos φ ^ 2) / (3 * (1 + Real.cos φ)) := by
  rfl

/-- Trigonometric form $\xi^\land(\varphi) = \frac{4\sin\varphi}{3(1 + \cos\varphi)}$ for
$0 \le \varphi \le \pi$. -/
theorem cubicG1OuterXi_eq_sin_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    cubicG1OuterXi φ = 4 * Real.sin φ / (3 * (1 + Real.cos φ)) := by
  rw [cubicG1OuterXi_def, sqrt_one_sub_cos_sq hφ₀ hφ₁]

private lemma three_sin_mul_cubicG1OuterXi {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi / 2) :
    3 * Real.sin φ * cubicG1OuterXi φ = 4 * (1 - Real.cos φ) := by
  have hc : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have h1c_ne : 1 + Real.cos φ ≠ 0 := by linarith
  rw [cubicG1OuterXi_eq_sin_cos hφ₀ (by linarith [Real.pi_pos])]
  field_simp [h1c_ne]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- For $0 < \varphi \le \pi / 2$, `cubicG1OuterXi φ` is strictly positive. -/
theorem cubicG1OuterXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < cubicG1OuterXi φ := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [cubicG1OuterXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos])]
  positivity

private lemma simplifiedRadialError_cubicG1Curve_zero_eq_sq (φ ξ : ℝ) :
    simplifiedRadialError (cubicG1Curve φ ξ) 0 =
      ((3 * Real.sin φ * ξ + 4 * Real.cos φ) ^ 2 - 16) / 16 := by
  rw [simplifiedRadialError_cubicG1Curve_zero]
  linear_combination -Real.sin_sq_add_cos_sq φ

/-- At $\xi = \mathrm{cubicG1OuterXi}\,\varphi$, the simplified radial error vanishes at the
midpoint $t = 0$ for $0 \le \varphi \le \pi / 2$. -/
theorem simplifiedRadialError_cubicG1Outer_zero {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi / 2) :
    simplifiedRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) 0 = 0 := by
  rw [simplifiedRadialError_cubicG1Curve_zero_eq_sq, three_sin_mul_cubicG1OuterXi hφ₀ hφ₁]
  ring

/-- For $0 < \varphi \le \pi / 2$, `cubicG1OuterXi φ` is the unique positive root of
$\psi(0, \xi) = 0$. -/
theorem simplifiedRadialError_cubicG1Curve_zero_eq_zero_and_pos_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    (simplifiedRadialError (cubicG1Curve φ ξ) 0 = 0 ∧ 0 < ξ) ↔ ξ = cubicG1OuterXi φ := by
  refine ⟨fun ⟨hz, hξ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
    have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
    rw [simplifiedRadialError_cubicG1Curve_zero_eq_sq] at hz
    have hfac : (3 * Real.sin φ * ξ + 4 * Real.cos φ - 4) *
        (3 * Real.sin φ * ξ + 4 * Real.cos φ + 4) = 0 := by linarith
    have hpos_fac : 0 < 3 * Real.sin φ * ξ + 4 * Real.cos φ + 4 := by positivity
    have hlin : 3 * Real.sin φ * ξ = 4 * (1 - Real.cos φ) := by
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos_fac.ne']
    have hlin_hat := three_sin_mul_cubicG1OuterXi hφ₀.le hφ₁
    have hmul_eq : (3 * Real.sin φ) * ξ = (3 * Real.sin φ) * cubicG1OuterXi φ := by linarith
    exact mul_left_cancel₀ (by positivity) hmul_eq
  · rw [h]
    exact ⟨simplifiedRadialError_cubicG1Outer_zero hφ₀.le hφ₁, cubicG1OuterXi_pos hφ₀ hφ₁⟩

/-- Existence and uniqueness of a positive root $\xi > 0$ of $\psi(0, \xi) = 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem existsUnique_pos_simplifiedRadialError_cubicG1Curve_zero_eq_zero {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ∃! ξ : ℝ, 0 < ξ ∧ simplifiedRadialError (cubicG1Curve φ ξ) 0 = 0 := by
  refine ⟨cubicG1OuterXi φ,
    ⟨cubicG1OuterXi_pos hφ₀ hφ₁, simplifiedRadialError_cubicG1Outer_zero hφ₀.le hφ₁⟩,
    fun ξ ⟨hξ, hz⟩ ↦ ?_⟩
  exact (simplifiedRadialError_cubicG1Curve_zero_eq_zero_and_pos_iff hφ₀ hφ₁).mp ⟨hz, hξ⟩

/-- Unconditional midpoint characterization of outer cubic $G^1$ approximants:
`cubicG1Curve φ ξ` is an outer approximant if and only if $\psi(0, \xi) \ge 0$. -/
theorem isOuterApprox_cubicG1Curve_iff_zero_nonneg (φ ξ : ℝ) :
    IsOuterApprox (cubicG1Curve φ ξ) ↔ 0 ≤ simplifiedRadialError (cubicG1Curve φ ξ) 0 := by
  rw [isOuterApprox_def]
  refine ⟨fun h ↦ h 0 ⟨by norm_num, by norm_num⟩, fun h0 t _ ↦ ?_⟩
  rw [simplifiedRadialError_cubicG1Curve_zero] at h0
  rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul]
  have hfac : 0 ≤ (1 - t ^ 2) ^ 2 / 16 := by positivity
  have hlead : 0 ≤ (3 * Real.cos φ * ξ - 2 * Real.sin φ) ^ 2 * t ^ 2 := by positivity
  have hc0 : 0 ≤ 9 * Real.sin φ ^ 2 * ξ ^ 2 + 24 * Real.cos φ * Real.sin φ * ξ -
      16 * Real.sin φ ^ 2 := by linarith
  exact mul_nonneg hfac (add_nonneg hlead hc0)

/-- For $0 < \varphi \le \pi / 2$ and $\xi > 0$, `cubicG1Curve φ ξ` is an outer approximant on
$[-1, 1]$ if and only if $\xi^\land(\varphi) \le \xi$. -/
theorem isOuterApprox_cubicG1Curve_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ) :
    IsOuterApprox (cubicG1Curve φ ξ) ↔ cubicG1OuterXi φ ≤ ξ := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [isOuterApprox_cubicG1Curve_iff_zero_nonneg, simplifiedRadialError_cubicG1Curve_zero_eq_sq]
  have hhat := three_sin_mul_cubicG1OuterXi hφ₀.le hφ₁
  have hpos_sum : 0 < (3 * Real.sin φ * ξ + 4 * Real.cos φ) + 4 := by positivity
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · have hprod : 0 ≤ (3 * Real.sin φ * ξ + 4 * Real.cos φ - 4) *
        ((3 * Real.sin φ * ξ + 4 * Real.cos φ) + 4) := by linarith
    have hge : 4 * (1 - Real.cos φ) ≤ 3 * Real.sin φ * ξ := by
      nlinarith
    have hmul_le : (3 * Real.sin φ) * cubicG1OuterXi φ ≤ (3 * Real.sin φ) * ξ := by linarith
    exact le_of_mul_le_mul_left hmul_le (by positivity)
  · have hmul_le : (3 * Real.sin φ) * cubicG1OuterXi φ ≤ (3 * Real.sin φ) * ξ :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hge : 4 ≤ 3 * Real.sin φ * ξ + 4 * Real.cos φ := by linarith
    have hsq : 16 ≤ (3 * Real.sin φ * ξ + 4 * Real.cos φ) ^ 2 := by nlinarith
    linarith

/-- For $0 < \varphi \le \pi / 2$, `cubicG1Curve φ (cubicG1OuterXi φ)` is an outer circular arc
approximant. -/
theorem isOuterApprox_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsOuterApprox (cubicG1Curve φ (cubicG1OuterXi φ)) :=
  (isOuterApprox_cubicG1Curve_iff hφ₀ hφ₁ (cubicG1OuterXi_pos hφ₀ hφ₁)).mpr le_rfl

/-- For $0 < \varphi \le \pi / 2$, `cubicG1Curve φ (cubicG1OuterXi φ)` is a $G^1$ circular arc
approximant. -/
theorem isG1ArcApprox_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG1ArcApprox φ (cubicG1Curve φ (cubicG1OuterXi φ)) :=
  isG1ArcApprox_cubicG1Curve (cubicG1OuterXi_pos hφ₀ hφ₁)

/-- Exact degree-six Chebyshev profile of the optimal outer cubic $G^1$ approximant:
$$\psi(t, \xi^\land) = \frac{(1 - \cos\varphi)^3}{4(1 + \cos\varphi)}\,t^2(1 - t^2)^2.$$ -/
theorem simplifiedRadialError_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    (t : ℝ) :
    simplifiedRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) t =
      ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * chebCubicOuterProfile t := by
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c_ne : 1 + Real.cos φ ≠ 0 := by linarith
  have hzero := simplifiedRadialError_cubicG1Outer_zero hφ₀.le hφ₁
  rw [simplifiedRadialError_cubicG1Curve_zero] at hzero
  have hc0 : 9 * Real.sin φ ^ 2 * cubicG1OuterXi φ ^ 2 +
      24 * Real.cos φ * Real.sin φ * cubicG1OuterXi φ - 16 * Real.sin φ ^ 2 = 0 := by linarith
  have hlead : (3 * Real.cos φ * cubicG1OuterXi φ - 2 * Real.sin φ) ^ 2 / 16 =
      (1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ)) := by
    rw [cubicG1OuterXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos])]
    field_simp [h1c_ne]
    linear_combination 16 * (Real.cos φ - 1) ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul, hc0, add_zero, chebCubicOuterProfile_def]
  calc (1 - t ^ 2) ^ 2 / 16 * ((3 * Real.cos φ * cubicG1OuterXi φ - 2 * Real.sin φ) ^ 2 * t ^ 2)
      = ((3 * Real.cos φ * cubicG1OuterXi φ - 2 * Real.sin φ) ^ 2 / 16) *
          (t ^ 2 * (1 - t ^ 2) ^ 2) := by ring
    _ = ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * (t ^ 2 * (1 - t ^ 2) ^ 2) := by
          rw [hlead]

private lemma div_four_mul_four_div_twenty_seven (x y : ℝ) :
    (x / (4 * y)) * (4 / 27) = x / (27 * y) := by
  rw [div_mul_div_comm, show x * 4 = 4 * x by ring, show 4 * y * 27 = 4 * (27 * y) by ring,
    mul_div_mul_left x (27 * y) (by norm_num)]

/-- Exact uniform simplified radial error of the optimal outer cubic $G^1$ approximant:
$$\max_{t \in [-1, 1]} |\psi(t, \xi^\land)| = \frac{(1 - \cos\varphi)^3}{27(1 + \cos\varphi)}.$$ -/
theorem maxSimplifiedError_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1OuterXi φ)) =
      (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ)) := by
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  have h1c_pos : 0 < 1 - Real.cos φ := sub_pos.mpr hc1
  have hcoeff_nn : 0 ≤ (1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ)) := by positivity
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_cubicG1Curve φ (cubicG1OuterXi φ)).continuousOn (fun t ht ↦ ?_)
    sqrt_three_div_three_mem_Icc ?_
  · rw [simplifiedRadialError_cubicG1Outer hφ₀ hφ₁,
      abs_of_nonneg (mul_nonneg hcoeff_nn (chebCubicOuterProfile_nonneg t))]
    calc ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * chebCubicOuterProfile t
        ≤ ((1 - Real.cos φ) ^ 3 / (4 * (1 + Real.cos φ))) * (4 / 27) :=
          mul_le_mul_of_nonneg_left (chebCubicOuterProfile_le ht) hcoeff_nn
      _ = (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ)) :=
          div_four_mul_four_div_twenty_seven _ _
  · rw [simplifiedRadialError_cubicG1Outer hφ₀ hφ₁, chebCubicOuterProfile_sqrt_three_div_three,
      abs_of_nonneg (by positivity)]
    exact div_four_mul_four_div_twenty_seven _ _

/-- Exact uniform radial error of the optimal outer cubic $G^1$ approximant for
$0 < \varphi \le \pi / 2$. -/
theorem maxRadialError_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) =
      √(1 + (1 - Real.cos φ) ^ 3 / (27 * (1 + Real.cos φ))) - 1 := by
  rw [maxRadialError_eq_of_isOuterApprox (continuous_cubicG1Curve _ _).continuousOn
    (isOuterApprox_cubicG1Outer hφ₀ hφ₁), maxSimplifiedError_cubicG1Outer hφ₀ hφ₁]

private lemma cubicG1OuterXi_mul_cos_le_sin {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG1OuterXi φ * Real.cos φ ≤ Real.sin φ := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc1 : Real.cos φ < 1 := cos_lt_one_of_Ioc_pi_div_two hφ₀ hφ₁
  rw [cubicG1OuterXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos]), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

/-- Exact coincidence of the Hausdorff distance `arcHausdorffDist` with `maxRadialError` for the
optimal outer cubic $G^1$ approximant. -/
theorem arcHausdorffDist_cubicG1Outer {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (cubicG1Curve φ (cubicG1OuterXi φ)) =
      maxRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) :=
  arcHausdorffDist_cubicG1Curve_eq_maxRadialError_of_mul_cos_le_sin hφ₀ hφ₁
    (cubicG1OuterXi_pos hφ₀ hφ₁) (cubicG1OuterXi_mul_cos_le_sin hφ₀ hφ₁)

/-- Strict global optimality of `cubicG1OuterXi φ` in `maxSimplifiedError` across all outer cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Outer_strictly_optimal_simplified {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1OuterXi φ) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1OuterXi φ)) <
      maxSimplifiedError (cubicG1Curve φ ξ) := by
  have hlt_ξ : cubicG1OuterXi φ < ξ :=
    lt_of_le_of_ne ((isOuterApprox_cubicG1Curve_iff hφ₀ hφ₁ hξ).mp hout) hne.symm
  have ht_Ioo : √3 / 3 ∈ Ioo (-1 : ℝ) 1 := by
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ √3 := Real.sqrt_nonneg 3
    constructor <;> nlinarith
  have hatt : maxSimplifiedError (cubicG1Curve φ (cubicG1OuterXi φ)) =
      simplifiedRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) (√3 / 3) := by
    rw [maxSimplifiedError_cubicG1Outer hφ₀ hφ₁, simplifiedRadialError_cubicG1Outer hφ₀ hφ₁,
      chebCubicOuterProfile_sqrt_three_div_three, div_four_mul_four_div_twenty_seven]
  have hmono := strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici hφ₀ hφ₁ ht_Ioo
    (cubicG1OuterXi_pos hφ₀ hφ₁).le hξ.le hlt_ξ
  calc maxSimplifiedError (cubicG1Curve φ (cubicG1OuterXi φ))
      = simplifiedRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) (√3 / 3) := hatt
    _ < simplifiedRadialError (cubicG1Curve φ ξ) (√3 / 3) := hmono
    _ ≤ |simplifiedRadialError (cubicG1Curve φ ξ) (√3 / 3)| := le_abs_self _
    _ ≤ maxSimplifiedError (cubicG1Curve φ ξ) :=
        abs_simplifiedRadialError_le_maxSimplifiedError
          (continuous_cubicG1Curve φ ξ).continuousOn sqrt_three_div_three_mem_Icc

/-- Strict global optimality of `cubicG1OuterXi φ` in `maxRadialError` across all outer cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Outer_strictly_optimal_radial {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1OuterXi φ) :
    maxRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) <
      maxRadialError (cubicG1Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isOuterApprox
    (continuous_cubicG1Curve _ _).continuousOn (continuous_cubicG1Curve _ _).continuousOn
    (isOuterApprox_cubicG1Outer hφ₀ hφ₁) hout]
  exact cubicG1Outer_strictly_optimal_simplified hφ₀ hφ₁ hξ hout hne

/-- Strict global optimality of `cubicG1OuterXi φ` in `arcHausdorffDist` across all outer cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Outer_strictly_optimal_hausdorff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hout : IsOuterApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1OuterXi φ) :
    arcHausdorffDist φ (cubicG1Curve φ (cubicG1OuterXi φ)) <
      arcHausdorffDist φ (cubicG1Curve φ ξ) := by
  rw [arcHausdorffDist_cubicG1Outer hφ₀ hφ₁]
  exact (cubicG1Outer_strictly_optimal_radial hφ₀ hφ₁ hξ hout hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_cubicG1Curve φ ξ).continuousOn)

/-- Curve-level global unique optimality of `cubicG1Curve φ (cubicG1OuterXi φ)` across all
abscissa-symmetric degree-at-most-$3$ $G^1$ outer circular arc approximants for
$0 < \varphi \le \pi / 2$. -/
theorem cubicG1Outer_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg1 : IsG1ArcApprox φ p) (hout : IsOuterApprox p)
    (hne : p ≠ cubicG1Curve φ (cubicG1OuterXi φ)) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1OuterXi φ)) < maxSimplifiedError p ∧
      maxRadialError (cubicG1Curve φ (cubicG1OuterXi φ)) < maxRadialError p ∧
      arcHausdorffDist φ (cubicG1Curve φ (cubicG1OuterXi φ)) < arcHausdorffDist φ p := by
  obtain ⟨ξ, ⟨hξ, rfl⟩, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve φ p).mp ⟨hdeg, hsym, hg1⟩
  have hξ_ne : ξ ≠ cubicG1OuterXi φ := fun heq ↦ hne (by rw [heq])
  exact ⟨cubicG1Outer_strictly_optimal_simplified hφ₀ hφ₁ hξ hout hξ_ne,
    cubicG1Outer_strictly_optimal_radial hφ₀ hφ₁ hξ hout hξ_ne,
    cubicG1Outer_strictly_optimal_hausdorff hφ₀ hφ₁ hξ hout hξ_ne⟩

end CubicG1Outer

/-! ### 4. Optimal inner cubic $G^1$ circular arc approximant -/

section CubicG1Inner

/-- Optimal inner cubic $G^1$ parameter
$$\xi^\lor(\varphi) = \frac{2}{3}\sqrt{1 - \cos^2\varphi}\left(\sqrt{3 + \cos^2\varphi} -
\cos\varphi\right).$$ -/
noncomputable def cubicG1InnerXi (φ : ℝ) : ℝ :=
  (2 / 3) * √(1 - Real.cos φ ^ 2) * (√(3 + Real.cos φ ^ 2) - Real.cos φ)

/-- Definitional unfolding of `Papers.arxiv_2401_09129.cubicG1InnerXi`. -/
lemma cubicG1InnerXi_def (φ : ℝ) :
    cubicG1InnerXi φ =
      (2 / 3) * √(1 - Real.cos φ ^ 2) * (√(3 + Real.cos φ ^ 2) - Real.cos φ) := by
  rfl

/-- Trigonometric form $\xi^\lor(\varphi) = \frac{2}{3}\sin\varphi\left(\sqrt{3 + \cos^2\varphi} -
\cos\varphi\right)$ for $0 \le \varphi \le \pi$. -/
theorem cubicG1InnerXi_eq_sin_cos {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    cubicG1InnerXi φ = (2 / 3) * Real.sin φ * (√(3 + Real.cos φ ^ 2) - Real.cos φ) := by
  rw [cubicG1InnerXi_def, sqrt_one_sub_cos_sq hφ₀ hφ₁]

private lemma cos_lt_sqrt_three_add_cos_sq (φ : ℝ) :
    Real.cos φ < √(3 + Real.cos φ ^ 2) := by
  rcases lt_or_ge (Real.cos φ) 0 with hneg | hnn
  · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
  · have hsq : √(3 + Real.cos φ ^ 2) ^ 2 = 3 + Real.cos φ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hrt_nn : 0 ≤ √(3 + Real.cos φ ^ 2) := Real.sqrt_nonneg _
    nlinarith

/-- For $0 < \varphi \le \pi / 2$, `cubicG1InnerXi φ` is strictly positive. -/
theorem cubicG1InnerXi_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < cubicG1InnerXi φ := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hsub : 0 < √(3 + Real.cos φ ^ 2) - Real.cos φ :=
    sub_pos.mpr (cos_lt_sqrt_three_add_cos_sq φ)
  rw [cubicG1InnerXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos])]
  positivity

private lemma deriv_two_one_factor (φ ξ : ℝ) :
    deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 =
      (3 * ξ + 2 * Real.cos φ * Real.sin φ - 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) *
        (3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) / 2 := by
  rw [deriv_two_simplifiedRadialError_cubicG1Curve_one]
  have hsq : √(3 + Real.cos φ ^ 2) ^ 2 = 3 + Real.cos φ ^ 2 :=
    Real.sq_sqrt (by positivity)
  linear_combination 2 * Real.sin φ ^ 2 * hsq

/-- At $\xi = \mathrm{cubicG1InnerXi}\,\varphi$, the second derivative $\psi''(1, \xi^\lor)$
vanishes for $0 \le \varphi \le \pi$. -/
theorem deriv_two_simplifiedRadialError_cubicG1Inner_one {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    deriv (deriv (simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)))) 1 = 0 := by
  rw [deriv_two_one_factor, cubicG1InnerXi_eq_sin_cos hφ₀ hφ₁]
  ring

/-- At $\xi = \mathrm{cubicG1InnerXi}\,\varphi$, the second derivative $\psi''(-1, \xi^\lor)$
vanishes for $0 \le \varphi \le \pi$. -/
theorem deriv_two_simplifiedRadialError_cubicG1Inner_neg_one {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    deriv (deriv (simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)))) (-1) = 0 := by
  rw [deriv_two_simplifiedRadialError_cubicG1Curve_neg_one,
    ← deriv_two_simplifiedRadialError_cubicG1Curve_one,
    deriv_two_simplifiedRadialError_cubicG1Inner_one hφ₀ hφ₁]

/-- For $0 < \varphi \le \pi / 2$, `cubicG1InnerXi φ` is the unique positive root of
$\psi''(1, \xi) = 0$. -/
theorem deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero_and_pos_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    (deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 = 0 ∧ 0 < ξ) ↔
      ξ = cubicG1InnerXi φ := by
  refine ⟨fun ⟨hz, hξ⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
    have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
    have hrt_pos : 0 < √(3 + Real.cos φ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [deriv_two_one_factor] at hz
    have hprod : (3 * ξ + 2 * Real.cos φ * Real.sin φ - 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) *
        (3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) = 0 := by
      linarith
    have hpos_fac :
        0 < 3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2) := by
      positivity
    have hlin : 3 * ξ = 2 * Real.sin φ * (√(3 + Real.cos φ ^ 2) - Real.cos φ) := by
      linarith [(mul_eq_zero.mp hprod).resolve_right hpos_fac.ne']
    rw [cubicG1InnerXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos])]
    linarith
  · rw [h]
    exact ⟨deriv_two_simplifiedRadialError_cubicG1Inner_one hφ₀.le (by linarith [Real.pi_pos]),
      cubicG1InnerXi_pos hφ₀ hφ₁⟩

/-- For $0 < \varphi \le \pi / 2$, `cubicG1InnerXi φ` is the unique positive root of
$\psi''(-1, \xi) = 0$. -/
theorem deriv_two_simplifiedRadialError_cubicG1Curve_neg_one_eq_zero_and_pos_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    (deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) (-1) = 0 ∧ 0 < ξ) ↔
      ξ = cubicG1InnerXi φ := by
  rw [deriv_two_simplifiedRadialError_cubicG1Curve_neg_one,
    ← deriv_two_simplifiedRadialError_cubicG1Curve_one,
    deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero_and_pos_iff hφ₀ hφ₁]

/-- Existence and uniqueness of a positive root $\xi > 0$ of $\psi''(1, \xi) = 0$ for
$0 < \varphi \le \pi / 2$. -/
theorem existsUnique_pos_deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    ∃! ξ : ℝ, 0 < ξ ∧ deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 = 0 := by
  refine ⟨cubicG1InnerXi φ,
    ⟨cubicG1InnerXi_pos hφ₀ hφ₁,
      deriv_two_simplifiedRadialError_cubicG1Inner_one hφ₀.le (by linarith [Real.pi_pos])⟩,
    fun ξ ⟨hξ, hz⟩ ↦ ?_⟩
  exact (deriv_two_simplifiedRadialError_cubicG1Curve_one_eq_zero_and_pos_iff hφ₀ hφ₁).mp
    ⟨hz, hξ⟩

/-- Unconditional boundary-curvature characterization of inner cubic $G^1$ approximants:
`cubicG1Curve φ ξ` is an inner approximant on $[-1, 1]$ if and only if $\psi''(1, \xi) \le 0$. -/
theorem isInnerApprox_cubicG1Curve_iff_deriv_two_one_nonpos (φ ξ : ℝ) :
    IsInnerApprox (cubicG1Curve φ ξ) ↔
      deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 ≤ 0 := by
  let A : ℝ := (3 * Real.cos φ * ξ - 2 * Real.sin φ) ^ 2 / 16
  let B : ℝ := (9 * Real.sin φ ^ 2 * ξ ^ 2 + 24 * Real.cos φ * Real.sin φ * ξ -
    16 * Real.sin φ ^ 2) / 16
  have hpsi : ∀ t : ℝ, simplifiedRadialError (cubicG1Curve φ ξ) t =
      (1 - t ^ 2) ^ 2 * (A * t ^ 2 + B) := fun t ↦ by
    rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul]
    dsimp [A, B]; ring
  have hdd : deriv (deriv (simplifiedRadialError (cubicG1Curve φ ξ))) 1 = 8 * (A + B) := by
    rw [deriv_two_simplifiedRadialError_cubicG1Curve_one]
    dsimp [A, B]
    linear_combination -(9 * ξ ^ 2 / 2) * Real.sin_sq_add_cos_sq φ
  rw [isInnerApprox_def, hdd]
  refine ⟨fun hin ↦ ?_, fun hle t ht ↦ ?_⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ A * t ^ 2 + B) 1 :=
      (continuousAt_const.mul (continuousAt_id.pow 2)).add continuousAt_const
    have h1 := nonpos_at_one_of_one_sub_sq_pow_mul_nonpos (m := 2) hcont fun t ht ↦ by
      rw [← hpsi t]
      exact hin t (Ioo_subset_Icc_self ht)
    linarith
  · rw [hpsi t]
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hlin_le : A * t ^ 2 + B ≤ A + B := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

/-- For $0 < \varphi \le \pi / 2$ and $\xi > 0$, `cubicG1Curve φ ξ` is an inner approximant on
$[-1, 1]$ if and only if $\xi \le \xi^\lor(\varphi)$. -/
theorem isInnerApprox_cubicG1Curve_iff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ) :
    IsInnerApprox (cubicG1Curve φ ξ) ↔ ξ ≤ cubicG1InnerXi φ := by
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hrt_pos : 0 < √(3 + Real.cos φ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [isInnerApprox_cubicG1Curve_iff_deriv_two_one_nonpos, deriv_two_one_factor,
    cubicG1InnerXi_eq_sin_cos hφ₀.le (by linarith [Real.pi_pos])]
  have hpos_fac :
      0 < 3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2) := by
    positivity
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · have hprod : (3 * ξ + 2 * Real.cos φ * Real.sin φ - 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) *
        (3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) ≤ 0 := by
      linarith
    nlinarith
  · have hneg_fac :
        3 * ξ + 2 * Real.cos φ * Real.sin φ - 2 * Real.sin φ * √(3 + Real.cos φ ^ 2) ≤ 0 := by
      linarith
    have hprod : (3 * ξ + 2 * Real.cos φ * Real.sin φ - 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) *
        (3 * ξ + 2 * Real.cos φ * Real.sin φ + 2 * Real.sin φ * √(3 + Real.cos φ ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg_fac hpos_fac.le
    linarith

/-- For $0 < \varphi \le \pi / 2$, `cubicG1Curve φ (cubicG1InnerXi φ)` is an inner circular arc
approximant. -/
theorem isInnerApprox_cubicG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsInnerApprox (cubicG1Curve φ (cubicG1InnerXi φ)) :=
  (isInnerApprox_cubicG1Curve_iff hφ₀ hφ₁ (cubicG1InnerXi_pos hφ₀ hφ₁)).mpr le_rfl

/-- For $0 < \varphi \le \pi / 2$, `cubicG1Curve φ (cubicG1InnerXi φ)` is a $G^1$ circular arc
approximant. -/
theorem isG1ArcApprox_cubicG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    IsG1ArcApprox φ (cubicG1Curve φ (cubicG1InnerXi φ)) :=
  isG1ArcApprox_cubicG1Curve (cubicG1InnerXi_pos hφ₀ hφ₁)

/-- Exact degree-six profile of the optimal inner cubic $G^1$ approximant:
$$\psi(t, \xi^\lor) = -\frac{(3\cos\varphi\,\xi^\lor - 2\sin\varphi)^2}{16}(1 - t^2)^3.$$ -/
theorem simplifiedRadialError_cubicG1Inner {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) (t : ℝ) :
    simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) t =
      -((3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 / 16) * (1 - t ^ 2) ^ 3 := by
  have hdd := deriv_two_simplifiedRadialError_cubicG1Inner_one hφ₀ hφ₁
  rw [deriv_two_simplifiedRadialError_cubicG1Curve_one] at hdd
  have hc0 : 9 * Real.sin φ ^ 2 * cubicG1InnerXi φ ^ 2 +
      24 * Real.cos φ * Real.sin φ * cubicG1InnerXi φ - 16 * Real.sin φ ^ 2 =
      -(3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 := by
    linear_combination 2 * hdd + 9 * cubicG1InnerXi φ ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [simplifiedRadialError_cubicG1Curve_eq_sq_mul, hc0]
  ring

/-- Explicit radical expression in $c = \cos\varphi$ for the leading constant of the optimal inner
cubic $G^1$ profile for $0 \le \varphi \le \pi$:
$$\frac{(3\cos\varphi\,\xi^\lor - 2\sin\varphi)^2}{16} =
\frac{(1 - \cos^2\varphi)\left(1 + \cos^2\varphi - \cos\varphi\sqrt{3 + \cos^2\varphi}\right)^2}
{4}.$$ -/
theorem cubicG1Inner_lead_const_eq {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    (3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 / 16 =
      (1 - Real.cos φ ^ 2) *
        (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 / 4 := by
  rw [cubicG1InnerXi_eq_sin_cos hφ₀ hφ₁]
  have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq φ
  calc (3 * Real.cos φ * (2 / 3 * Real.sin φ * (√(3 + Real.cos φ ^ 2) - Real.cos φ)) -
        2 * Real.sin φ) ^ 2 / 16
      = Real.sin φ ^ 2 *
          (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 / 4 := by ring
    _ = (1 - Real.cos φ ^ 2) *
          (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 / 4 := by rw [hs2]

/-- Cancellation-free rationalized expression in $c = \cos\varphi$ for the leading constant of the
optimal inner cubic $G^1$ profile for $0 \le \varphi \le \pi / 2$:
$$\frac{(3\cos\varphi\,\xi^\lor - 2\sin\varphi)^2}{16} =
\frac{(1 - \cos^2\varphi)^3}{4\left(1 + \cos^2\varphi + \cos\varphi\sqrt{3 + \cos^2\varphi}
\right)^2}.$$ -/
theorem cubicG1Inner_lead_const_eq_div {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi / 2) :
    (3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 / 16 =
      (1 - Real.cos φ ^ 2) ^ 3 /
        (4 * (1 + Real.cos φ ^ 2 + Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2) := by
  have hc : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hden_pos : 0 < 1 + Real.cos φ ^ 2 + Real.cos φ * √(3 + Real.cos φ ^ 2) := by positivity
  have hconj : (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) *
      (1 + Real.cos φ ^ 2 + Real.cos φ * √(3 + Real.cos φ ^ 2)) = 1 - Real.cos φ ^ 2 := by
    have hsq : √(3 + Real.cos φ ^ 2) ^ 2 = 3 + Real.cos φ ^ 2 := Real.sq_sqrt (by positivity)
    linear_combination -Real.cos φ ^ 2 * hsq
  rw [cubicG1Inner_lead_const_eq hφ₀ (by linarith [Real.pi_pos]), div_eq_div_iff (by norm_num)
    (by positivity)]
  calc (1 - Real.cos φ ^ 2) *
        (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 *
        (4 * (1 + Real.cos φ ^ 2 + Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2)
      = 4 * (1 - Real.cos φ ^ 2) *
          ((1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) *
            (1 + Real.cos φ ^ 2 + Real.cos φ * √(3 + Real.cos φ ^ 2))) ^ 2 := by ring
    _ = (1 - Real.cos φ ^ 2) ^ 3 * 4 := by rw [hconj]; ring

private lemma cubicG1Inner_lead_const_pos {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    0 < (3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 / 16 := by
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hs : 0 < Real.sin φ := sin_pos_of_Ioc_pi_div_two hφ₀ hφ₁
  have hc2 : 0 < 1 - Real.cos φ ^ 2 := by
    have h1 : 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 := by
      linear_combination -Real.sin_sq_add_cos_sq φ
    rw [h1]; positivity
  rw [cubicG1Inner_lead_const_eq_div hφ₀.le hφ₁]
  positivity

/-- For $0 < \varphi \le \pi / 2$, the optimal inner parameter is strictly smaller than the
optimal outer parameter: $\xi^\lor(\varphi) < \xi^\land(\varphi)$. -/
theorem cubicG1InnerXi_lt_cubicG1OuterXi {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    cubicG1InnerXi φ < cubicG1OuterXi φ := by
  by_contra hle
  have hge : cubicG1OuterXi φ ≤ cubicG1InnerXi φ := not_lt.mp hle
  have hout : IsOuterApprox (cubicG1Curve φ (cubicG1InnerXi φ)) :=
    (isOuterApprox_cubicG1Curve_iff hφ₀ hφ₁ (cubicG1InnerXi_pos hφ₀ hφ₁)).mpr hge
  have h0_nn : 0 ≤ simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) 0 :=
    (isOuterApprox_def _).mp hout 0 ⟨by norm_num, by norm_num⟩
  have h0_neg : simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) 0 < 0 := by
    rw [simplifiedRadialError_cubicG1Inner hφ₀.le (by linarith [Real.pi_pos])]
    linarith [cubicG1Inner_lead_const_pos hφ₀ hφ₁]
  linarith

/-- The uniform simplified radial error of `cubicG1Curve φ (cubicG1InnerXi φ)` is attained at the
midpoint $t = 0$: $\max_{t \in [-1, 1]} |\psi(t, \xi^\lor)| = -\psi(0, \xi^\lor)$. -/
theorem maxSimplifiedError_cubicG1Inner_eq_neg_zero {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1InnerXi φ)) =
      -simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) 0 := by
  let C : ℝ := (3 * Real.cos φ * cubicG1InnerXi φ - 2 * Real.sin φ) ^ 2 / 16
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have h0 : -simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) 0 = C := by
    rw [simplifiedRadialError_cubicG1Inner hφ₀ hφ₁]
    dsimp [C]; ring
  rw [h0]
  refine maxSimplifiedError_eq_of_bound_and_attained
    (continuous_cubicG1Curve φ (cubicG1InnerXi φ)).continuousOn (fun t ht ↦ ?_)
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) ?_
  · have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1_nn : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht2_le
    have h1_le : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hpow_le : (1 - t ^ 2) ^ 3 ≤ 1 := by
      calc (1 - t ^ 2) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h1_nn h1_le 3
        _ = 1 := one_pow 3
    rw [simplifiedRadialError_cubicG1Inner hφ₀ hφ₁]
    change |-C * (1 - t ^ 2) ^ 3| ≤ C
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hC_nn (pow_nonneg h1_nn 3))]
    calc C * (1 - t ^ 2) ^ 3 ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le hC_nn
      _ = C := mul_one C
  · rw [← h0, abs_of_nonpos]
    linarith

/-- Exact uniform simplified radial error of the optimal inner cubic $G^1$ approximant for
$0 \le \varphi \le \pi$:
$$\max_{t \in [-1, 1]} |\psi(t, \xi^\lor)| =
\frac{(1 - \cos^2\varphi)\left(1 + \cos^2\varphi - \cos\varphi\sqrt{3 + \cos^2\varphi}\right)^2}
{4}.$$ -/
theorem maxSimplifiedError_cubicG1Inner {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ Real.pi) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1InnerXi φ)) =
      (1 - Real.cos φ ^ 2) *
        (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 / 4 := by
  rw [maxSimplifiedError_cubicG1Inner_eq_neg_zero hφ₀ hφ₁,
    simplifiedRadialError_cubicG1Inner hφ₀ hφ₁, ← cubicG1Inner_lead_const_eq hφ₀ hφ₁]
  ring

/-- Exact uniform radial error of the optimal inner cubic $G^1$ approximant for
$0 < \varphi \le \pi / 2$. -/
theorem maxRadialError_cubicG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    maxRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) =
      1 - √(1 - (1 - Real.cos φ ^ 2) *
        (1 + Real.cos φ ^ 2 - Real.cos φ * √(3 + Real.cos φ ^ 2)) ^ 2 / 4) := by
  rw [maxRadialError_eq_of_isInnerApprox (continuous_cubicG1Curve _ _).continuousOn
    (isInnerApprox_cubicG1Inner hφ₀ hφ₁),
    maxSimplifiedError_cubicG1Inner hφ₀.le (by linarith [Real.pi_pos])]

/-- Exact coincidence of the Hausdorff distance `arcHausdorffDist` with `maxRadialError` for the
optimal inner cubic $G^1$ approximant. -/
theorem arcHausdorffDist_cubicG1Inner {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) :
    arcHausdorffDist φ (cubicG1Curve φ (cubicG1InnerXi φ)) =
      maxRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) := by
  have hc : 0 ≤ Real.cos φ := cos_nonneg_of_Ioc_pi_div_two hφ₀ hφ₁
  have hle : cubicG1InnerXi φ * Real.cos φ ≤ Real.sin φ :=
    (mul_le_mul_of_nonneg_right (cubicG1InnerXi_lt_cubicG1OuterXi hφ₀ hφ₁).le hc).trans
      (cubicG1OuterXi_mul_cos_le_sin hφ₀ hφ₁)
  exact arcHausdorffDist_cubicG1Curve_eq_maxRadialError_of_mul_cos_le_sin hφ₀ hφ₁
    (cubicG1InnerXi_pos hφ₀ hφ₁) hle

/-- Strict global optimality of `cubicG1InnerXi φ` in `maxSimplifiedError` across all inner cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Inner_strictly_optimal_simplified {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1InnerXi φ) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1InnerXi φ)) <
      maxSimplifiedError (cubicG1Curve φ ξ) := by
  have hlt_ξ : ξ < cubicG1InnerXi φ :=
    lt_of_le_of_ne ((isInnerApprox_cubicG1Curve_iff hφ₀ hφ₁ hξ).mp hin) hne
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmono := strictMonoOn_simplifiedRadialError_cubicG1Curve_Ici hφ₀ hφ₁ h0_Ioo
    hξ.le (cubicG1InnerXi_pos hφ₀ hφ₁).le hlt_ξ
  calc maxSimplifiedError (cubicG1Curve φ (cubicG1InnerXi φ))
      = -simplifiedRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) 0 :=
        maxSimplifiedError_cubicG1Inner_eq_neg_zero hφ₀.le (by linarith [Real.pi_pos])
    _ < -simplifiedRadialError (cubicG1Curve φ ξ) 0 := neg_lt_neg hmono
    _ ≤ |simplifiedRadialError (cubicG1Curve φ ξ) 0| := neg_le_abs _
    _ ≤ maxSimplifiedError (cubicG1Curve φ ξ) :=
        abs_simplifiedRadialError_le_maxSimplifiedError
          (continuous_cubicG1Curve φ ξ).continuousOn ⟨by norm_num, by norm_num⟩

/-- Strict global optimality of `cubicG1InnerXi φ` in `maxRadialError` across all inner cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Inner_strictly_optimal_radial {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1InnerXi φ) :
    maxRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) <
      maxRadialError (cubicG1Curve φ ξ) := by
  rw [maxRadialError_lt_iff_maxSimplifiedError_lt_of_isInnerApprox
    (continuous_cubicG1Curve _ _).continuousOn (continuous_cubicG1Curve _ _).continuousOn
    (isInnerApprox_cubicG1Inner hφ₀ hφ₁) hin]
  exact cubicG1Inner_strictly_optimal_simplified hφ₀ hφ₁ hξ hin hne

/-- Strict global optimality of `cubicG1InnerXi φ` in `arcHausdorffDist` across all inner cubic
$G^1$ parameters $\xi > 0$ for $0 < \varphi \le \pi / 2$. -/
theorem cubicG1Inner_strictly_optimal_hausdorff {φ ξ : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2) (hξ : 0 < ξ)
    (hin : IsInnerApprox (cubicG1Curve φ ξ)) (hne : ξ ≠ cubicG1InnerXi φ) :
    arcHausdorffDist φ (cubicG1Curve φ (cubicG1InnerXi φ)) <
      arcHausdorffDist φ (cubicG1Curve φ ξ) := by
  rw [arcHausdorffDist_cubicG1Inner hφ₀ hφ₁]
  exact (cubicG1Inner_strictly_optimal_radial hφ₀ hφ₁ hξ hin hne).trans_le
    (maxRadialError_le_arcHausdorffDist hφ₀.le (continuous_cubicG1Curve φ ξ).continuousOn)

/-- Curve-level global unique optimality of `cubicG1Curve φ (cubicG1InnerXi φ)` across all
abscissa-symmetric degree-at-most-$3$ $G^1$ inner circular arc approximants for
$0 < \varphi \le \pi / 2$. -/
theorem cubicG1Inner_unique_optimal_curve {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ ≤ Real.pi / 2)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hdeg : IsPlanarPolyCurveDeg 3 p) (hsym : IsAbscissaSymmetric p)
    (hg1 : IsG1ArcApprox φ p) (hin : IsInnerApprox p)
    (hne : p ≠ cubicG1Curve φ (cubicG1InnerXi φ)) :
    maxSimplifiedError (cubicG1Curve φ (cubicG1InnerXi φ)) < maxSimplifiedError p ∧
      maxRadialError (cubicG1Curve φ (cubicG1InnerXi φ)) < maxRadialError p ∧
      arcHausdorffDist φ (cubicG1Curve φ (cubicG1InnerXi φ)) < arcHausdorffDist φ p := by
  obtain ⟨ξ, ⟨hξ, rfl⟩, _⟩ :=
    (isPlanarPolyCurveDeg_three_symm_g1_iff_cubicG1Curve φ p).mp ⟨hdeg, hsym, hg1⟩
  have hξ_ne : ξ ≠ cubicG1InnerXi φ := fun heq ↦ hne (by rw [heq])
  exact ⟨cubicG1Inner_strictly_optimal_simplified hφ₀ hφ₁ hξ hin hξ_ne,
    cubicG1Inner_strictly_optimal_radial hφ₀ hφ₁ hξ hin hξ_ne,
    cubicG1Inner_strictly_optimal_hausdorff hφ₀ hφ₁ hξ hin hξ_ne⟩

end CubicG1Inner

end Papers.arxiv_2401_09129
